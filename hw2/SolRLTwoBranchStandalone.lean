/-! The two-branch Collatz T obstruction in one file.
The opening namespaces reproduce only the definitions and lemmas used from
PowerCliqueWQO, PowerCliqueCoverage, and RLPumpBridge. -/

namespace PowerCliqueWQO

inductive Sym where
  | f | t | d0 | d1 | d2 | L | R
  deriving DecidableEq, Repr

open Sym
abbrev Word := List Sym

def rules : List (Word × Word) :=
  [([f, R], [R]), ([t, R], [d2, R]),
   ([f, d0], [d0, f]), ([f, d1], [d0, t]), ([f, d2], [d1, f]),
   ([t, d0], [d1, t]), ([t, d1], [d2, f]), ([t, d2], [d2, t]),
   ([L, d0], [L, t]), ([L, d1], [L, f, f]), ([L, d2], [L, f, t])]

inductive Step : Word → Word → Prop where
  | context (left right : Word) {lhs rhs : Word} (rule : (lhs, rhs) ∈ rules) :
      Step (left ++ lhs ++ right) (left ++ rhs ++ right)

inductive Path : Word → Word → Prop where
  | refl (a : Word) : Path a a
  | tail {a b c : Word} : Path a b → Step b c → Path a c

theorem Path.trans {a b c : Word} (h : Path a b) (k : Path b c) : Path a c := by
  induction k with
  | refl => exact h
  | tail _ step ih => exact ih.tail step

theorem Path.single {a b : Word} (s : Step a b) : Path a b := (Path.refl a).tail s

/-- A distinguished application of one of the eleven rules in its actual
left and right contexts, with arbitrary rewrite paths before and after it. -/
def MarkedStep (r : Word × Word) (source target : Word) : Prop :=
  r ∈ rules ∧ ∃ left right,
    Path source (left ++ r.1 ++ right) ∧ Path (left ++ r.2 ++ right) target

theorem MarkedStep.single {r : Word × Word} (hr : r ∈ rules) (left right : Word) :
    MarkedStep r (left ++ r.1 ++ right) (left ++ r.2 ++ right) :=
  ⟨hr, left, right, Path.refl _, Path.refl _⟩

theorem MarkedStep.prepend {r : Word × Word} {a s t : Word}
    (marked : MarkedStep r s t) (path : Path a s) : MarkedStep r a t := by
  obtain ⟨hr, left, right, before, after⟩ := marked
  exact ⟨hr, left, right, path.trans before, after⟩

theorem MarkedStep.append {r : Word × Word} {s t a : Word}
    (marked : MarkedStep r s t) (path : Path t a) : MarkedStep r s a := by
  obtain ⟨hr, left, right, before, after⟩ := marked
  exact ⟨hr, left, right, before, after.trans path⟩

end PowerCliqueWQO

namespace PowerCliqueCoverage

open PowerCliqueWQO Sym

abbrev Rule := Word × Word

/-- Each constructor records one actual contextual application of a rule. -/
inductive Traced : List Rule → Word → Word → Prop where
  | nil (w : Word) : Traced [] w w
  | snoc {rs : List Rule} {x : Word} (left right : Word) {lhs rhs : Word}
      (previous : Traced rs x (left ++ lhs ++ right)) (rule : (lhs, rhs) ∈ rules) :
      Traced (rs ++ [(lhs, rhs)]) x (left ++ rhs ++ right)

theorem Traced.trans {rs qs : List Rule} {x y z : Word}
    (first : Traced rs x y) (second : Traced qs y z) : Traced (rs ++ qs) x z := by
  induction second with
  | nil => simpa only [List.append_nil] using first
  | snoc left right _ rule ih =>
    simpa only [List.append_assoc] using Traced.snoc left right (ih first) rule

theorem Traced.path {rs : List Rule} {x y : Word} (h : Traced rs x y) : Path x y := by
  induction h with
  | nil => exact Path.refl _
  | snoc left right _ rule ih => exact ih.tail (Step.context left right rule)

theorem Traced.marked {rs : List Rule} {r : Rule} {x y : Word}
    (h : Traced rs x y) (hr : r ∈ rs) : MarkedStep r x y := by
  induction h with
  | nil => simp at hr
  | snoc left right previous rule ih =>
    rcases List.mem_append.mp hr with earlier | last
    · exact (ih earlier).append (Path.single (Step.context left right rule))
    · have hlast := List.mem_singleton.mp last
      subst r
      exact (MarkedStep.single rule left right).prepend previous.path

end PowerCliqueCoverage

/- The original eleven rules, interpreted from right to left. -/
namespace RLPumpBridge

open PowerCliqueWQO
universe u

def evalRL {X : Type u} (I : Sym → X → X) : Word → X → X
  | [], x => x
  | b::w, x => I b (evalRL I w x)

theorem evalRL_append {X : Type u} (I : Sym → X → X) (w v : Word) (x : X) :
    evalRL I (w++v) x = evalRL I w (evalRL I v x) := by
  induction w with
  | nil => rfl
  | cons s w ih => simp only [List.cons_append, evalRL, ih]

def iter {X : Type u} (f : X → X) : Nat → X → X
  | 0, x => x
  | n+1, x => f (iter f n x)

def Preserves {X : Type u} (le : X → X → Prop) (I : Sym → X → X) : Prop :=
  ∀ s a b, le a b → le (I s a) (I s b)

def WeakRulesRL {X : Type u} (le : X → X → Prop) (I : Sym → X → X) : Prop :=
  ∀ r ∈ rules, ∀ x, le (evalRL I r.2 x) (evalRL I r.1 x)

theorem eval_preserves {X : Type u} {rel : X → X → Prop} {I : Sym → X → X}
    (mono : Preserves rel I) (w : Word) {a b : X} (ab : rel a b) :
    rel (evalRL I w a) (evalRL I w b) := by
  induction w with
  | nil => exact ab
  | cons s w ih => exact mono s _ _ ih

theorem path_weak {X : Type u} {le : X → X → Prop} {I : Sym → X → X}
    (refl : ∀ a, le a a) (trans : ∀ {a b c}, le a b → le b c → le a c)
    (mono : Preserves le I) (weak : WeakRulesRL le I) {u v : Word} (path : Path u v) (p : X) :
    le (evalRL I v p) (evalRL I u p) := by
  induction path with
  | refl => exact refl _
  | tail _ step ih =>
    apply trans _ ih
    cases step with
    | context left right hr =>
      simpa only [evalRL_append] using eval_preserves mono left (weak _ hr (evalRL I right p))

end RLPumpBridge

namespace SolRLTwoBranch

open PowerCliqueWQO PowerCliqueWQO.Sym PowerCliqueCoverage
open RLPumpBridge (evalRL evalRL_append Preserves iter WeakRulesRL)

abbrev Move := Nat × Rule

private def applyMove (w : Word) (move : Move) : Option Word :=
  let pre := w.take move.1
  let rest := w.drop move.1
  let lhs := move.2.1
  if move.2 ∈ rules ∧ rest.take lhs.length = lhs then
    some (pre ++ move.2.2 ++ rest.drop lhs.length)
  else none

private def play : List Move → Word → Option Word
  | [], w => some w
  | m :: ms, w => (applyMove w m).bind (play ms)

private theorem applyMove_traced {m : Move} {w y : Word} (ok : applyMove w m = some y) :
    Traced [m.2] w y := by
  let pre := w.take m.1
  let rest := w.drop m.1
  let lhs := m.2.1
  let rhs := m.2.2
  let suf := rest.drop lhs.length
  change (if m.2 ∈ rules ∧ rest.take lhs.length = lhs then some (pre ++ rhs ++ suf) else none) = some y at ok
  split at ok
  · rename_i valid
    have splitRest : lhs ++ suf = rest := by
      have split := List.take_append_drop lhs.length rest
      rw [valid.2] at split
      exact split
    have splitWord : pre ++ lhs ++ suf = w := by
      rw [List.append_assoc, splitRest]
      exact List.take_append_drop _ _
    have endpoint := Option.some.inj ok
    rw [← endpoint]
    have previous : Traced [] w (pre ++ lhs ++ suf) := by rw [splitWord]; exact Traced.nil _
    exact Traced.snoc pre suf previous valid.1
  · contradiction

private theorem play_traced {moves : List Move} {w y : Word} (ok : play moves w = some y) :
    Traced (moves.map Prod.snd) w y := by
  induction moves generalizing w with
  | nil =>
    have same := Option.some.inj ok
    subst y
    exact Traced.nil _
  | cons m rest ih =>
    cases step : applyMove w m with
    | none => simp [play, step] at ok
    | some mid =>
      have later : play rest mid = some y := by simpa [play, step] using ok
      exact (applyMove_traced step).trans (ih later)

private def fTrace : List Move :=
  [(4, ([f, d2], [d1, f])), (3, ([f, d1], [d0, t])), (2, ([t, d0], [d1, t])),
   (1, ([f, d1], [d0, t])), (0, ([L, d0], [L, t])), (5, ([f, R], [R])),
   (4, ([t, R], [d2, R])), (3, ([t, d2], [d2, t])), (2, ([t, d2], [d2, t])),
   (1, ([t, d2], [d2, t])), (0, ([L, d2], [L, f, t])), (5, ([t, R], [d2, R])),
   (4, ([t, d2], [d2, t])), (3, ([t, d2], [d2, t])), (2, ([t, d2], [d2, t])),
   (1, ([f, d2], [d1, f])), (0, ([L, d1], [L, f, f])), (6, ([t, R], [d2, R])),
   (5, ([t, d2], [d2, t])), (4, ([t, d2], [d2, t])), (3, ([f, d2], [d1, f])),
   (2, ([f, d1], [d0, t])), (1, ([f, d0], [d0, f])), (0, ([L, d0], [L, t])),
   (6, ([t, R], [d2, R])), (5, ([t, d2], [d2, t])), (4, ([f, d2], [d1, f])),
   (3, ([t, d1], [d2, f])), (2, ([f, d2], [d1, f])), (1, ([t, d1], [d2, f])),
   (0, ([L, d2], [L, f, t])), (7, ([t, R], [d2, R]))]

set_option maxHeartbeats 1500000 in
private theorem fTrace_valid : play fTrace [L, f, t, f, f, d2, R] = some [L, f, t, f, f, f, f, d2, R] := by cbv

set_option maxHeartbeats 1500000 in
private theorem fTrace_covers : ∀ rule ∈ rules, rule ∈ fTrace.map Prod.snd := by
  have check : rules.all (fun r => (fTrace.map Prod.snd).contains r) = true := by cbv
  exact fun r hr => List.contains_iff_mem.mp ((List.all_eq_true.mp check) r hr)

private def tTrace : List Move :=
  [(4, ([t, d1], [d2, f])), (3, ([t, d2], [d2, t])), (2, ([f, d2], [d1, f])),
   (1, ([t, d1], [d2, f])), (0, ([L, d2], [L, f, t])), (6, ([f, R], [R])),
   (5, ([t, R], [d2, R])), (4, ([f, d2], [d1, f])), (3, ([f, d1], [d0, t])),
   (2, ([t, d0], [d1, t])), (1, ([f, d1], [d0, t])), (0, ([L, d0], [L, t])),
   (5, ([f, R], [R])), (4, ([t, R], [d2, R])), (3, ([t, d2], [d2, t])),
   (2, ([t, d2], [d2, t])), (1, ([t, d2], [d2, t])), (0, ([L, d2], [L, f, t])),
   (5, ([t, R], [d2, R])), (4, ([t, d2], [d2, t])), (3, ([t, d2], [d2, t])),
   (2, ([t, d2], [d2, t])), (1, ([f, d2], [d1, f])), (0, ([L, d1], [L, f, f])),
   (6, ([t, R], [d2, R])), (5, ([t, d2], [d2, t])), (4, ([t, d2], [d2, t])),
   (3, ([f, d2], [d1, f])), (2, ([f, d1], [d0, t])), (1, ([f, d0], [d0, f])),
   (0, ([L, d0], [L, t])), (6, ([t, R], [d2, R])), (5, ([t, d2], [d2, t])),
   (4, ([f, d2], [d1, f])), (3, ([t, d1], [d2, f])), (2, ([f, d2], [d1, f])),
   (1, ([t, d1], [d2, f])), (0, ([L, d2], [L, f, t])), (7, ([t, R], [d2, R])),
   (6, ([f, d2], [d1, f])), (5, ([f, d1], [d0, t])), (4, ([f, d0], [d0, f])),
   (3, ([f, d0], [d0, f])), (2, ([t, d0], [d1, t])), (1, ([f, d1], [d0, t])),
   (0, ([L, d0], [L, t])), (7, ([f, R], [R])), (6, ([t, R], [d2, R])),
   (5, ([f, d2], [d1, f])), (4, ([f, d1], [d0, t])), (3, ([t, d0], [d1, t])),
   (2, ([t, d1], [d2, f])), (1, ([t, d2], [d2, t])), (0, ([L, d2], [L, f, t])),
   (7, ([f, R], [R])), (6, ([t, R], [d2, R])), (5, ([t, d2], [d2, t])),
   (4, ([f, d2], [d1, f])), (3, ([t, d1], [d2, f])), (2, ([t, d2], [d2, t])),
   (1, ([f, d2], [d1, f])), (0, ([L, d1], [L, f, f])), (7, ([t, R], [d2, R])),
   (6, ([f, d2], [d1, f])), (5, ([f, d1], [d0, t])), (4, ([t, d0], [d1, t])),
   (3, ([f, d1], [d0, t])), (2, ([f, d0], [d0, f])), (1, ([f, d0], [d0, f])),
   (0, ([L, d0], [L, t])), (7, ([f, R], [R])), (6, ([t, R], [d2, R])),
   (5, ([t, d2], [d2, t])), (4, ([t, d2], [d2, t])), (3, ([f, d2], [d1, f])),
   (2, ([f, d1], [d0, t])), (1, ([t, d0], [d1, t])), (0, ([L, d1], [L, f, f])),
   (7, ([t, R], [d2, R])), (6, ([t, d2], [d2, t])), (5, ([f, d2], [d1, f])),
   (4, ([t, d1], [d2, f])), (3, ([t, d2], [d2, t])), (2, ([f, d2], [d1, f])),
   (1, ([f, d1], [d0, t])), (0, ([L, d0], [L, t])), (7, ([t, R], [d2, R])),
   (6, ([f, d2], [d1, f])), (5, ([f, d1], [d0, t])), (4, ([t, d0], [d1, t])),
   (3, ([f, d1], [d0, t])), (2, ([t, d0], [d1, t])), (1, ([t, d1], [d2, f])),
   (0, ([L, d2], [L, f, t])), (8, ([f, R], [R])), (7, ([t, R], [d2, R])),
   (6, ([t, d2], [d2, t])), (5, ([t, d2], [d2, t])), (4, ([t, d2], [d2, t])),
   (3, ([f, d2], [d1, f])), (2, ([t, d1], [d2, f])), (1, ([f, d2], [d1, f])),
   (0, ([L, d1], [L, f, f])), (8, ([t, R], [d2, R])), (7, ([t, d2], [d2, t])),
   (6, ([t, d2], [d2, t])), (5, ([f, d2], [d1, f])), (4, ([f, d1], [d0, t])),
   (3, ([f, d0], [d0, f])), (2, ([f, d0], [d0, f])), (1, ([f, d0], [d0, f])),
   (0, ([L, d0], [L, t])), (8, ([t, R], [d2, R])), (7, ([t, d2], [d2, t])),
   (6, ([f, d2], [d1, f])), (5, ([t, d1], [d2, f])), (4, ([f, d2], [d1, f])),
   (3, ([f, d1], [d0, t])), (2, ([f, d0], [d0, f])), (1, ([t, d0], [d1, t])),
   (0, ([L, d1], [L, f, f])), (9, ([t, R], [d2, R])), (8, ([f, d2], [d1, f])),
   (7, ([f, d1], [d0, t])), (6, ([f, d0], [d0, f])), (5, ([t, d0], [d1, t])),
   (4, ([f, d1], [d0, t])), (3, ([t, d0], [d1, t])), (2, ([f, d1], [d0, t])),
   (1, ([f, d0], [d0, f])), (0, ([L, d0], [L, t])), (9, ([f, R], [R])),
   (8, ([t, R], [d2, R])), (7, ([f, d2], [d1, f])), (8, ([f, R], [R]))]

set_option maxHeartbeats 1500000 in
private theorem tTrace_valid : play tTrace [L, t, f, t, t, d1, R] = some [L, t, f, t, t, t, t, d1, R] := by cbv

set_option maxHeartbeats 1500000 in
private theorem tTrace_covers : ∀ rule ∈ rules, rule ∈ tTrace.map Prod.snd := by
  have check : rules.all (fun r => (tTrace.map Prod.snd).contains r) = true := by cbv
  exact fun r hr => List.contains_iff_mem.mp ((List.all_eq_true.mp check) r hr)

universe u
variable {X : Type u} {le lt : X → X → Prop} {I : Sym → X → X}

private theorem eval_replicate (s : Sym) (i : Nat) (z : X) :
    evalRL I (List.replicate i s) z = iter (I s) i z := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [List.replicate_succ, iter, evalRL, ih]

private theorem monotone_orbit (trans : ∀ {a b c}, le a b → le b c → le a c)
    (refl : ∀ a, le a a) (mono : Preserves le I) (s : Sym) (z : X)
    (rise : le z (I s z)) : ∀ {i j}, i ≤ j → le (iter (I s) i z) (iter (I s) j z) := by
  have advance (i : Nat) : le (iter (I s) i z) (iter (I s) (i + 1) z) := by
    induction i with
    | zero => exact rise
    | succ i ih => exact mono s _ _ ih
  intro i j ij
  induction ij with
  | refl => exact refl _
  | step _ ih => exact trans ih (advance _)

private theorem refute_rise
    (refl : ∀ a, le a a) (trans : ∀ {a b c}, le a b → le b c → le a c)
    (compatible : ∀ {a b}, lt a b → ¬ le b a)
    (mono : Preserves le I) (strictMono : Preserves lt I) (weak : WeakRulesRL le I)
    (r : Rule) (strict : ∀ q, lt (evalRL I r.2 q) (evalRL I r.1 q))
    (s : Sym) (pre suf : Word) (p : X) {i j : Nat} (ij : i ≤ j)
    (trace : MarkedStep r (pre ++ (List.replicate i s ++ suf))
      (pre ++ (List.replicate j s ++ suf))) : ¬ le (evalRL I suf p) (I s (evalRL I suf p)) := by
  intro rise
  have powerOrder := monotone_orbit (le := le) (I := I) trans refl mono s (evalRL I suf p) rise ij
  have order := RLPumpBridge.eval_preserves mono pre powerOrder
  have compare : le (evalRL I (pre ++ (List.replicate i s ++ suf)) p)
      (evalRL I (pre ++ (List.replicate j s ++ suf)) p) := by
    simpa only [evalRL_append, eval_replicate] using order
  obtain ⟨_, left, right, before, after⟩ := trace
  have reverse := trans (RLPumpBridge.path_weak refl trans mono weak before p)
    (trans compare (RLPumpBridge.path_weak refl trans mono weak after p))
  apply compatible (RLPumpBridge.eval_preserves strictMono left (strict (evalRL I right p)))
  simpa only [evalRL_append] using reverse

/-- The two fixed traces make either of these weak rises incompatible with
    even one uniformly strict rule. This part uses no carrier-specific facts. -/
theorem no_uniform_rule_of_either_rise
    (refl : ∀ a, le a a) (trans : ∀ {a b c}, le a b → le b c → le a c)
    (compatible : ∀ {a b}, lt a b → ¬ le b a)
    (mono : Preserves le I) (strictMono : Preserves lt I) (weak : WeakRulesRL le I)
    (p : X) (rise : le (I d2 (I R p)) (I f (I d2 (I R p))) ∨
      le (I d1 (I R p)) (I t (I d1 (I R p)))) :
    ∀ r ∈ rules, ¬ ∀ q, lt (evalRL I r.2 q) (evalRL I r.1 q) := by
  intro r hr strict
  rcases rise with even | odd
  · have marked := (play_traced fTrace_valid).marked (fTrace_covers r hr)
    exact refute_rise refl trans compatible mono strictMono weak r strict f [L, f, t] [d2, R] p
      (i := 2) (j := 4) (by decide) marked even
  · have marked := (play_traced tTrace_valid).marked (tTrace_covers r hr)
    exact refute_rise refl trans compatible mono strictMono weak r strict t [L, t, f] [d1, R] p
      (i := 2) (j := 4) (by decide) marked odd

def productLE {A : Type u} (auxLE : A → A → Prop) (x y : Nat × A) : Prop :=
  x.1 ≤ y.1 ∧ auxLE x.2 y.2

def productLT {A : Type u} (auxLE : A → A → Prop) (x y : Nat × A) : Prop :=
  x.1 < y.1 ∧ auxLE x.2 y.2

private theorem first_inflationary {A : Type u} {auxLE : A → A → Prop}
    (auxRefl : ∀ a, auxLE a a) {J : Sym → Nat × A → Nat × A}
    (strictMono : Preserves (productLT auxLE) J) (s : Sym) (x : Nat × A) : x.1 ≤ (J s x).1 := by
  rcases x with ⟨n, a⟩
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have advance := (strictMono s (n, a) (n + 1, a) ⟨Nat.lt_succ_self n, auxRefl a⟩).1
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih advance)

/-- For an auxiliary preorder, comparability at one external input suffices.
    In particular this holds on a nonempty total auxiliary preorder. -/
theorem no_uniform_rule_RL_of_comparable_aux {A : Type u} (auxLE : A → A → Prop)
    (auxRefl : ∀ a, auxLE a a) (auxTrans : ∀ {a b c}, auxLE a b → auxLE b c → auxLE a c)
    (J : Sym → Nat × A → Nat × A) (mono : Preserves (productLE auxLE) J)
    (strictMono : Preserves (productLT auxLE) J) (weak : WeakRulesRL (productLE auxLE) J)
    (p : Nat × A)
    (compare : auxLE (J d1 (J R p)).2 (J d2 (J R p)).2 ∨
      auxLE (J d2 (J R p)).2 (J d1 (J R p)).2) :
    ∀ r ∈ rules, ¬ ∀ q, productLT auxLE (evalRL J r.2 q) (evalRL J r.1 q) := by
  have right : productLE auxLE (J R p) (J f (J R p)) :=
    weak ([f, R], [R]) (by decide) p
  have fCarry : productLE auxLE (J d1 (J f (J R p))) (J f (J d2 (J R p))) :=
    weak ([f, d2], [d1, f]) (by decide) (J R p)
  have tCarry : productLE auxLE (J d2 (J f (J R p))) (J t (J d1 (J R p))) :=
    weak ([t, d1], [d2, f]) (by decide) (J R p)
  refine no_uniform_rule_of_either_rise
    (fun z => ⟨Nat.le_refl _, auxRefl z.2⟩)
    (fun ab bc => ⟨Nat.le_trans ab.1 bc.1, auxTrans ab.2 bc.2⟩)
    (fun strict reverse => Nat.not_lt_of_ge reverse.1 strict.1) mono strictMono weak p ?_
  rcases compare with z12 | z21
  · exact .inr ⟨first_inflationary auxRefl strictMono t _,
      auxTrans z12 (auxTrans (mono d2 _ _ right).2 tCarry.2)⟩
  · exact .inl ⟨first_inflationary auxRefl strictMono f _,
      auxTrans z21 (auxTrans (mono d1 _ _ right).2 fCarry.2)⟩

/-- The companion result allows any nonempty total auxiliary preorder. -/
theorem no_uniform_rule_RL_of_total_aux {A : Type u} [Nonempty A] (auxLE : A → A → Prop)
    (auxRefl : ∀ a, auxLE a a) (auxTrans : ∀ {a b c}, auxLE a b → auxLE b c → auxLE a c)
    (total : ∀ a b, auxLE a b ∨ auxLE b a)
    (J : Sym → Nat × A → Nat × A) (mono : Preserves (productLE auxLE) J)
    (strictMono : Preserves (productLT auxLE) J) (weak : WeakRulesRL (productLE auxLE) J) :
    ∀ r ∈ rules, ¬ ∀ q, productLT auxLE (evalRL J r.2 q) (evalRL J r.1 q) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  exact no_uniform_rule_RL_of_comparable_aux auxLE auxRefl auxTrans J mono strictMono weak
    (0, a) (total _ _)

/-- In a product with a partial auxiliary order, any proposed strict rule
    forces the two ternary suffix values to be incomparable at every input. -/
theorem auxiliary_incomparability_of_uniform_rule {A : Type u} (auxLE : A → A → Prop)
    (auxRefl : ∀ a, auxLE a a) (auxTrans : ∀ {a b c}, auxLE a b → auxLE b c → auxLE a c)
    (J : Sym → Nat × A → Nat × A) (mono : Preserves (productLE auxLE) J)
    (strictMono : Preserves (productLT auxLE) J) (weak : WeakRulesRL (productLE auxLE) J)
    (r : Rule) (mem : r ∈ rules) (strict : ∀ q, productLT auxLE (evalRL J r.2 q) (evalRL J r.1 q))
    (p : Nat × A) : ¬ auxLE (J d1 (J R p)).2 (J d2 (J R p)).2 ∧
      ¬ auxLE (J d2 (J R p)).2 (J d1 (J R p)).2 := by
  have refuse comparison := no_uniform_rule_RL_of_comparable_aux auxLE auxRefl auxTrans
    J mono strictMono weak p comparison r mem strict
  exact ⟨fun h => refuse (.inl h), fun h => refuse (.inr h)⟩

/-- No one of the eleven rules can be uniformly strict under an arbitrary
    coupled HW interpretation on the natural square in the RL convention. -/
theorem no_uniform_rule_RL_HW2 (J : Sym → Nat × Nat → Nat × Nat)
    (mono : Preserves (productLE Nat.le) J) (strictMono : Preserves (productLT Nat.le) J)
    (weak : WeakRulesRL (productLE Nat.le) J) :
    ∀ r ∈ rules, ¬ ∀ q, productLT Nat.le (evalRL J r.2 q) (evalRL J r.1 q) := by
  apply no_uniform_rule_RL_of_comparable_aux Nat.le Nat.le_refl Nat.le_trans J mono strictMono weak (0, 0)
  exact Nat.le_total _ _

#print axioms no_uniform_rule_of_either_rise
#print axioms no_uniform_rule_RL_of_comparable_aux
#print axioms no_uniform_rule_RL_of_total_aux
#print axioms auxiliary_incomparability_of_uniform_rule
#print axioms no_uniform_rule_RL_HW2

end SolRLTwoBranch
