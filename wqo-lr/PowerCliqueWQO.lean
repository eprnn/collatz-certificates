/- The eleven Collatz T rules and a left-to-right obstruction over a WQO. -/
namespace PowerCliqueWQO

inductive Sym where
  | f | t | d0 | d1 | d2 | L | R
  deriving DecidableEq, Repr

open Sym
abbrev Word := List Sym
abbrev Bits := List Bool

def rules : List (Word × Word) :=
  [([f, R], [R]), ([t, R], [d2, R]),
   ([f, d0], [d0, f]), ([f, d1], [d0, t]), ([f, d2], [d1, f]),
   ([t, d0], [d1, t]), ([t, d1], [d2, f]), ([t, d2], [d2, t]),
   ([L, d0], [L, t]), ([L, d1], [L, f, f]), ([L, d2], [L, f, t])]

def bit : Bool → Sym
  | false => f
  | true => t

def rightOutput : Bool → Word
  | false => [R]
  | true => [d2, R]

def binaryPrefix (u : Bits) : Word := L :: u.map bit

def closed (u : Bits) : Word := binaryPrefix u ++ [R]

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

theorem right_rule (b : Bool) : ([bit b, R], rightOutput b) ∈ rules := by
  cases b <;> decide

/-- A path with a distinguished occurrence of one terminal right-boundary rule.
The occurrence has a possibly empty binary prefix after L. -/
def Marked (b : Bool) (source target : Word) : Prop :=
  ∃ u : Bits, Path source (binaryPrefix u ++ [bit b, R]) ∧
    Path (binaryPrefix u ++ rightOutput b) target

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

theorem MarkedStep.path {r : Word × Word} {a b : Word} (marked : MarkedStep r a b) :
    Path a b := by
  obtain ⟨hr, left, right, before, after⟩ := marked
  exact (before.tail (Step.context left right hr)).trans after

theorem Marked.toMarkedStep {b : Bool} {a c : Word} (marked : Marked b a c) :
    MarkedStep ([bit b, R], rightOutput b) a c := by
  obtain ⟨u, before, after⟩ := marked
  refine ⟨right_rule b, binaryPrefix u, [], ?_, ?_⟩
  · simpa only [List.append_nil] using before
  · simpa only [List.append_nil] using after

universe v

structure WQO (α : Type v) where
  le : α → α → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  goodPair : ∀ seq : Nat → α, ∃ i j, i < j ∧ le (seq i) (seq j)

def eval {α : Type v} (I : Sym → α → α) : Word → α → α
  | [], p => p
  | s :: w, p => eval I w (I s p)

theorem eval_append {α : Type v} (I : Sym → α → α) (a b : Word) (p : α) :
    eval I (a ++ b) p = eval I b (eval I a p) := by
  induction a generalizing p with
  | nil => rfl
  | cons s a ih => exact ih (I s p)

def WeakMono {α : Type v} (W : WQO α) (I : Sym → α → α) : Prop :=
  ∀ s {a b}, W.le a b → W.le (I s a) (I s b)

def WeakRules {α : Type v} (W : WQO α) (I : Sym → α → α) : Prop :=
  ∀ r ∈ rules, ∀ p, W.le (eval I r.2 p) (eval I r.1 p)

theorem eval_mono {α : Type v} {W : WQO α} {I : Sym → α → α}
    (mono : WeakMono W I) (w : Word) {a b : α} (h : W.le a b) :
    W.le (eval I w a) (eval I w b) := by
  induction w generalizing a b with
  | nil => exact h
  | cons s w ih => exact ih (mono s h)

theorem step_weak {α : Type v} {W : WQO α} {I : Sym → α → α}
    (mono : WeakMono W I) (weak : WeakRules W I) {a b : Word}
    (h : Step a b) (p : α) : W.le (eval I b p) (eval I a p) := by
  cases h with
  | context left right rule =>
    simpa only [eval_append] using eval_mono mono right (weak _ rule (eval I left p))

theorem path_weak {α : Type v} {W : WQO α} {I : Sym → α → α}
    (mono : WeakMono W I) (weak : WeakRules W I) {a b : Word}
    (h : Path a b) (p : α) : W.le (eval I b p) (eval I a p) := by
  induction h with
  | refl => exact W.refl _
  | tail _ s ih => exact W.trans (step_weak mono weak s p) ih

/-- At the given left-prefix state, the terminal application cannot be
oriented backwards. Any strict decrease compatible with the WQO implies this. -/
def DropsAt {α : Type v} (W : WQO α) (I : Sym → α → α)
    (b : Bool) (p : α) (u : Bits) : Prop :=
  ¬ W.le (eval I [bit b, R] (eval I (binaryPrefix u) p))
      (eval I (rightOutput b) (eval I (binaryPrefix u) p))

theorem closed_append (u v : Bits) :
    closed (u ++ v) = binaryPrefix u ++ (v.map bit ++ [R]) := by
  simp [closed, binaryPrefix, List.append_assoc]

/-- At a fixed, arbitrary initial state, even occurrence-by-occurrence strictness
suffices. The common suffix can depend on the pair and can be empty. -/
theorem no_clique_at {α : Type v} (W : WQO α) (I : Sym → α → α)
    (mono : WeakMono W I) (weak : WeakRules W I) (p : α) (seq : Nat → Bits)
    (links : ∀ i j, i < j → ∃ suffix b u,
      Path (closed (seq i ++ suffix)) (binaryPrefix u ++ [bit b, R]) ∧
      Path (binaryPrefix u ++ rightOutput b) (closed (seq j ++ suffix)) ∧ DropsAt W I b p u) :
    False := by
  obtain ⟨i, j, ij, good⟩ := W.goodPair (fun k => eval I (binaryPrefix (seq k)) p)
  obtain ⟨suffix, b, u, before, after, strict⟩ := links i j ij
  have cmp := eval_mono mono (suffix.map bit ++ [R]) good
  have cmp' : W.le (eval I (closed (seq i ++ suffix)) p)
                   (eval I (closed (seq j ++ suffix)) p) := by
    simpa only [closed_append, eval_append] using cmp
  have reverse := W.trans (path_weak mono weak before p)
                    (W.trans cmp' (path_weak mono weak after p))
  apply strict
  simpa only [eval_append] using reverse

/-- A uniform strict right-boundary rule is sufficient if every link contains
that rule and its prefix is among the binary prefixes on which it is strict. -/
theorem no_clique {α : Type v} [Nonempty α] (W : WQO α) (I : Sym → α → α)
    (mono : WeakMono W I) (weak : WeakRules W I) (seq : Nat → Bits) (b : Bool)
    (strict : ∀ p u, DropsAt W I b p u)
    (links : ∀ i j, i < j → ∃ suffix,
      Marked b (closed (seq i ++ suffix)) (closed (seq j ++ suffix))) :
    False := by
  obtain ⟨p⟩ := ‹Nonempty α›
  apply no_clique_at W I mono weak p seq
  intro i j ij
  obtain ⟨suffix, u, before, after⟩ := links i j ij
  exact ⟨suffix, b, u, before, after, strict p u⟩


def StrictMono {α : Type v} (lt : α → α → Prop) (I : Sym → α → α) : Prop :=
  ∀ s {a b}, lt a b → lt (I s a) (I s b)

theorem eval_strict_mono {α : Type v} {lt : α → α → Prop} {I : Sym → α → α}
    (mono : StrictMono lt I) (w : Word) {a b : α} (h : lt a b) :
    lt (eval I w a) (eval I w b) := by
  induction w generalizing a b with
  | nil => exact h
  | cons s w ih => exact ih (mono s h)

/-- Direct criterion for an occurrence of any rule at an arbitrary left and
right context. The strict relation must exclude a reversed weak comparison.
The strict application may vary by pair and is needed only at its left state. -/
theorem no_contextual_clique_at {α : Type v} (W : WQO α) (I : Sym → α → α)
    (lt : α → α → Prop) (compatible : ∀ {a b}, lt a b → ¬ W.le b a)
    (mono : WeakMono W I) (strictMono : StrictMono lt I) (weak : WeakRules W I)
    (p : α) (seq : Nat → Bits)
    (links : ∀ i j, i < j → ∃ suffix r left right,
      r ∈ rules ∧
      Path (closed (seq i ++ suffix)) (left ++ r.1 ++ right) ∧
      Path (left ++ r.2 ++ right) (closed (seq j ++ suffix)) ∧
      lt (eval I r.2 (eval I left p)) (eval I r.1 (eval I left p))) :
    False := by
  obtain ⟨i, j, ij, good⟩ := W.goodPair (fun k => eval I (binaryPrefix (seq k)) p)
  obtain ⟨suffix, r, left, right, _, before, after, strict⟩ := links i j ij
  have cmp := eval_mono mono (suffix.map bit ++ [R]) good
  have cmp' : W.le (eval I (closed (seq i ++ suffix)) p)
                   (eval I (closed (seq j ++ suffix)) p) := by
    simpa only [closed_append, eval_append] using cmp
  have reverse := W.trans (path_weak mono weak before p)
                    (W.trans cmp' (path_weak mono weak after p))
  -- Strict monotonicity of the right context is the extra requirement here.
  apply compatible (eval_strict_mono strictMono right strict)
  simpa only [eval_append] using reverse

/-- If every pair has a rewrite path across a common suffix that uses the
chosen rule, that rule cannot be uniformly strict under such an interpretation. -/
theorem no_contextual_clique {α : Type v} [Nonempty α] (W : WQO α) (I : Sym → α → α)
    (lt : α → α → Prop) (compatible : ∀ {a b}, lt a b → ¬ W.le b a)
    (mono : WeakMono W I) (strictMono : StrictMono lt I) (weak : WeakRules W I)
    (seq : Nat → Bits) (r : Word × Word)
    (strict : ∀ p, lt (eval I r.2 p) (eval I r.1 p))
    (links : ∀ i j, i < j → ∃ suffix,
      MarkedStep r (closed (seq i ++ suffix)) (closed (seq j ++ suffix))) :
    False := by
  obtain ⟨p⟩ := ‹Nonempty α›
  apply no_contextual_clique_at W I lt compatible mono strictMono weak p seq
  intro i j ij
  obtain ⟨suffix, hr, left, right, before, after⟩ := links i j ij
  exact ⟨suffix, r, left, right, hr, before, after, strict _⟩


theorem Step.inContext {a b : Word} (h : Step a b) (u v : Word) :
    Step (u ++ a ++ v) (u ++ b ++ v) := by
  cases h with
  | context left right rule =>
    simpa only [List.append_assoc] using Step.context (u ++ left) (right ++ v) rule

theorem Path.inContext {a b : Word} (h : Path a b) (u v : Word) :
    Path (u ++ a ++ v) (u ++ b ++ v) := by
  induction h with
  | refl => exact Path.refl _
  | tail _ step ih => exact ih.tail (step.inContext u v)

theorem Marked.prepend {b : Bool} {a s t : Word} (mark : Marked b s t)
    (path : Path a s) : Marked b a t := by
  obtain ⟨u, before, after⟩ := mark
  exact ⟨u, path.trans before, after⟩

theorem Marked.append {b : Bool} {s t a : Word} (mark : Marked b s t)
    (path : Path t a) : Marked b s a := by
  obtain ⟨u, before, after⟩ := mark
  exact ⟨u, before, after.trans path⟩

theorem Marked.path {b : Bool} {s t : Word} (mark : Marked b s t) : Path s t := by
  exact mark.toMarkedStep.path

def valueFrom (p : Nat) : Bits → Nat
  | [] => p
  | b :: w => valueFrom (2 * p + b.toNat) w

def value : Bits → Nat := valueFrom 1

theorem valueFrom_append (p : Nat) (u v : Bits) :
    valueFrom p (u ++ v) = valueFrom (valueFrom p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons b u ih => exact ih (2 * p + b.toNat)

theorem value_snoc (w : Bits) (b : Bool) :
    value (w ++ [b]) = 2 * value w + b.toNat :=
  valueFrom_append 1 w [b]

private theorem valueFrom_positive (p : Nat) (hp : 0 < p) (w : Bits) :
    0 < valueFrom p w := by
  induction w generalizing p with
  | nil => exact hp
  | cons b w ih => exact ih _ (by omega)

theorem value_positive (w : Bits) : 0 < value w := valueFrom_positive 1 (by decide) w

private theorem eq_nil_or_snoc (w : Bits) : w = [] ∨ ∃ u b, w = u ++ [b] := by
  simpa only [List.concat_eq_append] using List.eq_nil_or_concat w

/-- Binary words omit the leading one, which is represented by L. -/
def encode (n : Nat) : Bits :=
  if 2 ≤ n then encode (n / 2) ++ [n % 2 == 1] else []
termination_by n
decreasing_by omega

private theorem encode_snoc (w : Bits) (b : Bool) :
    encode (value (w ++ [b])) = encode (value w) ++ [b] := by
  have hp := value_positive w
  rw [value_snoc, encode]
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  have large : 2 ≤ 2 * value w + b.toNat := by omega
  have div : (2 * value w + b.toNat) / 2 = value w := by omega
  have mod : (2 * value w + b.toNat) % 2 = b.toNat := by omega
  rw [ite_eq_left large, div, mod]
  cases b <;> rfl

theorem encode_value (w : Bits) : encode (value w) = w := by
  have general : ∀ k (u : Bits), u.length = k → encode (value u) = u := by
    intro k
    induction k with
    | zero =>
      intro u hl
      have := List.length_eq_zero_iff.mp hl
      subst u
      rw [show value [] = 1 from rfl, encode]
      rfl
    | succ k ih =>
      intro u hl
      rcases eq_nil_or_snoc u with rfl | ⟨stem, b, rfl⟩
      · simp at hl
      rw [encode_snoc, ih stem (by simpa using hl)]
  exact general w.length w rfl

theorem value_encode (n : Nat) (hn : 0 < n) : value (encode n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [encode]
    split
    · rw [value_snoc, ih (n / 2) (by omega) (by omega)]
      by_cases h : n % 2 = 1
      · simp [h]
        omega
      · have : n % 2 = 0 := by omega
        simp [this]
        omega
    · change 1 = n
      omega

theorem marked_even (w : Bits) : Marked false (closed (w ++ [false])) (closed w) :=
  ⟨w, by simpa [closed, bit, binaryPrefix, List.append_assoc] using
      Path.refl (binaryPrefix w ++ [f, R]), Path.refl _⟩

inductive Carry where
  | zero | one | two

def Carry.sym : Carry → Sym
  | .zero => d0
  | .one => d1
  | .two => d2

def Carry.val : Carry → Nat
  | .zero => 0
  | .one => 1
  | .two => 2

def Carry.head : Carry → Bits
  | .zero => [true]
  | .one => [false, false]
  | .two => [false, true]

def push : Bool → Carry → Carry × Bool
  | false, .zero => (.zero, false)
  | false, .one => (.zero, true)
  | false, .two => (.one, false)
  | true, .zero => (.one, true)
  | true, .one => (.two, false)
  | true, .two => (.two, true)

private theorem push_step (b : Bool) (c : Carry) :
    Step [bit b, c.sym] [(push b c).1.sym, bit (push b c).2] := by
  refine Step.context [] [] (lhs := [bit b, c.sym])
    (rhs := [(push b c).1.sym, bit (push b c).2]) ?_
  cases b <;> cases c <;> decide

private theorem push_value (b : Bool) (c : Carry) (p : Nat) :
    3 * (2 * p + b.toNat) + c.val =
    2 * (3 * p + (push b c).1.val) + (push b c).2.toNat := by
  cases b <;> cases c <;> simp [push, Carry.val] <;> omega

private theorem move_carry (w : Bits) (c : Carry) :
    ∃ (carry : Carry) (out : Bits), Path (w.map bit ++ [c.sym]) (carry.sym :: out.map bit) ∧
      ∀ p, 3 * valueFrom p w + c.val = valueFrom (3 * p + carry.val) out := by
  induction w with
  | nil => exact ⟨c, [], Path.refl _, fun _ => rfl⟩
  | cons b w ih =>
    obtain ⟨carry, out, path, numeric⟩ := ih
    refine ⟨(push b carry).1, (push b carry).2 :: out, ?_, ?_⟩
    · have inner := path.inContext [bit b] []
      have outer := (push_step b carry).inContext [] (out.map bit)
      exact Path.tail (by simpa using inner) (by simpa using outer)
    · intro p
      simp only [valueFrom]
      rw [numeric, push_value]

private theorem head_rule (c : Carry) : Step [L, c.sym] (binaryPrefix c.head) := by
  have rule : ([L, c.sym], binaryPrefix c.head) ∈ rules := by cases c <;> decide
  simpa only [List.nil_append, List.append_nil] using Step.context [] [] rule

theorem marked_odd (w : Bits) :
    ∃ out, value out = 3 * value w + 2 ∧ Marked true (closed (w ++ [true])) (closed out) := by
  obtain ⟨carry, out, move, numeric⟩ := move_carry w .two
  refine ⟨carry.head ++ out, ?_, w, ?_, ?_⟩
  · rw [value, valueFrom_append]
    have hhead : valueFrom 1 carry.head = 3 + carry.val := by cases carry <;> rfl
    rw [hhead]
    exact (numeric 1).symm
  · simpa [closed, bit, binaryPrefix, List.append_assoc] using
      Path.refl (binaryPrefix w ++ [t, R])
  · have body := move.inContext [L] [R]
    have head := (head_rule carry).inContext [] (out.map bit ++ [R])
    exact Path.tail (by simpa [binaryPrefix, rightOutput, Carry.sym, List.append_assoc] using body)
      (by simpa [closed, binaryPrefix, Carry.sym, List.append_assoc] using head)


def shortcut (b : Bool) (n : Nat) : Nat :=
  if b then (3 * n + 1) / 2 else n / 2

/-- The arithmetic source is at least two because L R, the encoding of one,
has no redex in T. The parity guard makes the arithmetic step an actual step
of the shortcut map. -/
theorem marked_shortcut (b : Bool) (n : Nat) (large : 2 ≤ n)
    (parity : n % 2 = b.toNat) :
    Marked b (closed (encode n)) (closed (encode (shortcut b n))) := by
  let w := encode (n / 2)
  have hw : value w = n / 2 := value_encode _ (by omega)
  have input : encode n = w ++ [b] := by
    rw [encode, ite_eq_left large, parity]
    cases b <;> rfl
  rw [input]
  cases b with
  | false => exact marked_even w
  | true =>
    obtain ⟨out, hout, path⟩ := marked_odd w
    have output : value out = shortcut true n := by
      rw [hout, hw]
      simp only [shortcut, ite_true]
      simp only [Bool.toNat_true] at parity
      omega
    rw [← output, encode_value]
    exact path

inductive GuardedRun : List Bool → Nat → Nat → Prop where
  | nil (n : Nat) : GuardedRun [] n n
  | cons {steps : List Bool} {b : Bool} {start finish : Nat} :
      2 ≤ start → start % 2 = b.toNat →
      GuardedRun steps (shortcut b start) finish → GuardedRun (b :: steps) start finish

theorem GuardedRun.path {steps : List Bool} {n m : Nat} (run : GuardedRun steps n m) :
    Path (closed (encode n)) (closed (encode m)) := by
  induction run with
  | nil => exact Path.refl _
  | cons large parity _ ih => exact (marked_shortcut _ _ large parity).path.trans ih

theorem GuardedRun.marked {steps : List Bool} {n m : Nat} {b : Bool}
    (run : GuardedRun steps n m) (occurs : b ∈ steps) :
    Marked b (closed (encode n)) (closed (encode m)) := by
  induction run with
  | nil => simp at occurs
  | cons large parity tail ih =>
    rcases List.mem_cons.mp occurs with rfl | later
    · exact (marked_shortcut _ _ large parity).append tail.path
    · exact (ih later).prepend (marked_shortcut _ _ large parity).path

theorem valueFrom_affine (p : Nat) (suffix : Bits) :
    valueFrom p suffix = 2 ^ suffix.length * p + valueFrom 0 suffix := by
  have affine : ∀ q : Nat,
      valueFrom (p + q) suffix = 2 ^ suffix.length * p + valueFrom q suffix := by
    induction suffix generalizing p with
    | nil => intro q; simp [valueFrom]
    | cons b suffix ih =>
      intro q
      simp only [valueFrom, List.length_cons, Nat.pow_succ]
      rw [show 2 * (p + q) + b.toNat = 2 * p + (2 * q + b.toNat) by omega]
      rw [ih (2 * p) (2 * q + b.toNat)]
      simp [Nat.mul_assoc]
  simpa using affine 0

/-- Build exactly a bits, including leading zeroes, from a bounded suffix B. -/
def suffixBits : Nat → Nat → Bits
  | 0, _ => []
  | a + 1, n => suffixBits a (n / 2) ++ [n % 2 == 1]

theorem suffixBits_length (a B : Nat) : (suffixBits a B).length = a := by
  induction a generalizing B with
  | zero => rfl
  | succ a ih => simp [suffixBits, ih]

theorem suffixBits_value (a B : Nat) (bound : B < 2 ^ a) :
    valueFrom 0 (suffixBits a B) = B := by
  induction a generalizing B with
  | zero => simpa [suffixBits, valueFrom] using (Nat.eq_zero_of_le_zero (by simpa using bound)).symm
  | succ a ih =>
    have divBound : B / 2 < 2 ^ a := by rw [Nat.pow_succ] at bound; omega
    simp only [suffixBits, valueFrom_append, ih _ divBound, valueFrom]
    by_cases h : B % 2 = 1
    · simp [h]
      omega
    · have : B % 2 = 0 := by omega
      simp [this]
      omega

theorem encode_append_suffix (n a B : Nat) (positive : 0 < n) (bound : B < 2 ^ a) :
    encode (2 ^ a * n + B) = encode n ++ suffixBits a B := by
  have num : value (encode n ++ suffixBits a B) = 2 ^ a * n + B := by
    simp only [value, valueFrom_append, valueFrom_affine (valueFrom 1 (encode n)),
      suffixBits_length, suffixBits_value a B bound]
    change 2 ^ a * value (encode n) + B = 2 ^ a * n + B
    rw [value_encode n positive]
  rw [← num, encode_value]

/-- Arithmetic interface. Each pair has a bounded shared suffix and a guarded
trajectory containing the chosen parity. The trajectory and suffix width can
vary by pair. Injectivity of seq is unnecessary for the implication. -/
theorem no_arithmetic_clique {α : Type v} [Nonempty α] (W : WQO α) (I : Sym → α → α)
    (mono : WeakMono W I) (weak : WeakRules W I) (seq : Nat → Nat) (b : Bool)
    (positive : ∀ k, 0 < seq k) (strict : ∀ p u, DropsAt W I b p u)
    (links : ∀ i j, i < j → ∃ a B steps, B < 2 ^ a ∧ b ∈ steps ∧
      GuardedRun steps (2 ^ a * seq i + B) (2 ^ a * seq j + B)) :
    False := by
  apply no_clique W I mono weak (fun i => encode (seq i)) b strict
  intro i j ij
  obtain ⟨a, B, steps, bound, occurs, run⟩ := links i j ij
  refine ⟨suffixBits a B, ?_⟩
  have marked := run.marked occurs
  simpa only [encode_append_suffix _ a B (positive i) bound,
    encode_append_suffix _ a B (positive j) bound] using marked

/-- Same contextual criterion with the shared suffix specified as width and
value. The premise supplies a T derivation that visits the chosen rule. -/
theorem no_arithmetic_contextual_clique {α : Type v} [Nonempty α]
    (W : WQO α) (I : Sym → α → α) (lt : α → α → Prop)
    (compatible : ∀ {a b}, lt a b → ¬ W.le b a)
    (mono : WeakMono W I) (strictMono : StrictMono lt I) (weak : WeakRules W I)
    (seq : Nat → Nat) (r : Word × Word) (positive : ∀ k, 0 < seq k)
    (strict : ∀ p, lt (eval I r.2 p) (eval I r.1 p))
    (links : ∀ i j, i < j → ∃ a B, B < 2 ^ a ∧
      MarkedStep r (closed (encode (2 ^ a * seq i + B))) (closed (encode (2 ^ a * seq j + B)))) :
    False := by
  apply no_contextual_clique W I lt compatible mono strictMono weak (fun i => encode (seq i)) r strict
  intro i j ij
  obtain ⟨a, B, bound, marked⟩ := links i j ij
  refine ⟨suffixBits a B, ?_⟩
  simpa only [encode_append_suffix _ a B (positive i) bound,
    encode_append_suffix _ a B (positive j) bound] using marked

end PowerCliqueWQO
