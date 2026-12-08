import PowerCliqueAmplify
import PowerCliqueBarrier
import PowerCliqueSlopes

namespace OnePair
open PowerCliqueWQO
open PowerCliqueAmplify (prefixAt prefix_succ)
universe u

variable {X : Type u}

/-- The public power-prefix notation agrees with the literal word L f^n. -/
theorem prefix_literal (I : Sym → X → X) (p : X) (n : Nat) :
    prefixAt I p n = eval I ([Sym.L] ++ List.replicate n Sym.f) p := by
  induction n with
  | zero => simp [prefixAt, encode, binaryPrefix, eval]
  | succ n ih =>
    simp only [prefix_succ, ih, List.replicate_succ', ← List.append_assoc, eval_append, eval]

def Preserves (le : X → X → Prop) (I : Sym → X → X) : Prop :=
  ∀ s {a b}, le a b → le (I s a) (I s b)

def WeakRules (le : X → X → Prop) (I : Sym → X → X) : Prop :=
  ∀ r ∈ rules, ∀ x, le (eval I r.2 x) (eval I r.1 x)

private theorem word_mono {le : X → X → Prop} {I : Sym → X → X}
    (mono : Preserves le I) (w : Word) {a b : X} (h : le a b) :
    le (eval I w a) (eval I w b) := by
  induction w generalizing a b with
  | nil => exact h
  | cons s w ih => exact ih (mono s h)

private theorem weak_path {le : X → X → Prop} {I : Sym → X → X}
    (refl : ∀ a, le a a) (trans : ∀ {a b c}, le a b → le b c → le a c)
    (mono : Preserves le I) (weak : WeakRules le I) {a b : Word}
    (path : Path a b) (p : X) : le (eval I b p) (eval I a p) := by
  induction path with
  | refl => exact refl _
  | tail _ step ih =>
    apply trans _ ih
    cases step with
    | context left right hr =>
      simpa only [eval_append] using word_mono mono right (weak _ hr (eval I left p))

/-- If a pair is ordered, any common number of applications of f preserves it. -/
private theorem shift_pair {le : X → X → Prop} {I : Sym → X → X}
    (mono : Preserves le I) (p : X) {i j : Nat}
    (pair : le (prefixAt I p i) (prefixAt I p j)) (k : Nat) :
    le (prefixAt I p (i+k)) (prefixAt I p (j+k)) := by
  induction k with
  | zero => exact pair
  | succ k ih => simpa only [Nat.add_succ,prefix_succ] using mono .f ih

/-- Only one input and one increasing pair are needed. Strictness is tested
only at states reachable from this input by evaluation of a word. -/
theorem no_strict_reachable (le lt : X → X → Prop) (I : Sym → X → X)
    (refl : ∀ a, le a a) (trans : ∀ {a b c}, le a b → le b c → le a c)
    (compatible : ∀ {a b}, lt a b → ¬ le b a)
    (mono : Preserves le I) (strictMono : StrictMono lt I) (weak : WeakRules le I)
    (p : X) (i j : Nat) (ij : i < j)
    (pair : le (prefixAt I p i) (prefixAt I p j))
    (rule : Word × Word) (hr : rule ∈ rules) :
    ¬ ∀ left : Word, lt (eval I rule.2 (eval I left p)) (eval I rule.1 (eval I left p)) := by
  intro strict
  let m := i+10
  let d := j-i
  have hd : 0 < d := by dsimp [d]; omega
  have window : m+d = j+10 := by dsimp [m,d]; omega
  have base : le (prefixAt I p m) (prefixAt I p (m+d)) := by
    rw [window]
    exact shift_pair mono p pair 10
  have multiples (h : Nat) : le (prefixAt I p m) (prefixAt I p (m+h*d)) := by
    induction h with
    | zero => simpa using refl (prefixAt I p m)
    | succ h ih =>
      apply trans ih
      simpa only [Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
        using shift_pair mono p base (h*d)
  obtain ⟨h,a,B,_,bound,marked⟩ :=
    PowerCliqueBarrier.all_rule_hits PowerCliqueSlopes.slopeGaps m d (by dsimp [m]; omega) hd
  obtain ⟨_,left,right,before,after⟩ := marked rule hr
  let suffix := (suffixBits a B).map bit ++ [Sym.R]
  have extend (n : Nat) : eval I (closed (encode (2^a * 2^n + B))) p =
      eval I suffix (prefixAt I p n) := by
    rw [encode_append_suffix _ _ _ (Nat.two_pow_pos n) bound, closed_append, eval_append]
    rfl
  have comparison := word_mono mono suffix (multiples h)
  rw [← extend _, ← extend _] at comparison
  have reverse := trans (weak_path refl trans mono weak before p)
                    (trans comparison (weak_path refl trans mono weak after p))
  apply compatible (eval_strict_mono strictMono right (strict left))
  simpa only [eval_append] using reverse

/-- Leftmost-first on the displayed rules (standard T reversed), on a preorder
with an increasing pair at one input. The exponents have no lower cutoff. -/
theorem no_uniform_rule_LR (le lt : X → X → Prop) (I : Sym → X → X)
    (refl : ∀ a, le a a) (trans : ∀ {a b c}, le a b → le b c → le a c)
    (compatible : ∀ {a b}, lt a b → ¬ le b a)
    (mono : Preserves le I) (strictMono : StrictMono lt I) (weak : WeakRules le I)
    (pair : ∃ (p : X) (i j : Nat), i < j ∧ le (prefixAt I p i) (prefixAt I p j)) :
    ∀ rule ∈ rules, ¬ ∀ x, lt (eval I rule.2 x) (eval I rule.1 x) := by
  obtain ⟨p,i,j,ij,good⟩ := pair
  intro rule hr strict
  exact no_strict_reachable le lt I refl trans compatible mono strictMono weak
    p i j ij good rule hr (fun left => strict (eval I left p))

/-- Reverse comparisons are already excluded by pointwise strictness of the
power halvings. Forward comparisons require a separate marked-link hypothesis. -/
theorem no_reverse_of_halvings (le : X → X → Prop) (I : Sym → X → X)
    (refl : ∀ a, le a a) (trans : ∀ {a b c}, le a b → le b c → le a c)
    (mono : Preserves le I) (weak : WeakRules le I) (p : X)
    (halves : ∀ k, ¬ le (I .R (prefixAt I p (k+1))) (I .R (prefixAt I p k)))
    (i j : Nat) (ij : i < j) : ¬ le (prefixAt I p j) (prefixAt I p i) := by
  let q := fun n => I .R (prefixAt I p n)
  have step (n : Nat) : le (q n) (q (n+1)) := by
    have h := weak ([Sym.f,Sym.R],[Sym.R]) (by decide) (prefixAt I p n)
    simpa only [q, prefix_succ, eval] using h
  have many (n k : Nat) : le (q n) (q (n+k)) := by
    induction k with
    | zero => exact refl _
    | succ k ih => exact trans ih (step (n+k))
  intro backwards
  have forward : le (q (i+1)) (q j) := by
    have eq : i+1+(j-(i+1)) = j := by omega
    simpa only [eq] using many (i+1) (j-(i+1))
  exact halves i (trans forward (mono .R backwards))

/-- A chosen rule is strictly oriented at every word-reachable comparison site
from p. Additionally fR → R strictly separates the consecutive closed powers
in the direction needed to rule out backwards comparison. -/
theorem prefix_antichain (le lt : X → X → Prop) (I : Sym → X → X)
    (refl : ∀ a, le a a) (trans : ∀ {a b c}, le a b → le b c → le a c)
    (compatible : ∀ {a b}, lt a b → ¬ le b a)
    (mono : Preserves le I) (strictMono : StrictMono lt I) (weak : WeakRules le I)
    (p : X) (rule : Word × Word) (hr : rule ∈ rules)
    (forward : ∀ left : Word, lt (eval I rule.2 (eval I left p)) (eval I rule.1 (eval I left p)))
    (halves : ∀ k, ¬ le (I .R (prefixAt I p (k+1))) (I .R (prefixAt I p k)))
    (i j : Nat) (ij : i < j) :
    (¬ le (prefixAt I p i) (prefixAt I p j)) ∧ (¬ le (prefixAt I p j) (prefixAt I p i)) :=
  ⟨fun pair => no_strict_reachable le lt I refl trans compatible mono strictMono weak
      p i j ij pair rule hr forward,
   no_reverse_of_halvings le I refl trans mono weak p halves i j ij⟩

/-- In particular, if the even terminal rule is strict at all word-reachable
states from p, it supplies the forward and halving hypotheses simultaneously. -/
theorem prefix_antichain_of_fR (le lt : X → X → Prop) (I : Sym → X → X)
    (refl : ∀ a, le a a) (trans : ∀ {a b c}, le a b → le b c → le a c)
    (compatible : ∀ {a b}, lt a b → ¬ le b a)
    (mono : Preserves le I) (strictMono : StrictMono lt I) (weak : WeakRules le I)
    (p : X) (strict : ∀ left : Word,
      lt (I .R (eval I left p)) (I .R (I .f (eval I left p))))
    (i j : Nat) (ij : i < j) :
    (¬ le (prefixAt I p i) (prefixAt I p j)) ∧ (¬ le (prefixAt I p j) (prefixAt I p i)) := by
  apply prefix_antichain le lt I refl trans compatible mono strictMono weak
    p ([Sym.f,Sym.R],[Sym.R]) (by decide) strict _ i j ij
  intro k
  rw [prefix_succ]
  exact compatible (strict (binaryPrefix (encode (2^k))))

/-- Equality on the naturals admits a good pair on a constant prefix orbit
while the identity sequence has no good pair. -/
theorem one_pair_without_wqo :
    (∃ (p : Nat) (i j : Nat), i < j ∧
      prefixAt (fun _ x => x) p i = prefixAt (fun _ x => x) p j) ∧
    ¬ (∀ s : Nat → Nat, ∃ i j, i < j ∧ s i = s j) := by
  constructor
  · exact ⟨0,0,1,by decide,by rw [prefix_succ]⟩
  · intro allPairs
    obtain ⟨i,j,hij,eq⟩ := allPairs id
    exact (Nat.ne_of_lt hij) eq

end OnePair
