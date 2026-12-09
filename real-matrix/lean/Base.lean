import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose

/-!
# collatz-T: common base for the Lean derivation of Corollary 1

The two analytic inputs of the paper are *statements* here (`TheoremA`, `StrictReduction`)
and are passed to every result as explicit hypotheses. Nothing is declared with `axiom`.

* `TheoremA` is Theorem A of the paper, word for word.
* `StrictReduction` is the consequence of Lemmas 2.1 and 2.2 that the corollary uses.
  It is weaker than the printed Lemma 2.2 in two ways, so the printed lemma implies it:
  its premise asks for the drop at every firing inside a word `L m R` (the printed lemma
  asks for it only along the canonical derivations, all of whose words have that shape),
  and its constants may depend on the model (the printed constants are absolute).
-/

namespace CollatzT

open Matrix BigOperators

/-- The alphabet of collatz-T: boundary letters `L`, `R`; bits `f`, `t`; trits `d0`, `d1`, `d2`. -/
inductive Letter
  | L | R | f | t | d0 | d1 | d2
  deriving DecidableEq, Repr

abbrev Word := List Letter

open Letter

/-- STATEMENT. The eleven rules of collatz-T, each as (left side, right side). -/
def rules : List (Word × Word) :=
  [ ([f, R], [R]), ([t, R], [d2, R]),
    ([f, d0], [d0, f]), ([f, d1], [d0, t]), ([f, d2], [d1, f]),
    ([t, d0], [d1, t]), ([t, d1], [d2, f]), ([t, d2], [d2, t]),
    ([L, d0], [L, t]), ([L, d1], [L, f, f]), ([L, d2], [L, f, t]) ]

/-- STATEMENT. The reversed system collatz-T^rev: both sides of every rule reversed. -/
def rulesRev : List (Word × Word) := rules.map fun p => (p.1.reverse, p.2.reverse)

section
variable {N : Type} [Fintype N] [DecidableEq N]

/-- STATEMENT. Written (left-to-right) order: `M_{s₁ ⋯ s_k} = M_{s₁} ⋯ M_{s_k}`, `M_ε = 1`. -/
def eval (M : Letter → Matrix N N ℝ) : Word → Matrix N N ℝ
  | [] => 1
  | s :: w => M s * eval M w

/-- STATEMENT. Entrywise nonnegative matrices weakly orienting every rule of `rs` in written order. -/
def WeakModel (M : Letter → Matrix N N ℝ) (rs : List (Word × Word)) : Prop :=
  (∀ s i j, 0 ≤ M s i j) ∧ ∀ p ∈ rs, ∀ i j, eval M p.2 i j ≤ eval M p.1 i j

/-- STATEMENT. The blend `U = (1-θ) P + θ Q`, `P = (M_f + M_t)/2`, `Q = (M_0 + M_1 + M_2)/3`. -/
noncomputable def blend (M : Letter → Matrix N N ℝ) (θ : ℝ) : Matrix N N ℝ :=
  (1 - θ) • ((1 / 2 : ℝ) • (M f + M t)) + θ • ((1 / 3 : ℝ) • (M d0 + M d1 + M d2))

/-- STATEMENT. The matrix whose entries Theorem A bounds: `M_L U^n (M_1 + M_2) M_R`. -/
noncomputable def G (M : Letter → Matrix N N ℝ) (θ : ℝ) (n : ℕ) : Matrix N N ℝ :=
  M L * blend M θ ^ n * (M d1 + M d2) * M R

/-- STATEMENT. `Φ(w) = Σ_{i,j} c_{ij} (M_w)_{ij}`. -/
def Phi (M : Letter → Matrix N N ℝ) (c : N → N → ℝ) (w : Word) : ℝ :=
  ∑ i, ∑ j, c i j * eval M w i j

end

/-- STATEMENT. Words `L m R` with `m` over the five middle letters. -/
def Framed (w : Word) : Prop :=
  ∃ m : Word, (∀ s ∈ m, s ≠ L ∧ s ≠ R) ∧ w = L :: (m ++ [R])

/-- STATEMENT. **Theorem A of the paper.** -/
def TheoremA : Prop :=
  ∀ (N : Type) [Fintype N] [DecidableEq N] (M : Letter → Matrix N N ℝ),
    WeakModel M rules → ∀ θ : ℝ, 0 < θ → θ < 1 →
      ∀ i j : N, ∃ C : ℝ, ∀ n : ℕ, G M θ n i j ≤ C

/-- STATEMENT. **Lemmas 2.1 and 2.2 of the paper, in the form the corollary uses.** -/
def StrictReduction : Prop :=
  ∀ (N : Type) [Fintype N] [DecidableEq N] (M : Letter → Matrix N N ℝ) (c : N → N → ℝ)
    (ρ : Word × Word) (δ θ : ℝ),
    WeakModel M rules → (∀ i j, 0 ≤ c i j) → ρ ∈ rules → 0 < δ → 0 < θ → θ < 1 →
    (∀ u v : Word, Framed (u ++ ρ.1 ++ v) →
        Phi M c (u ++ ρ.2 ++ v) + δ ≤ Phi M c (u ++ ρ.1 ++ v)) →
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        c₀ * δ * (n : ℝ) ≤ ∑ i, ∑ j, c i j * G M θ n i j


/-! ## Proved in this file (names and statements as announced) -/

section
variable {N : Type} [Fintype N] [DecidableEq N]

theorem eval_append (M : Letter → Matrix N N ℝ) (u v : Word) :
    eval M (u ++ v) = eval M u * eval M v := by
  induction u with
  | nil => simp [eval]
  | cons s u ih => simp [eval, ih, Matrix.mul_assoc]

theorem eval_nonneg {M : Letter → Matrix N N ℝ} (h : ∀ s i j, 0 ≤ M s i j) (w : Word) (i j : N) :
    0 ≤ eval M w i j := by
  induction w generalizing i j with
  | nil =>
    simp only [eval, Matrix.one_apply]
    split_ifs <;> norm_num
  | cons s w ih =>
    simp only [eval, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (h s i k) (ih k j)

omit [DecidableEq N] in
/-- helper: left multiplication by a nonnegative matrix preserves the entrywise order -/
theorem mul_le_left {P X Y : Matrix N N ℝ} (hP : ∀ i j, 0 ≤ P i j) (h : ∀ i j, X i j ≤ Y i j)
    (i j : N) : (P * X) i j ≤ (P * Y) i j := by
  simp only [Matrix.mul_apply]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k j) (hP i k)

omit [DecidableEq N] in
/-- helper: right multiplication by a nonnegative matrix preserves the entrywise order -/
theorem mul_le_right {Q X Y : Matrix N N ℝ} (hQ : ∀ i j, 0 ≤ Q i j) (h : ∀ i j, X i j ≤ Y i j)
    (i j : N) : (X * Q) i j ≤ (Y * Q) i j := by
  simp only [Matrix.mul_apply]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (h i k) (hQ k j)

/-- a weakly oriented rule weakly decreases every entry in every context -/
theorem eval_context_le {M : Letter → Matrix N N ℝ} {rs} (h : WeakModel M rs) {p} (hp : p ∈ rs)
    (u v : Word) (i j : N) : eval M (u ++ p.2 ++ v) i j ≤ eval M (u ++ p.1 ++ v) i j := by
  have hnn : ∀ w i j, 0 ≤ eval M w i j := eval_nonneg h.1
  have e1 : ∀ q : Word, eval M (u ++ q ++ v) = eval M u * eval M q * eval M v := by
    intro q
    rw [eval_append, eval_append]
  rw [e1, e1]
  exact mul_le_right (hnn v) (mul_le_left (hnn u) (h.2 p hp)) i j

theorem eval_transpose (M : Letter → Matrix N N ℝ) (w : Word) :
    eval (fun s => (M s)ᵀ) w = (eval M w.reverse)ᵀ := by
  induction w with
  | nil => simp [eval]
  | cons s w ih =>
    simp [eval, ih, eval_append, Matrix.transpose_mul]

theorem weakModel_transpose {M : Letter → Matrix N N ℝ} (h : WeakModel M rulesRev) :
    WeakModel (fun s => (M s)ᵀ) rules := by
  refine ⟨fun s i j => h.1 s j i, fun p hp i j => ?_⟩
  have hq : (p.1.reverse, p.2.reverse) ∈ rulesRev :=
    List.mem_map.2 ⟨p, hp, rfl⟩
  have := h.2 _ hq j i
  simpa [eval_transpose] using this

theorem weakModel_transpose' {M : Letter → Matrix N N ℝ} (h : WeakModel M rules) :
    WeakModel (fun s => (M s)ᵀ) rulesRev := by
  refine ⟨fun s i j => h.1 s j i, fun p hp i j => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  have := h.2 q hq j i
  simpa [eval_transpose] using this

theorem phi_transpose (M : Letter → Matrix N N ℝ) (c : N → N → ℝ) (w : Word) :
    Phi (fun s => (M s)ᵀ) (fun i j => c j i) w = Phi M c w.reverse := by
  unfold Phi
  rw [Finset.sum_comm]
  simp [eval_transpose]

/-- THE CORE STEP: under the two hypotheses no rule can drop `Φ` by a fixed `δ > 0`
at every firing inside framed words. -/
theorem no_strict_rule (hA : TheoremA) (hS : StrictReduction)
    (M : Letter → Matrix N N ℝ) (c : N → N → ℝ) (ρ : Word × Word) (δ : ℝ)
    (hM : WeakModel M rules) (hc : ∀ i j, 0 ≤ c i j) (hρ : ρ ∈ rules) (hδ : 0 < δ)
    (hdrop : ∀ u v : Word, Framed (u ++ ρ.1 ++ v) →
        Phi M c (u ++ ρ.2 ++ v) + δ ≤ Phi M c (u ++ ρ.1 ++ v)) : False := by
  obtain ⟨c₀, hc₀, n₀, hn⟩ :=
    hS N M c ρ δ (1 / 2) hM hc hρ hδ (by norm_num) (by norm_num) hdrop
  choose C hC using fun i j => hA N M hM (1 / 2) (by norm_num) (by norm_num) i j
  have hB : ∀ n : ℕ, ∑ i, ∑ j, c i j * G M (1 / 2) n i j ≤ ∑ i, ∑ j, c i j * C i j := by
    intro n
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hC i j n) (hc i j)
  have hpos : 0 < c₀ * δ := mul_pos hc₀ hδ
  obtain ⟨m, hm⟩ := exists_nat_gt ((∑ i, ∑ j, c i j * C i j) / (c₀ * δ))
  have h1 := hn (max n₀ m) (le_max_left _ _)
  have h2 := hB (max n₀ m)
  have h3 : c₀ * δ * (m : ℝ) ≤ c₀ * δ * ((max n₀ m : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.2 (le_max_right _ _)) hpos.le
  rw [div_lt_iff₀ hpos] at hm
  nlinarith

/-- helper: a framed word whose first infix contains `L` has nothing to its left -/
theorem framed_left_aux {u v x : Word} (hx : L ∈ x) (h : Framed (u ++ x ++ v)) : u = [] := by
  obtain ⟨m, hm, e⟩ := h
  cases u with
  | nil => rfl
  | cons a u' =>
    exfalso
    simp only [List.cons_append, List.cons.injEq] at e
    have hmem : L ∈ m ++ [R] := by
      rw [← e.2]
      simp [hx]
    rcases List.mem_append.1 hmem with h1 | h1
    · exact (hm L h1).1 rfl
    · simp at h1

/-- helper: a framed word whose infix ends in `R` has nothing to its right -/
theorem framed_right_aux {u v y : Word} (h : Framed (u ++ (y ++ [R]) ++ v)) : v = [] := by
  obtain ⟨m, hm, e⟩ := h
  have e' := congrArg List.reverse e
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.append_assoc] at e'
  generalize hv : v.reverse = r at e'
  cases r with
  | nil => simpa using hv
  | cons b v' =>
    exfalso
    simp only [List.cons_append, List.cons.injEq] at e'
    obtain ⟨rfl, e2⟩ := e'
    have hmem : R ∈ m.reverse ++ [L] := by
      rw [← e2]
      simp
    rcases List.mem_append.1 hmem with h1 | h1
    · exact (hm R (List.mem_reverse.1 h1)).2 rfl
    · simp at h1

/-- every word occurring left of a rule's left side inside a framed word, and right of it:
the shape facts the parts need -/
theorem framed_left_rule {u v : Word} {p : Word × Word}
    (hp : p ∈ [(([L, d0] : Word), ([L, t] : Word)), ([L, d1], [L, f, f]), ([L, d2], [L, f, t])])
    (h : Framed (u ++ p.1 ++ v)) : u = [] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> exact framed_left_aux (by simp) h

theorem framed_right_rule {u v : Word} {p : Word × Word}
    (hp : p ∈ [(([f, R] : Word), ([R] : Word)), ([t, R], [d2, R])])
    (h : Framed (u ++ p.1 ++ v)) : v = [] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact framed_right_aux (y := [f]) h
  · exact framed_right_aux (y := [t]) h

/-- written-order affine composition `I_{s w} = I_s ∘ I_w`: `A_{sw} = A_s A_w`, `b_{sw} = A_s b_w + b_s` -/
def affA (A : Letter → Matrix N N ℝ) : Word → Matrix N N ℝ := eval A

def affb (A : Letter → Matrix N N ℝ) (b : Letter → N → ℝ) : Word → N → ℝ
  | [] => 0
  | s :: w => A s *ᵥ affb A b w + b s

/-- the homogeneous lift `H_s = [[A_s, b_s], [0, 1]]` on `N ⊕ Unit` -/
def lift (A : Letter → Matrix N N ℝ) (b : Letter → N → ℝ) (s : Letter) :
    Matrix (N ⊕ Unit) (N ⊕ Unit) ℝ :=
  Matrix.fromBlocks (A s) (fun i _ => b s i) 0 1

theorem eval_lift (A : Letter → Matrix N N ℝ) (b : Letter → N → ℝ) (w : Word) :
    eval (lift A b) w = Matrix.fromBlocks (eval A w) (fun i _ => affb A b w i) 0 1 := by
  induction w with
  | nil =>
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [eval, affb, Matrix.one_apply, Matrix.fromBlocks]
  | cons s w ih =>
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [eval, ih, lift, affb, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.fromBlocks]

end

#print axioms CollatzT.no_strict_rule
#print axioms CollatzT.eval_lift

end CollatzT
