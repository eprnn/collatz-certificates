import HBase
import HPart1
import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp

/-!
# Corollary 1(2): core matrix interpretations for unary term rewriting (FSCD 2026, Theorem 18)

A string `s₁ ⋯ s_k` is the unary term `s₁(⋯ s_k(x))`. Each letter is interpreted by an affine
map `α(s)(x) = F₀(s) + F₁(s) x` on `N × N` real matrices, composed in written order. Theorem 18
of Thiemann, Hofbauer, Le Huitouze, Waldmann (FSCD 2026), for unary symbols and `D = E_I`
(resp. `M_I`), asks: (1) every coefficient `F₁(s) ∈ D`; (2) every `α(s)` maps `D` into `D`;
(3) `α(ℓ) - α(r) ∈ N` on `D` for the weak rules; (4) `α(ℓ) - α(r) ∈ P_{I,δ}` (resp. `L_{I,δ}`)
on `D` for the strict rule. Constant parts `F₀(s)` may have negative entries (FSCD Lemma 24,
Example 25). Conditions (3) and (4) are stated pointwise on `D`, as in the theorem.

We show that under the single hypothesis `Barrier rs` no such interpretation removes a rule of
the system or of the reversed system. The coefficient half of FSCD Lemma 24 that the proof needs is
proved here (`coeff_le_of_pointwise`), not assumed.

* `E_I`: the shift `y = x - 1_I` turns each `α(s)` into a nonnegative affine map; its homogeneous
  `2N × 2N` lift is a nonnegative matrix interpretation.
* `M_I`, `|I| ≥ 2`: test matrices with a zero column force `F₀(s) ≥ 0`; the unshifted lift works.
* `M_I`, `|I| = 1`: `M_I = E_I` and `L_{I,δ} = P_{I,δ}`.
-/

namespace CollatzH

open Matrix BigOperators Letter

section
variable {N : Type} [Fintype N] [DecidableEq N]

/-- STATEMENT. Written-order composition of unary affine interpretations:
`α(ε)(x) = x`, `α(s w)(x) = F₀(s) + F₁(s) · α(w)(x)`. -/
def uapp (F0 F1 : Letter → Matrix N N ℝ) : Word → Matrix N N ℝ → Matrix N N ℝ
  | [], x => x
  | s :: w, x => F0 s + F1 s * uapp F0 F1 w x

/-- STATEMENT. `1_I`: the diagonal matrix with `1` at the indices of `I`. -/
def oneI (I : Finset N) : Matrix N N ℝ := Matrix.diagonal fun i => if i ∈ I then 1 else 0

omit [DecidableEq N] in
theorem uapp_append (F0 F1 : Letter → Matrix N N ℝ) (u w : Word) (x : Matrix N N ℝ) :
    uapp F0 F1 (u ++ w) x = uapp F0 F1 u (uapp F0 F1 w x) := by
  induction u with
  | nil => rfl
  | cons s u ih => simp [uapp, ih]

theorem uapp_affine (F0 F1 : Letter → Matrix N N ℝ) (w : Word) (x : Matrix N N ℝ) :
    uapp F0 F1 w x = uapp F0 F1 w 0 + eval F1 w * x := by
  induction w with
  | nil => simp [uapp, eval]
  | cons s w ih =>
    simp only [uapp, eval]
    rw [ih, Matrix.mul_add, Matrix.mul_assoc]
    abel

theorem uapp_sub (F0 F1 : Letter → Matrix N N ℝ) (w : Word) (x y : Matrix N N ℝ) :
    uapp F0 F1 w x - uapp F0 F1 w y = eval F1 w * (x - y) := by
  rw [uapp_affine F0 F1 w x, uapp_affine F0 F1 w y, Matrix.mul_sub]
  abel

/-- a real number line that stays nonnegative for all `t ≥ 0` has nonnegative slope -/
theorem slope_nonneg {a b : ℝ} (h : ∀ t : ℝ, 0 ≤ t → 0 ≤ a + t * b) : 0 ≤ b := by
  by_contra hb'
  have hb : b < 0 := lt_of_not_ge hb'
  have hb0 : b ≠ 0 := hb.ne
  have ht : 0 ≤ (|a| + 1) / -b := div_nonneg (by positivity) (by linarith)
  have h1 := h _ ht
  have h2 : (|a| + 1) / -b * b = -(|a| + 1) := by
    field_simp
  have h3 : a ≤ |a| := le_abs_self a
  linarith

/-- the single-entry matrix `E_{ab}` -/
def unitE (a b : N) : Matrix N N ℝ := fun r c => if r = a ∧ c = b then 1 else 0

omit [Fintype N] in
theorem unitE_nonneg (a b : N) (r c : N) : 0 ≤ unitE a b r c := by
  unfold unitE; split_ifs <;> norm_num

theorem mul_unitE_apply (K : Matrix N N ℝ) (a b i : N) : (K * unitE a b) i b = K i a := by
  simp [Matrix.mul_apply, unitE]

/-- THE COEFFICIENT HALF OF FSCD LEMMA 24 (proved): if `c + K x ≥ 0` on a family containing
`x₀ + t E_{ab}` for every `t ≥ 0` and every `a b`, then `K ≥ 0`. -/
theorem coeff_nonneg_of_pointwise {S : Set (Matrix N N ℝ)} {c K x0 : Matrix N N ℝ}
    (hS : ∀ a b : N, ∀ t : ℝ, 0 ≤ t → x0 + t • unitE a b ∈ S)
    (h : ∀ x ∈ S, ∀ i j, 0 ≤ (c + K * x) i j) (i a : N) : 0 ≤ K i a := by
  refine slope_nonneg (a := (c + K * x0) i a) fun t ht => ?_
  have := h _ (hS a a t ht) i a
  have e : (c + K * (x0 + t • unitE a a)) i a = (c + K * x0) i a + t * K i a := by
    rw [Matrix.mul_add, Matrix.mul_smul]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_unitE_apply]
    ring
  linarith

/-! ## Domain facts for `E_I` and `M_I` used below -/

omit [Fintype N] in
theorem oneI_mem_EI (I : Finset N) : oneI I ∈ EI I := by
  refine ⟨fun i j => ?_, fun i hi => ?_⟩
  · unfold oneI; rw [Matrix.diagonal_apply]; split_ifs <;> norm_num
  · simp [oneI, hi]

omit [Fintype N] in
theorem add_unitE_mem_EI {I : Finset N} {x : Matrix N N ℝ} (hx : x ∈ EI I) (a b : N) {t : ℝ}
    (ht : 0 ≤ t) : x + t • unitE a b ∈ EI I := by
  refine ⟨fun i j => ?_, fun i hi => ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_nonneg (hx.1 i j) (mul_nonneg ht (unitE_nonneg a b i j))
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have := mul_nonneg ht (unitE_nonneg a b i i)
    linarith [hx.2 i hi]

omit [Fintype N] in
theorem add_unitE_mem_MI {I : Finset N} {x : Matrix N N ℝ} (hx : x ∈ MI I) (a b : N) {t : ℝ}
    (ht : 0 ≤ t) : x + t • unitE a b ∈ MI I := by
  refine ⟨fun i j => ?_, fun i hi => ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_nonneg (hx.1 i j) (mul_nonneg ht (unitE_nonneg a b i j))
  · obtain ⟨j, hj, h1⟩ := hx.2 i hi
    refine ⟨j, hj, ?_⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have := mul_nonneg ht (unitE_nonneg a b i j)
    linarith

omit [Fintype N] in
theorem one_mem_MI (I : Finset N) : (1 : Matrix N N ℝ) ∈ MI I :=
  ⟨one_nonneg', fun i hi => ⟨i, hi, by simp⟩⟩

/-! ## The `E_I` case -/

/-- STATEMENT. FSCD 2026 Theorem 18, conditions 1-3, unary symbols, `D = E_I`, rules `rs`. -/
def UnaryWeakE (I : Finset N) (F0 F1 : Letter → Matrix N N ℝ) (rs : List (Word × Word)) : Prop :=
  (∀ s, F1 s ∈ EI I) ∧ (∀ s, ∀ x ∈ EI I, F0 s + F1 s * x ∈ EI I) ∧
  ∀ p ∈ rs, ∀ x ∈ EI I, ∀ i j, uapp F0 F1 p.2 x i j ≤ uapp F0 F1 p.1 x i j

omit [DecidableEq N] in
theorem uapp_mem_EI {I : Finset N} {F0 F1 : Letter → Matrix N N ℝ} {rs}
    (hW : UnaryWeakE I F0 F1 rs) (w : Word) {x : Matrix N N ℝ} (hx : x ∈ EI I) :
    uapp F0 F1 w x ∈ EI I := by
  induction w with
  | nil => exact hx
  | cons s w ih => exact hW.2.1 s _ ih

/-- the shifted homogeneous lift `[[F₁(s), α(s)(1_I) - 1_I], [0, 1]]` on `N ⊕ N` -/
def liftE (I : Finset N) (F0 F1 : Letter → Matrix N N ℝ) (s : Letter) :
    Matrix (N ⊕ N) (N ⊕ N) ℝ :=
  Matrix.fromBlocks (F1 s) (F0 s + F1 s * oneI I - oneI I) 0 1

theorem eval_liftE (I : Finset N) (F0 F1 : Letter → Matrix N N ℝ) (w : Word) :
    eval (liftE I F0 F1) w =
      Matrix.fromBlocks (eval F1 w) (uapp F0 F1 w (oneI I) - oneI I) 0 1 := by
  induction w with
  | nil => simp [eval, uapp, Matrix.fromBlocks_one]
  | cons s w ih =>
    simp only [eval]
    rw [ih, liftE, Matrix.fromBlocks_multiply]
    simp only [uapp, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one]
    congr 1
    rw [Matrix.mul_sub]
    abel

/-- the shifted constant part is nonnegative: condition (2) at `x = 1_I` -/
theorem shift_nonneg {I : Finset N} {F0 F1 : Letter → Matrix N N ℝ} {rs}
    (hW : UnaryWeakE I F0 F1 rs) (s : Letter) (i j : N) :
    0 ≤ (F0 s + F1 s * oneI I - oneI I) i j := by
  have hm := hW.2.1 s _ (oneI_mem_EI I)
  rw [Matrix.sub_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ I
    · have h1 : oneI I i i = 1 := by simp [oneI, hi]
      have := hm.2 i hi
      linarith
    · have h1 : oneI I i i = 0 := by simp [oneI, hi]
      have := hm.1 i i
      linarith
  · have h1 : oneI I i j = 0 := by simp [oneI, Matrix.diagonal_apply_ne _ hij]
    have := hm.1 i j
    linarith

theorem liftE_weak {I : Finset N} {F0 F1 : Letter → Matrix N N ℝ} {rs}
    (hW : UnaryWeakE I F0 F1 rs) : WeakModel (liftE I F0 F1) rs := by
  refine ⟨fun s i j => ?_, fun p hp i j => ?_⟩
  · rcases i with i | i <;> rcases j with j | j
    · exact (hW.1 s).1 i j
    · exact shift_nonneg hW s i j
    · simp [liftE]
    · simpa [liftE] using one_nonneg' i j
  · rw [eval_liftE, eval_liftE]
    rcases i with i | i <;> rcases j with j | j
    · -- coefficients: the proved half of Lemma 24
      simp only [Matrix.fromBlocks_apply₁₁]
      have key : ∀ x ∈ EI I, ∀ a b,
          0 ≤ ((uapp F0 F1 p.1 0 - uapp F0 F1 p.2 0) + (eval F1 p.1 - eval F1 p.2) * x) a b := by
        intro x hx a b
        have h := hW.2.2 p hp x hx a b
        rw [uapp_affine F0 F1 p.1 x, uapp_affine F0 F1 p.2 x] at h
        rw [Matrix.sub_mul]
        simp only [Matrix.add_apply, Matrix.sub_apply] at h ⊢
        linarith
      have := coeff_nonneg_of_pointwise (S := EI I) (x0 := oneI I)
        (fun a b t ht => add_unitE_mem_EI (oneI_mem_EI I) a b ht) key i j
      simp only [Matrix.sub_apply] at this
      linarith
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.sub_apply]
      have := hW.2.2 p hp _ (oneI_mem_EI I) i j
      linarith
    · simp
    · simp

/-- the strict difference, in any context, keeps an entry `≥ δ` in the top-right block -/
theorem liftE_strict_entry {I : Finset N} {F0 F1 : Letter → Matrix N N ℝ} {rs}
    (hW : UnaryWeakE I F0 F1 rs) {ρ : Word × Word} {δ : ℝ}
    (hstrict : ∀ x ∈ EI I, uapp F0 F1 ρ.1 x - uapp F0 F1 ρ.2 x ∈ PI I δ) (u v : Word) :
    ∃ i j, δ ≤ eval (liftE I F0 F1) (u ++ ρ.1 ++ v) i j -
      eval (liftE I F0 F1) (u ++ ρ.2 ++ v) i j := by
  have hx' := uapp_mem_EI hW v (oneI_mem_EI I)
  obtain ⟨hA0, i, hi, j, hj, hAij⟩ := hstrict _ hx'
  refine ⟨Sum.inl i, Sum.inr j, ?_⟩
  rw [eval_liftE, eval_liftE]
  simp only [Matrix.fromBlocks_apply₁₂, Matrix.sub_apply]
  have e : ∀ q : Word, uapp F0 F1 (u ++ q ++ v) (oneI I) =
      uapp F0 F1 u (uapp F0 F1 q (uapp F0 F1 v (oneI I))) := fun q => by
    rw [uapp_append, uapp_append]
  rw [e, e]
  have hs := uapp_sub F0 F1 u (uapp F0 F1 ρ.1 (uapp F0 F1 v (oneI I)))
    (uapp F0 F1 ρ.2 (uapp F0 F1 v (oneI I)))
  have hu : eval F1 u ∈ EI I := eval_mem (isDomain_EI I) hW.1 u
  have h1 := le_mul_apply hu.1 hA0 i i j
  have h2 : (uapp F0 F1 ρ.1 (uapp F0 F1 v (oneI I)) - uapp F0 F1 ρ.2 (uapp F0 F1 v (oneI I))) i j
      ≤ eval F1 u i i * (uapp F0 F1 ρ.1 (uapp F0 F1 v (oneI I)) -
        uapp F0 F1 ρ.2 (uapp F0 F1 v (oneI I))) i j :=
    le_mul_of_one_le_left (hA0 i j) (hu.2 i hi)
  have h3 := congrArg (fun X => X i j) hs
  simp only [Matrix.sub_apply] at h3 h1 h2 hAij
  linarith

/-- **Corollary 1(2), `D = E_I`, the system.** -/
theorem cor1_2_E {rs : List (Word × Word)} (hB : Barrier rs) (I : Finset N)
    (F0 F1 : Letter → Matrix N N ℝ) (hW : UnaryWeakE I F0 F1 rs)
    (ρ : Word × Word) (hρ : ρ ∈ rs) (δ : ℝ) (hδ : 0 < δ)
    (hstrict : ∀ x ∈ EI I, uapp F0 F1 ρ.1 x - uapp F0 F1 ρ.2 x ∈ PI I δ) : False :=
  no_strict_rule_all hB (liftE I F0 F1) (fun _ _ => 1) ρ δ (liftE_weak hW)
    (fun _ _ => zero_le_one) hρ hδ fun u v =>
      phi_drop_of_entry (eval_context_le (liftE_weak hW) hρ u v)
        (liftE_strict_entry hW hstrict u v)

/-- **Corollary 1(2), `D = E_I`, the reversed system.** -/
theorem cor1_2_E_rev {rs : List (Word × Word)} (hB : Barrier rs) (I : Finset N)
    (F0 F1 : Letter → Matrix N N ℝ) (hW : UnaryWeakE I F0 F1 (rev rs))
    (ρ : Word × Word) (hρ : ρ ∈ (rev rs)) (δ : ℝ) (hδ : 0 < δ)
    (hstrict : ∀ x ∈ EI I, uapp F0 F1 ρ.1 x - uapp F0 F1 ρ.2 x ∈ PI I δ) : False :=
  no_strict_rule_rev_all hB (liftE I F0 F1) (fun _ _ => 1) ρ δ (liftE_weak hW)
    (fun _ _ => zero_le_one) hρ hδ fun u v =>
      phi_drop_of_entry (eval_context_le (liftE_weak hW) hρ u v)
        (liftE_strict_entry hW hstrict u v)

/-! ## The `M_I` case -/

/-- STATEMENT. FSCD 2026 Theorem 18, conditions 1-3, unary symbols, `D = M_I`, rules `rs`. -/
def UnaryWeakM (I : Finset N) (F0 F1 : Letter → Matrix N N ℝ) (rs : List (Word × Word)) : Prop :=
  (∀ s, F1 s ∈ MI I) ∧ (∀ s, ∀ x ∈ MI I, F0 s + F1 s * x ∈ MI I) ∧
  ∀ p ∈ rs, ∀ x ∈ MI I, ∀ i j, uapp F0 F1 p.2 x i j ≤ uapp F0 F1 p.1 x i j

omit [DecidableEq N] in
theorem uapp_mem_MI {I : Finset N} {F0 F1 : Letter → Matrix N N ℝ} {rs}
    (hW : UnaryWeakM I F0 F1 rs) (w : Word) {x : Matrix N N ℝ} (hx : x ∈ MI I) :
    uapp F0 F1 w x ∈ MI I := by
  induction w with
  | nil => exact hx
  | cons s w ih => exact hW.2.1 s _ ih

omit [Fintype N] [DecidableEq N] in
/-- for a one-element index set, `M_I = E_I` -/
theorem MI_singleton (a : N) : MI ({a} : Finset N) = EI {a} := by
  ext A
  simp only [MI, EI, Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq, exists_eq_left]

omit [Fintype N] [DecidableEq N] in
/-- for a one-element index set, `L_{I,δ} = P_{I,δ}` -/
theorem LI_singleton (a : N) (δ : ℝ) : LI ({a} : Finset N) δ = PI {a} δ := by
  ext A
  simp only [LI, PI, Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq, exists_eq_left]

/-- the test matrix with ones in column `j'` at the rows of `I` -/
def colI (I : Finset N) (j' : N) : Matrix N N ℝ := fun r c => if r ∈ I ∧ c = j' then 1 else 0

omit [Fintype N] in
theorem colI_mem_MI {I : Finset N} {j' : N} (hj' : j' ∈ I) : colI I j' ∈ MI I := by
  refine ⟨fun r c => ?_, fun i hi => ⟨j', hj', ?_⟩⟩
  · unfold colI; split_ifs <;> norm_num
  · simp [colI, hi]

theorem mul_colI_apply_ne (K : Matrix N N ℝ) (I : Finset N) {j' j : N} (h : j ≠ j') (i : N) :
    (K * colI I j') i j = 0 := by
  simp [Matrix.mul_apply, colI, h]

omit [Fintype N] [DecidableEq N] in
theorem exists_ne_mem {I : Finset N} {a b : N} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) (j : N) :
    ∃ j' ∈ I, j' ≠ j := by
  by_cases h : a = j
  · exact ⟨b, hb, fun h' => hab (h.trans h'.symm)⟩
  · exact ⟨a, ha, h⟩

/-- with two indices in `I`, condition (2) on zero-column test matrices forces `F₀(s) ≥ 0` -/
theorem F0_nonneg_of_two {I : Finset N} {F0 F1 : Letter → Matrix N N ℝ} {rs}
    (hW : UnaryWeakM I F0 F1 rs) (htwo : ∀ j, ∃ j' ∈ I, j' ≠ j) (s : Letter) (i j : N) :
    0 ≤ F0 s i j := by
  obtain ⟨j', hj', hne⟩ := htwo j
  have hm := (hW.2.1 s _ (colI_mem_MI hj')).1 i j
  rw [Matrix.add_apply, mul_colI_apply_ne _ _ (Ne.symm hne)] at hm
  simpa using hm

/-- the unshifted homogeneous lift `[[F₁(s), F₀(s)], [0, 1]]` on `N ⊕ N` -/
def liftM (F0 F1 : Letter → Matrix N N ℝ) (s : Letter) : Matrix (N ⊕ N) (N ⊕ N) ℝ :=
  Matrix.fromBlocks (F1 s) (F0 s) 0 1

theorem eval_liftM (F0 F1 : Letter → Matrix N N ℝ) (w : Word) :
    eval (liftM F0 F1) w = Matrix.fromBlocks (eval F1 w) (uapp F0 F1 w 0) 0 1 := by
  induction w with
  | nil => simp [eval, uapp, Matrix.fromBlocks_one]
  | cons s w ih =>
    simp only [eval]
    rw [ih, liftM, Matrix.fromBlocks_multiply]
    simp only [uapp, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one]
    congr 1
    abel

theorem liftM_weak {I : Finset N} {F0 F1 : Letter → Matrix N N ℝ} {rs}
    (hW : UnaryWeakM I F0 F1 rs) (htwo : ∀ j, ∃ j' ∈ I, j' ≠ j) :
    WeakModel (liftM F0 F1) rs := by
  refine ⟨fun s i j => ?_, fun p hp i j => ?_⟩
  · rcases i with i | i <;> rcases j with j | j
    · exact (hW.1 s).1 i j
    · exact F0_nonneg_of_two hW htwo s i j
    · simp [liftM]
    · simpa [liftM] using one_nonneg' i j
  · rw [eval_liftM, eval_liftM]
    rcases i with i | i <;> rcases j with j | j
    · simp only [Matrix.fromBlocks_apply₁₁]
      have key : ∀ x ∈ MI I, ∀ a b,
          0 ≤ ((uapp F0 F1 p.1 0 - uapp F0 F1 p.2 0) + (eval F1 p.1 - eval F1 p.2) * x) a b := by
        intro x hx a b
        have h := hW.2.2 p hp x hx a b
        rw [uapp_affine F0 F1 p.1 x, uapp_affine F0 F1 p.2 x] at h
        rw [Matrix.sub_mul]
        simp only [Matrix.add_apply, Matrix.sub_apply] at h ⊢
        linarith
      have := coeff_nonneg_of_pointwise (S := MI I) (x0 := 1)
        (fun a b t ht => add_unitE_mem_MI (one_mem_MI I) a b ht) key i j
      simp only [Matrix.sub_apply] at this
      linarith
    · simp only [Matrix.fromBlocks_apply₁₂]
      obtain ⟨j', hj', hne⟩ := htwo j
      have h := hW.2.2 p hp _ (colI_mem_MI hj') i j
      rw [uapp_affine F0 F1 p.2 (colI I j'), uapp_affine F0 F1 p.1 (colI I j')] at h
      simp only [Matrix.add_apply, mul_colI_apply_ne _ _ (Ne.symm hne), add_zero] at h
      exact h
    · simp
    · simp

/-- helper: if every entry weakly drops and two entries of one row drop by `δ` together, the
all-ones `Φ` drops by `δ` -/
theorem phi_drop_of_pair {N' : Type} [Fintype N'] [DecidableEq N'] {M : Letter → Matrix N' N' ℝ}
    {x y : Word} {δ : ℝ} (hle : ∀ i j, eval M y i j ≤ eval M x i j)
    (hent : ∃ a b b', b ≠ b' ∧
      δ ≤ (eval M x a b - eval M y a b) + (eval M x a b' - eval M y a b')) :
    Phi M (fun _ _ => 1) y + δ ≤ Phi M (fun _ _ => 1) x := by
  obtain ⟨a, b, b', hne, hab⟩ := hent
  unfold Phi
  simp only [one_mul]
  have h1 : ∀ i, 0 ≤ ∑ j, (eval M x i j - eval M y i j) := fun i =>
    Finset.sum_nonneg fun j _ => sub_nonneg.2 (hle i j)
  have hpair : (eval M x a b - eval M y a b) + (eval M x a b' - eval M y a b')
      ≤ ∑ j, (eval M x a j - eval M y a j) := by
    have e : ∑ j ∈ ({b, b'} : Finset N'), (eval M x a j - eval M y a j) =
        (eval M x a b - eval M y a b) + (eval M x a b' - eval M y a b') := Finset.sum_pair hne
    rw [← e]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun j _ _ => sub_nonneg.2 (hle a j)
  have hrow : ∑ j, (eval M x a j - eval M y a j) ≤ ∑ i, ∑ j, (eval M x i j - eval M y i j) :=
    Finset.single_le_sum (f := fun i => ∑ j, (eval M x i j - eval M y i j))
      (fun i _ => h1 i) (Finset.mem_univ a)
  have hsplit : ∑ i, ∑ j, (eval M x i j - eval M y i j)
      = ∑ i, ∑ j, eval M x i j - ∑ i, ∑ j, eval M y i j := by
    simp [Finset.sum_sub_distrib]
  linarith

/-- the strict difference, in any context: one row of the lift drops by `δ` across its two blocks -/
theorem liftM_strict_pair {I : Finset N} {F0 F1 : Letter → Matrix N N ℝ} {rs}
    (hW : UnaryWeakM I F0 F1 rs) (hI : I.Nonempty) {ρ : Word × Word} {δ : ℝ}
    (hstrict : ∀ x ∈ MI I, uapp F0 F1 ρ.1 x - uapp F0 F1 ρ.2 x ∈ LI I δ) (u v : Word) :
    ∃ a b b', b ≠ b' ∧
      δ ≤ (eval (liftM F0 F1) (u ++ ρ.1 ++ v) a b - eval (liftM F0 F1) (u ++ ρ.2 ++ v) a b) +
        (eval (liftM F0 F1) (u ++ ρ.1 ++ v) a b' - eval (liftM F0 F1) (u ++ ρ.2 ++ v) a b') := by
  have hx' := uapp_mem_MI hW v (one_mem_MI I)
  obtain ⟨hA0, hArow⟩ := hstrict _ hx'
  obtain ⟨i0, hi0⟩ := hI
  have hu : eval F1 u ∈ MI I := eval_mem (isDomain_MI I) hW.1 u
  obtain ⟨k, hk, hk1⟩ := hu.2 i0 hi0
  obtain ⟨l, hl, hAkl⟩ := hArow k hk
  refine ⟨Sum.inl i0, Sum.inl l, Sum.inr l, by simp, ?_⟩
  rw [eval_liftM, eval_liftM]
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
  have e1 : ∀ q : Word, uapp F0 F1 (u ++ q ++ v) 1 =
      uapp F0 F1 (u ++ q ++ v) 0 + eval F1 (u ++ q ++ v) := fun q => by
    rw [uapp_affine F0 F1 (u ++ q ++ v) 1, Matrix.mul_one]
  have e2 : ∀ q : Word, uapp F0 F1 (u ++ q ++ v) 1 =
      uapp F0 F1 u (uapp F0 F1 q (uapp F0 F1 v 1)) := fun q => by
    rw [uapp_append, uapp_append]
  have hs := uapp_sub F0 F1 u (uapp F0 F1 ρ.1 (uapp F0 F1 v 1))
    (uapp F0 F1 ρ.2 (uapp F0 F1 v 1))
  have key : (uapp F0 F1 (u ++ ρ.1 ++ v) 1 - uapp F0 F1 (u ++ ρ.2 ++ v) 1) i0 l =
      (eval F1 u * (uapp F0 F1 ρ.1 (uapp F0 F1 v 1) - uapp F0 F1 ρ.2 (uapp F0 F1 v 1))) i0 l := by
    rw [e2, e2, hs]
  have h1 := le_mul_apply hu.1 hA0 i0 k l
  have h2 := le_mul_of_one_le_left (hA0 k l) hk1
  rw [e1, e1] at key
  simp only [Matrix.sub_apply, Matrix.add_apply] at key h1 h2 hAkl
  linarith

/-- **Corollary 1(2), `D = M_I` (no diagonal condition), the system.** -/
theorem cor1_2_M {rs : List (Word × Word)} (hB : Barrier rs) (I : Finset N) (hI : I.Nonempty)
    (F0 F1 : Letter → Matrix N N ℝ) (hW : UnaryWeakM I F0 F1 rs)
    (ρ : Word × Word) (hρ : ρ ∈ rs) (δ : ℝ) (hδ : 0 < δ)
    (hstrict : ∀ x ∈ MI I, uapp F0 F1 ρ.1 x - uapp F0 F1 ρ.2 x ∈ LI I δ) : False := by
  rcases Finset.Nonempty.exists_eq_singleton_or_nontrivial hI with ⟨a, rfl⟩ | hnt
  · have hW' : UnaryWeakE {a} F0 F1 rs := by
      unfold UnaryWeakM at hW
      unfold UnaryWeakE
      rw [MI_singleton] at hW
      exact hW
    rw [MI_singleton, LI_singleton] at hstrict
    exact cor1_2_E hB {a} F0 F1 hW' ρ hρ δ hδ hstrict
  · obtain ⟨a, ha, b, hb, hab⟩ := hnt
    have htwo : ∀ j, ∃ j' ∈ I, j' ≠ j := exists_ne_mem ha hb hab
    exact no_strict_rule_all hB (liftM F0 F1) (fun _ _ => 1) ρ δ (liftM_weak hW htwo)
      (fun _ _ => zero_le_one) hρ hδ fun u v =>
        phi_drop_of_pair (eval_context_le (liftM_weak hW htwo) hρ u v)
          (liftM_strict_pair hW ⟨a, ha⟩ hstrict u v)

/-- **Corollary 1(2), `D = M_I` (no diagonal condition), the reversed system.** -/
theorem cor1_2_M_rev {rs : List (Word × Word)} (hB : Barrier rs) (I : Finset N) (hI : I.Nonempty)
    (F0 F1 : Letter → Matrix N N ℝ) (hW : UnaryWeakM I F0 F1 (rev rs))
    (ρ : Word × Word) (hρ : ρ ∈ (rev rs)) (δ : ℝ) (hδ : 0 < δ)
    (hstrict : ∀ x ∈ MI I, uapp F0 F1 ρ.1 x - uapp F0 F1 ρ.2 x ∈ LI I δ) : False := by
  rcases Finset.Nonempty.exists_eq_singleton_or_nontrivial hI with ⟨a, rfl⟩ | hnt
  · have hW' : UnaryWeakE {a} F0 F1 (rev rs) := by
      unfold UnaryWeakM at hW
      unfold UnaryWeakE
      rw [MI_singleton] at hW
      exact hW
    rw [MI_singleton, LI_singleton] at hstrict
    exact cor1_2_E_rev hB {a} F0 F1 hW' ρ hρ δ hδ hstrict
  · obtain ⟨a, ha, b, hb, hab⟩ := hnt
    have htwo : ∀ j, ∃ j' ∈ I, j' ≠ j := exists_ne_mem ha hb hab
    exact no_strict_rule_rev_all hB (liftM F0 F1) (fun _ _ => 1) ρ δ (liftM_weak hW htwo)
      (fun _ _ => zero_le_one) hρ hδ fun u v =>
        phi_drop_of_pair (eval_context_le (liftM_weak hW htwo) hρ u v)
          (liftM_strict_pair hW ⟨a, ha⟩ hstrict u v)

end

#print axioms CollatzH.cor1_2_E
#print axioms CollatzH.cor1_2_E_rev
#print axioms CollatzH.cor1_2_M
#print axioms CollatzH.cor1_2_M_rev

end CollatzH
