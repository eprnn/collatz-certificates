import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose
import HBase

/-!
# Corollary 1(3): the WST 2007 corner form, the Endrullis–Waldmann–Zantema linear and affine
forms in both composition orders, and the vector form

Every theorem takes the framed-word barrier of the rule list as hypotheses and ends in `False`: "no
interpretation of this class weakly orients all rules of the system and strictly orients one of them".

Paper text, Corollary 1(3): among interpretations weakly orienting all rules of the system of the
respective system, no rule of the system or the reversed system is strictly oriented by
(i)   any nonnegative real matrix interpretation with (M_s)_ii, (M_s)_jj ≥ 1 for all s and
      (M_ℓ₀ − M_r₀)_ij ≥ δ;
(ii)  any nonnegative real affine matrix interpretation (M_s, b_s) with (M_s)_11 ≥ 1 under either
      left-to-right or right-to-left composition, strict in either (M_ℓ₀ − M_r₀)_11 ≥ δ or
      (b_ℓ₀ − b_r₀)_1 ≥ δ;
(iii) any nonnegative real matrix interpretation admitting nonnegative vectors λ₀, ρ₀ with
      λ₀ M_s ≥ λ₀, M_s ρ₀ ≥ ρ₀ for all s, and λ₀ (M_ℓ₀ − M_r₀) ρ₀ ≥ δ.
The distinguished index "1" of (ii) is an arbitrary index `i` here.
-/

namespace CollatzH

open Matrix BigOperators Letter

variable {N : Type} [Fintype N] [DecidableEq N]

/-! ## helper lemmas -/

/-- a matrix with nonnegative entries and one entry `≥ 1` on the diagonal at `i`, in every letter,
has `≥ 1` there in every word -/
theorem eval_diag_one {M : Letter → Matrix N N ℝ} (hnn : ∀ s i j, 0 ≤ M s i j) {i : N}
    (hi : ∀ s, 1 ≤ M s i i) (w : Word) : 1 ≤ eval M w i i := by
  induction w with
  | nil => simp [eval]
  | cons s w ih =>
    simp only [eval, Matrix.mul_apply]
    have h1 : M s i i * eval M w i i ≤ ∑ k, M s i k * eval M w k i :=
      Finset.single_le_sum (f := fun k => M s i k * eval M w k i)
        (fun k _ => mul_nonneg (hnn s i k) (eval_nonneg hnn w k i)) (Finset.mem_univ i)
    have h2 : 1 * 1 ≤ M s i i * eval M w i i :=
      mul_le_mul (hi s) ih zero_le_one (le_trans zero_le_one (hi s))
    linarith

omit [DecidableEq N] in
/-- one term of a sum of nonnegative terms -/
theorem entry_mul_ge {U D V : Matrix N N ℝ} (hU : ∀ i j, 0 ≤ U i j) (hD : ∀ i j, 0 ≤ D i j)
    (hV : ∀ i j, 0 ≤ V i j) (i j : N) : U i i * D i j * V j j ≤ (U * D * V) i j := by
  have h1 : U i i * D i j ≤ (U * D) i j := by
    simp only [Matrix.mul_apply]
    exact Finset.single_le_sum (f := fun k => U i k * D k j)
      (fun k _ => mul_nonneg (hU i k) (hD k j)) (Finset.mem_univ i)
  have h0 : ∀ a b, 0 ≤ (U * D) a b := fun a b => by
    simp only [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hU a k) (hD k b)
  have h2 : (U * D) i j * V j j ≤ (U * D * V) i j := by
    simp only [Matrix.mul_apply (M := U * D)]
    exact Finset.single_le_sum (f := fun k => (U * D) i k * V k j)
      (fun k _ => mul_nonneg (h0 i k) (hV k j)) (Finset.mem_univ j)
  calc U i i * D i j * V j j ≤ (U * D) i j * V j j :=
        mul_le_mul_of_nonneg_right h1 (hV j j)
    _ ≤ _ := h2

/-! ## (i) corner form -/

theorem cor1_3_i {rs : List (Word × Word)} (hB : Barrier rs)
    (M : Letter → Matrix N N ℝ) (i j : N) (ρ : Word × Word) (δ : ℝ)
    (hM : WeakModel M rs) (hi : ∀ s, 1 ≤ M s i i) (hj : ∀ s, 1 ≤ M s j j)
    (hρ : ρ ∈ rs) (hδ : 0 < δ)
    (hstrict : δ ≤ eval M ρ.1 i j - eval M ρ.2 i j) : False := by
  let c : N → N → ℝ := fun a b => if a = i then (if b = j then 1 else 0) else 0
  have hc : ∀ a b, 0 ≤ c a b := fun a b => by
    simp only [c]
    split_ifs <;> norm_num
  have hphi : ∀ w, Phi M c w = eval M w i j := fun w => by
    simp [Phi, c]
  refine no_strict_rule hB M c ρ δ hM hc hρ hδ ?_
  intro u v _
  rw [hphi, hphi]
  have hnn := hM.1
  have e1 : ∀ q : Word, eval M (u ++ q ++ v) = eval M u * eval M q * eval M v := by
    intro q
    rw [eval_append, eval_append]
  rw [e1, e1]
  have hD : ∀ a b, 0 ≤ (eval M ρ.1 - eval M ρ.2) a b := fun a b => by
    have := hM.2 ρ hρ a b
    simp only [Matrix.sub_apply]
    linarith
  have key := entry_mul_ge (eval_nonneg hnn u) hD (eval_nonneg hnn v) i j
  have hu : 1 ≤ eval M u i i := eval_diag_one hnn hi u
  have hv : 1 ≤ eval M v j j := eval_diag_one hnn hj v
  have hDij : δ ≤ (eval M ρ.1 - eval M ρ.2) i j := by
    simpa only [Matrix.sub_apply] using hstrict
  have hsplit : eval M u * eval M ρ.1 * eval M v - eval M u * eval M ρ.2 * eval M v
      = eval M u * (eval M ρ.1 - eval M ρ.2) * eval M v := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have hsplit_ij := congrFun (congrFun hsplit i) j
  simp only [Matrix.sub_apply] at hsplit_ij
  have hpos : 0 ≤ (eval M ρ.1 - eval M ρ.2) i j := hD i j
  have h3 : 1 * δ * 1 ≤ eval M u i i * (eval M ρ.1 - eval M ρ.2) i j * eval M v j j := by
    have : 1 * δ ≤ eval M u i i * (eval M ρ.1 - eval M ρ.2) i j :=
      mul_le_mul hu hDij hδ.le (le_trans zero_le_one hu)
    exact mul_le_mul this hv zero_le_one (by nlinarith)
  linarith

theorem cor1_3_i_rev {rs : List (Word × Word)} (hB : Barrier rs)
    (M : Letter → Matrix N N ℝ) (i j : N) (ρ : Word × Word) (δ : ℝ)
    (hM : WeakModel M (rev rs)) (hi : ∀ s, 1 ≤ M s i i) (hj : ∀ s, 1 ≤ M s j j)
    (hρ : ρ ∈ (rev rs)) (hδ : 0 < δ)
    (hstrict : δ ≤ eval M ρ.1 i j - eval M ρ.2 i j) : False := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hρ
  refine cor1_3_i hB (fun s => (M s)ᵀ) j i q δ ?_ (fun s => by simpa using hj s)
    (fun s => by simpa using hi s) hq hδ ?_
  · -- the transposed model weakly orients `rules`
    exact weakModel_transpose hM
  · simp only [eval_transpose, Matrix.transpose_apply]
    simpa using hstrict

/-! ## (ii) affine form

`affb` of `Base` is written (left-to-right) composition `I_{s w} = I_s ∘ I_w`.
Right-to-left composition `I_{w s} = I_s ∘ I_w` evaluates a word by evaluating its reversal in
written order, so "right-to-left on a system" is "left-to-right on the reversed system". -/

/-- STATEMENT. A nonnegative affine interpretation weakly orienting `rs`, left-to-right. -/
def AffWeak (A : Letter → Matrix N N ℝ) (b : Letter → N → ℝ) (rs : List (Word × Word)) : Prop :=
  (∀ s i j, 0 ≤ A s i j) ∧ (∀ s i, 0 ≤ b s i) ∧
  ∀ p ∈ rs, (∀ i j, eval A p.2 i j ≤ eval A p.1 i j) ∧ ∀ i, affb A b p.2 i ≤ affb A b p.1 i

/-- STATEMENT. The same, right-to-left: every word is read reversed. -/
def AffWeakRL (A : Letter → Matrix N N ℝ) (b : Letter → N → ℝ) (rs : List (Word × Word)) : Prop :=
  (∀ s i j, 0 ≤ A s i j) ∧ (∀ s i, 0 ≤ b s i) ∧
  ∀ p ∈ rs, (∀ i j, eval A p.2.reverse i j ≤ eval A p.1.reverse i j) ∧
    ∀ i, affb A b p.2.reverse i ≤ affb A b p.1.reverse i

-- entries of the lift
omit [Fintype N] [DecidableEq N] in
theorem lift_inl_inl (A : Letter → Matrix N N ℝ) (b : Letter → N → ℝ) (s : Letter) (i j : N) :
    lift A b s (Sum.inl i) (Sum.inl j) = A s i j := by
  simp [lift, Matrix.fromBlocks]

omit [Fintype N] [DecidableEq N] in
theorem lift_inl_inr (A : Letter → Matrix N N ℝ) (b : Letter → N → ℝ) (s : Letter) (i : N) :
    lift A b s (Sum.inl i) (Sum.inr ()) = b s i := by
  simp [lift, Matrix.fromBlocks]

omit [Fintype N] [DecidableEq N] in
theorem lift_inr_inr (A : Letter → Matrix N N ℝ) (b : Letter → N → ℝ) (s : Letter) :
    lift A b s (Sum.inr ()) (Sum.inr ()) = 1 := by
  simp [lift, Matrix.fromBlocks]

theorem eval_lift_inl_inl (A : Letter → Matrix N N ℝ) (b : Letter → N → ℝ) (w : Word) (i j : N) :
    eval (lift A b) w (Sum.inl i) (Sum.inl j) = eval A w i j := by
  simp [eval_lift, Matrix.fromBlocks]

theorem eval_lift_inl_inr (A : Letter → Matrix N N ℝ) (b : Letter → N → ℝ) (w : Word) (i : N) :
    eval (lift A b) w (Sum.inl i) (Sum.inr ()) = affb A b w i := by
  simp [eval_lift, Matrix.fromBlocks]

theorem eval_lift_inr_inl (A : Letter → Matrix N N ℝ) (b : Letter → N → ℝ) (w : Word) (j : N) :
    eval (lift A b) w (Sum.inr ()) (Sum.inl j) = 0 := by
  simp [eval_lift, Matrix.fromBlocks]

theorem eval_lift_inr_inr (A : Letter → Matrix N N ℝ) (b : Letter → N → ℝ) (w : Word) :
    eval (lift A b) w (Sum.inr ()) (Sum.inr ()) = 1 := by
  simp [eval_lift, Matrix.fromBlocks]

/-- the lift of a weakly oriented affine interpretation is a weakly oriented matrix model -/
theorem weakModel_lift {A : Letter → Matrix N N ℝ} {b : Letter → N → ℝ}
    {rs : List (Word × Word)} (h : AffWeak A b rs) : WeakModel (lift A b) rs := by
  obtain ⟨hA, hb, hr⟩ := h
  refine ⟨fun s a c => ?_, fun p hp a c => ?_⟩
  · rcases a with a | a <;> rcases c with c | c
    · rw [lift_inl_inl]; exact hA s a c
    · rw [lift_inl_inr]; exact hb s a
    · simp [lift, Matrix.fromBlocks]
    · simp [lift, Matrix.fromBlocks]
  · obtain ⟨h1, h2⟩ := hr p hp
    rcases a with a | a <;> rcases c with c | c
    · rw [eval_lift_inl_inl, eval_lift_inl_inl]; exact h1 a c
    · rw [eval_lift_inl_inr, eval_lift_inl_inr]; exact h2 a
    · rw [eval_lift_inr_inl, eval_lift_inr_inl]
    · rw [eval_lift_inr_inr, eval_lift_inr_inr]

/-- the shared proof of the four affine statements, parametrised by the corner form -/
theorem aff_core {rs : List (Word × Word)}
    (hcorner : ∀ (M : Letter → Matrix (N ⊕ Unit) (N ⊕ Unit) ℝ) (a c : N ⊕ Unit) (ρ : Word × Word)
        (δ : ℝ), WeakModel M rs → (∀ s, 1 ≤ M s a a) →
        (∀ s, 1 ≤ M s c c) → ρ ∈ rs → 0 < δ → δ ≤ eval M ρ.1 a c - eval M ρ.2 a c → False)
    (A : Letter → Matrix N N ℝ) (b : Letter → N → ℝ) (i : N) (ρ : Word × Word) (δ : ℝ)
    (hw : AffWeak A b rs) (hi : ∀ s, 1 ≤ A s i i) (hρ : ρ ∈ rs) (hδ : 0 < δ)
    (hstrict : δ ≤ eval A ρ.1 i i - eval A ρ.2 i i ∨ δ ≤ affb A b ρ.1 i - affb A b ρ.2 i) :
    False := by
  have hH := weakModel_lift hw
  have hd1 : ∀ s, 1 ≤ lift A b s (Sum.inl i) (Sum.inl i) := fun s => by
    rw [lift_inl_inl]; exact hi s
  have hd2 : ∀ s, 1 ≤ lift A b s (Sum.inr ()) (Sum.inr ()) := fun s => by
    rw [lift_inr_inr]
  rcases hstrict with h | h
  · refine hcorner (lift A b) (Sum.inl i) (Sum.inl i) ρ δ hH hd1 hd1 hρ hδ ?_
    rw [eval_lift_inl_inl, eval_lift_inl_inl]; exact h
  · refine hcorner (lift A b) (Sum.inl i) (Sum.inr ()) ρ δ hH hd1 hd2 hρ hδ ?_
    rw [eval_lift_inl_inr, eval_lift_inl_inr]; exact h

theorem cor1_3_ii {rs : List (Word × Word)} (hB : Barrier rs)
    (A : Letter → Matrix N N ℝ) (b : Letter → N → ℝ) (i : N) (ρ : Word × Word) (δ : ℝ)
    (hw : AffWeak A b rs) (hi : ∀ s, 1 ≤ A s i i) (hρ : ρ ∈ rs) (hδ : 0 < δ)
    (hstrict : δ ≤ eval A ρ.1 i i - eval A ρ.2 i i ∨ δ ≤ affb A b ρ.1 i - affb A b ρ.2 i) :
    False :=
  aff_core (fun M a c ρ δ hM h1 h2 hρ hδ hs => cor1_3_i hB M a c ρ δ hM h1 h2 hρ hδ hs)
    A b i ρ δ hw hi hρ hδ hstrict

theorem cor1_3_ii_rev {rs : List (Word × Word)} (hB : Barrier rs)
    (A : Letter → Matrix N N ℝ) (b : Letter → N → ℝ) (i : N) (ρ : Word × Word) (δ : ℝ)
    (hw : AffWeak A b (rev rs)) (hi : ∀ s, 1 ≤ A s i i) (hρ : ρ ∈ (rev rs)) (hδ : 0 < δ)
    (hstrict : δ ≤ eval A ρ.1 i i - eval A ρ.2 i i ∨ δ ≤ affb A b ρ.1 i - affb A b ρ.2 i) :
    False :=
  aff_core (fun M a c ρ δ hM h1 h2 hρ hδ hs => cor1_3_i_rev hB M a c ρ δ hM h1 h2 hρ hδ hs)
    A b i ρ δ hw hi hρ hδ hstrict

/-- right-to-left on `rules` is left-to-right on `(rev rs)` -/
theorem affWeak_of_RL {A : Letter → Matrix N N ℝ} {b : Letter → N → ℝ}
    (h : AffWeakRL A b rs) : AffWeak A b (rev rs) := by
  refine ⟨h.1, h.2.1, fun p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact h.2.2 q hq

theorem affWeak_of_RL_rev {A : Letter → Matrix N N ℝ} {b : Letter → N → ℝ}
    (h : AffWeakRL A b (rev rs)) : AffWeak A b rs := by
  refine ⟨h.1, h.2.1, fun p hp => ?_⟩
  have hq : (p.1.reverse, p.2.reverse) ∈ (rev rs) := List.mem_map.2 ⟨p, hp, rfl⟩
  simpa using h.2.2 _ hq

theorem cor1_3_ii_RL {rs : List (Word × Word)} (hB : Barrier rs)
    (A : Letter → Matrix N N ℝ) (b : Letter → N → ℝ) (i : N) (ρ : Word × Word) (δ : ℝ)
    (hw : AffWeakRL A b rs) (hi : ∀ s, 1 ≤ A s i i) (hρ : ρ ∈ rs) (hδ : 0 < δ)
    (hstrict : δ ≤ eval A ρ.1.reverse i i - eval A ρ.2.reverse i i ∨
        δ ≤ affb A b ρ.1.reverse i - affb A b ρ.2.reverse i) : False :=
  cor1_3_ii_rev hB A b i (ρ.1.reverse, ρ.2.reverse) δ (affWeak_of_RL hw) hi
    (List.mem_map.2 ⟨ρ, hρ, rfl⟩) hδ hstrict

theorem cor1_3_ii_RL_rev {rs : List (Word × Word)} (hB : Barrier rs)
    (A : Letter → Matrix N N ℝ) (b : Letter → N → ℝ) (i : N) (ρ : Word × Word) (δ : ℝ)
    (hw : AffWeakRL A b (rev rs)) (hi : ∀ s, 1 ≤ A s i i) (hρ : ρ ∈ (rev rs)) (hδ : 0 < δ)
    (hstrict : δ ≤ eval A ρ.1.reverse i i - eval A ρ.2.reverse i i ∨
        δ ≤ affb A b ρ.1.reverse i - affb A b ρ.2.reverse i) : False := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hρ
  exact cor1_3_ii hB A b i q δ (affWeak_of_RL_rev hw) hi hq hδ
    (by simpa using hstrict)

/-! ## (iii) vector form -/

omit [DecidableEq N] in
theorem mulVec_mono {D : Matrix N N ℝ} (hD : ∀ i j, 0 ≤ D i j) {y z : N → ℝ}
    (h : ∀ k, y k ≤ z k) (i : N) : (D *ᵥ y) i ≤ (D *ᵥ z) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (hD i k)

omit [DecidableEq N] in
theorem vecMul_mono {D : Matrix N N ℝ} (hD : ∀ i j, 0 ≤ D i j) {y z : N → ℝ}
    (h : ∀ k, y k ≤ z k) (j : N) : (y ᵥ* D) j ≤ (z ᵥ* D) j := by
  simp only [Matrix.vecMul, dotProduct]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (h k) (hD k j)

omit [DecidableEq N] in
theorem dot_mono {x y z : N → ℝ} (hx : ∀ k, 0 ≤ x k) (h : ∀ k, y k ≤ z k) :
    x ⬝ᵥ y ≤ x ⬝ᵥ z := by
  simp only [dotProduct]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (hx k)

omit [DecidableEq N] in
theorem dot_mono_left {x y z : N → ℝ} (hz : ∀ k, 0 ≤ z k) (h : ∀ k, x k ≤ y k) :
    x ⬝ᵥ z ≤ y ⬝ᵥ z := by
  simp only [dotProduct]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (h k) (hz k)

omit [DecidableEq N] in
theorem mulVec_nonneg' {D : Matrix N N ℝ} (hD : ∀ i j, 0 ≤ D i j) {y : N → ℝ}
    (hy : ∀ k, 0 ≤ y k) (i : N) : 0 ≤ (D *ᵥ y) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hD i k) (hy k)

/-- `λ₀ M_s ≥ λ₀` for all letters gives `λ₀ M_w ≥ λ₀` for all words -/
theorem vec_left {M : Letter → Matrix N N ℝ} {lam : N → ℝ} (hnn : ∀ s i j, 0 ≤ M s i j)
    (hl : ∀ s j, lam j ≤ (lam ᵥ* M s) j) (w : Word) : ∀ j, lam j ≤ (lam ᵥ* eval M w) j := by
  induction w with
  | nil => intro j; simp [eval]
  | cons s w ih =>
    intro j
    have e : lam ᵥ* eval M (s :: w) = (lam ᵥ* M s) ᵥ* eval M w := by
      simp [eval, Matrix.vecMul_vecMul]
    rw [e]
    exact le_trans (ih j) (vecMul_mono (eval_nonneg hnn w) (fun k => hl s k) j)

/-- `M_s ρ₀ ≥ ρ₀` for all letters gives `M_w ρ₀ ≥ ρ₀` for all words -/
theorem vec_right {M : Letter → Matrix N N ℝ} {rho : N → ℝ} (hnn : ∀ s i j, 0 ≤ M s i j)
    (hr : ∀ s i, rho i ≤ (M s *ᵥ rho) i) (w : Word) : ∀ i, rho i ≤ (eval M w *ᵥ rho) i := by
  induction w with
  | nil => intro i; simp [eval]
  | cons s w ih =>
    intro i
    have e : eval M (s :: w) *ᵥ rho = M s *ᵥ (eval M w *ᵥ rho) := by
      simp [eval, Matrix.mulVec_mulVec]
    rw [e]
    exact le_trans (hr s i) (mulVec_mono (hnn s) ih i)

omit [DecidableEq N] in
theorem vec_ineq {U D V : Matrix N N ℝ} {lam rho : N → ℝ} (hD : ∀ i j, 0 ≤ D i j)
    (hlam : ∀ i, 0 ≤ lam i) (hl' : ∀ j, lam j ≤ (lam ᵥ* U) j)
    (hr' : ∀ i, rho i ≤ (V *ᵥ rho) i) (hrho : ∀ i, 0 ≤ rho i) :
    lam ⬝ᵥ (D *ᵥ rho) ≤ lam ⬝ᵥ ((U * D * V) *ᵥ rho) := by
  have e : (U * D * V) *ᵥ rho = U *ᵥ (D *ᵥ (V *ᵥ rho)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [e, Matrix.dotProduct_mulVec lam U]
  have h1 : lam ⬝ᵥ (D *ᵥ rho) ≤ lam ⬝ᵥ (D *ᵥ (V *ᵥ rho)) :=
    dot_mono hlam (mulVec_mono hD hr')
  have h2 : lam ⬝ᵥ (D *ᵥ (V *ᵥ rho)) ≤ (lam ᵥ* U) ⬝ᵥ (D *ᵥ (V *ᵥ rho)) :=
    dot_mono_left (mulVec_nonneg' hD fun k => le_trans (hrho k) (hr' k)) hl'
  linarith

theorem cor1_3_iii {rs : List (Word × Word)} (hB : Barrier rs)
    (M : Letter → Matrix N N ℝ) (lam rho : N → ℝ) (ρ : Word × Word) (δ : ℝ)
    (hM : WeakModel M rs) (hlam : ∀ i, 0 ≤ lam i) (hrho : ∀ i, 0 ≤ rho i)
    (hl : ∀ s j, lam j ≤ (lam ᵥ* M s) j) (hr : ∀ s i, rho i ≤ (M s *ᵥ rho) i)
    (hρ : ρ ∈ rs) (hδ : 0 < δ)
    (hstrict : δ ≤ lam ⬝ᵥ ((eval M ρ.1 - eval M ρ.2) *ᵥ rho)) : False := by
  let c : N → N → ℝ := fun a b => lam a * rho b
  have hc : ∀ a b, 0 ≤ c a b := fun a b => mul_nonneg (hlam a) (hrho b)
  have hphi : ∀ w, Phi M c w = lam ⬝ᵥ (eval M w *ᵥ rho) := fun w => by
    simp only [Phi, c, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  refine no_strict_rule hB M c ρ δ hM hc hρ hδ ?_
  intro u v _
  rw [hphi, hphi]
  have hnn := hM.1
  have e1 : ∀ q : Word, eval M (u ++ q ++ v) = eval M u * eval M q * eval M v := by
    intro q
    rw [eval_append, eval_append]
  rw [e1, e1]
  have hD : ∀ a b, 0 ≤ (eval M ρ.1 - eval M ρ.2) a b := fun a b => by
    have := hM.2 ρ hρ a b
    simp only [Matrix.sub_apply]
    linarith
  have key := vec_ineq (U := eval M u) (V := eval M v) (lam := lam) (rho := rho) hD hlam
    (vec_left hnn hl u) (vec_right hnn hr v) hrho
  have hsplit : lam ⬝ᵥ ((eval M u * eval M ρ.1 * eval M v) *ᵥ rho) -
      lam ⬝ᵥ ((eval M u * eval M ρ.2 * eval M v) *ᵥ rho) =
      lam ⬝ᵥ ((eval M u * (eval M ρ.1 - eval M ρ.2) * eval M v) *ᵥ rho) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mulVec, dotProduct_sub]
  linarith

theorem cor1_3_iii_rev {rs : List (Word × Word)} (hB : Barrier rs)
    (M : Letter → Matrix N N ℝ) (lam rho : N → ℝ) (ρ : Word × Word) (δ : ℝ)
    (hM : WeakModel M (rev rs)) (hlam : ∀ i, 0 ≤ lam i) (hrho : ∀ i, 0 ≤ rho i)
    (hl : ∀ s j, lam j ≤ (lam ᵥ* M s) j) (hr : ∀ s i, rho i ≤ (M s *ᵥ rho) i)
    (hρ : ρ ∈ (rev rs)) (hδ : 0 < δ)
    (hstrict : δ ≤ lam ⬝ᵥ ((eval M ρ.1 - eval M ρ.2) *ᵥ rho)) : False := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hρ
  refine cor1_3_iii hB (fun s => (M s)ᵀ) rho lam q δ (weakModel_transpose hM) hrho hlam
    ?_ ?_ hq hδ ?_
  · intro s j
    simpa [Matrix.vecMul_transpose] using hr s j
  · intro s i
    simpa [Matrix.mulVec_transpose] using hl s i
  · simp only [eval_transpose, ← Matrix.transpose_sub, Matrix.mulVec_transpose]
    rw [dotProduct_comm, ← Matrix.dotProduct_mulVec]
    exact hstrict

#print axioms cor1_3_i
#print axioms cor1_3_i_rev
#print axioms cor1_3_ii
#print axioms cor1_3_ii_rev
#print axioms cor1_3_ii_RL
#print axioms cor1_3_ii_RL_rev
#print axioms cor1_3_iii
#print axioms cor1_3_iii_rev

end CollatzH
