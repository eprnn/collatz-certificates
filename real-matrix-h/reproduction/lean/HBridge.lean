import HPart3

/-!
# Lemma 1.1 (monotone homogenized bridge), from its stated model hypotheses only (no `HMainBarrier`)

If every letter's matrix has diagonal entries `≥ 1` at the corner indices `a` and `c`, all rules are weakly
oriented, and one rule drops entry `(a, c)` by `δ`, then that entry drops by at least `δ` at every firing in EVERY
context `u, v` (`corner_drop`). For an affine interpretation `(A_s, b_s)` with `(A_s)_{ii} ≥ 1` and a strict rule in
`(A_ℓ - A_r)_{ii} ≥ δ` or `(b_ℓ - b_r)_i ≥ δ`, the designated entry of the homogenized product
`H_s = [[A_s, b_s], [0, 1]]` (entry `(i, i)`, resp. `(i, N+1)`) drops by at least `δ` in every context (`bridge`).
-/

namespace CollatzH

section
variable {N : Type} [Fintype N] [DecidableEq N]

theorem corner_drop {rs : List (Word × Word)} {M : Letter → Matrix N N ℝ} {a c : N} {ρ : Word × Word}
    {δ : ℝ} (hM : WeakModel M rs) (ha : ∀ s, 1 ≤ M s a a) (hc : ∀ s, 1 ≤ M s c c) (hρ : ρ ∈ rs)
    (hδ : 0 ≤ δ) (hstrict : δ ≤ eval M ρ.1 a c - eval M ρ.2 a c) (u v : Word) :
    eval M (u ++ ρ.2 ++ v) a c + δ ≤ eval M (u ++ ρ.1 ++ v) a c := by
  have hnn := hM.1
  have e1 : ∀ q : Word, eval M (u ++ q ++ v) = eval M u * eval M q * eval M v := by
    intro q
    rw [eval_append, eval_append]
  rw [e1, e1]
  have hD : ∀ x y, 0 ≤ (eval M ρ.1 - eval M ρ.2) x y := fun x y => by
    have := hM.2 ρ hρ x y
    simp only [Matrix.sub_apply]
    linarith
  have key := entry_mul_ge (eval_nonneg hnn u) hD (eval_nonneg hnn v) a c
  have hu : 1 ≤ eval M u a a := eval_diag_one hnn ha u
  have hv : 1 ≤ eval M v c c := eval_diag_one hnn hc v
  have hDac : δ ≤ (eval M ρ.1 - eval M ρ.2) a c := by
    simpa only [Matrix.sub_apply] using hstrict
  have hsplit : eval M u * eval M ρ.1 * eval M v - eval M u * eval M ρ.2 * eval M v
      = eval M u * (eval M ρ.1 - eval M ρ.2) * eval M v := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have hsplit_ac := congrFun (congrFun hsplit a) c
  simp only [Matrix.sub_apply] at hsplit_ac
  have h3 : 1 * δ * 1 ≤ eval M u a a * (eval M ρ.1 - eval M ρ.2) a c * eval M v c c := by
    have : 1 * δ ≤ eval M u a a * (eval M ρ.1 - eval M ρ.2) a c :=
      mul_le_mul hu hDac hδ (le_trans zero_le_one hu)
    exact mul_le_mul this hv zero_le_one (by nlinarith [hD a c])
  linarith

/-- **Lemma 1.1.** -/
theorem bridge {rs : List (Word × Word)} {A : Letter → Matrix N N ℝ} {b : Letter → N → ℝ} {i : N}
    {ρ : Word × Word} {δ : ℝ} (hw : AffWeak A b rs) (hi : ∀ s, 1 ≤ A s i i) (hρ : ρ ∈ rs) (hδ : 0 ≤ δ)
    (hstrict : δ ≤ eval A ρ.1 i i - eval A ρ.2 i i ∨ δ ≤ affb A b ρ.1 i - affb A b ρ.2 i) :
    ∃ p q : N ⊕ Unit, ∀ u v : Word,
      eval (lift A b) (u ++ ρ.2 ++ v) p q + δ ≤ eval (lift A b) (u ++ ρ.1 ++ v) p q := by
  have hH := weakModel_lift hw
  have hd1 : ∀ s, 1 ≤ lift A b s (Sum.inl i) (Sum.inl i) := fun s => by
    rw [lift_inl_inl]; exact hi s
  have hd2 : ∀ s, 1 ≤ lift A b s (Sum.inr ()) (Sum.inr ()) := fun s => by
    rw [lift_inr_inr]
  rcases hstrict with h | h
  · refine ⟨Sum.inl i, Sum.inl i, fun u v => corner_drop hH hd1 hd1 hρ hδ ?_ u v⟩
    rw [eval_lift_inl_inl, eval_lift_inl_inl]; exact h
  · refine ⟨Sum.inl i, Sum.inr (), fun u v => corner_drop hH hd1 hd2 hρ hδ ?_ u v⟩
    rw [eval_lift_inl_inr, eval_lift_inl_inr]; exact h

/-- **Lemma 1.1, designated corner (matrix part strict):** entry `(i, i)` of the homogenized product drops by
at least `δ` at every firing in every context. -/
theorem bridge_matrix {rs : List (Word × Word)} {A : Letter → Matrix N N ℝ} {b : Letter → N → ℝ} {i : N}
    {ρ : Word × Word} {δ : ℝ} (hw : AffWeak A b rs) (hi : ∀ s, 1 ≤ A s i i) (hρ : ρ ∈ rs) (hδ : 0 ≤ δ)
    (hstrict : δ ≤ eval A ρ.1 i i - eval A ρ.2 i i) (u v : Word) :
    eval (lift A b) (u ++ ρ.2 ++ v) (Sum.inl i) (Sum.inl i) + δ ≤
      eval (lift A b) (u ++ ρ.1 ++ v) (Sum.inl i) (Sum.inl i) := by
  have hd1 : ∀ s, 1 ≤ lift A b s (Sum.inl i) (Sum.inl i) := fun s => by rw [lift_inl_inl]; exact hi s
  exact corner_drop (weakModel_lift hw) hd1 hd1 hρ hδ (by rw [eval_lift_inl_inl, eval_lift_inl_inl]; exact hstrict) u v

/-- **Lemma 1.1, designated corner (offset strict):** entry `(i, N+1)` of the homogenized product, i.e. the
`i`-th offset `(b_w)_i`, drops by at least `δ` at every firing in every context. -/
theorem bridge_offset {rs : List (Word × Word)} {A : Letter → Matrix N N ℝ} {b : Letter → N → ℝ} {i : N}
    {ρ : Word × Word} {δ : ℝ} (hw : AffWeak A b rs) (hi : ∀ s, 1 ≤ A s i i) (hρ : ρ ∈ rs) (hδ : 0 ≤ δ)
    (hstrict : δ ≤ affb A b ρ.1 i - affb A b ρ.2 i) (u v : Word) :
    eval (lift A b) (u ++ ρ.2 ++ v) (Sum.inl i) (Sum.inr ()) + δ ≤
      eval (lift A b) (u ++ ρ.1 ++ v) (Sum.inl i) (Sum.inr ()) := by
  have hd1 : ∀ s, 1 ≤ lift A b s (Sum.inl i) (Sum.inl i) := fun s => by rw [lift_inl_inl]; exact hi s
  have hd2 : ∀ s, 1 ≤ lift A b s (Sum.inr ()) (Sum.inr ()) := fun s => by rw [lift_inr_inr]
  exact corner_drop (weakModel_lift hw) hd1 hd2 hρ hδ (by rw [eval_lift_inl_inr, eval_lift_inl_inr]; exact hstrict) u v

end

#print axioms CollatzH.bridge
#print axioms CollatzH.bridge_matrix
#print axioms CollatzH.bridge_offset

end CollatzH
