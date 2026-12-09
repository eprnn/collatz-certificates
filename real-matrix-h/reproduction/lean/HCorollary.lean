import HBase
import HPart1
import HPart2
import HPart3
import HPart4
import HPart4R
import HBridge

/-!
# The corollary layer of the H paper, assembled

Each part of Corollaries 1 and 2 of the paper is one `def … : Prop` below, over the index type `Fin n`
(`n` is the paper's dimension `N`). The theorem `corollaryH` proves all of them from the single named hypothesis
`HMainBarrier` (Theorem A of the paper, first paragraph: the framed-word barrier for the eleven rules of H, stated in
`HBase.lean`). It is a hypothesis of the theorem, not an axiom: the proof of Theorem A is not formalized.

A *system* is one of `rulesH`, `rev rulesH`, `rulesRHu` (the ten used rules of R_H), `rev rulesRHu`.
Words compose in written order. Where the paper distinguishes the index `1`, an arbitrary index `i` is used here.
-/

namespace CollatzH

open Matrix BigOperators Letter

/-- The four systems: H, H^rev, R_H^u (ten used rules), R_H^u,rev. -/
def IsSystem (rs : List (Word × Word)) : Prop :=
  rs = rulesH ∨ rs = rev rulesH ∨ rs = rulesRHu ∨ rs = rev rulesRHu

/-! ## The statements -/

/-- **Corollary 1(1).** Over a domain `D` (nonnegative matrices, containing `1`, closed under
products), no interpretation that weakly orients all rules of the system has a rule whose difference
lies in `core_δ(D)`. -/
def Cor1_1 : Prop :=
  ∀ (n : ℕ) (rs : List (Word × Word)), IsSystem rs →
  ∀ (D : Set (Matrix (Fin n) (Fin n) ℝ)), IsDomain D →
  ∀ (M : Letter → Matrix (Fin n) (Fin n) ℝ), (∀ s, M s ∈ D) → WeakModel M rs →
  ∀ ρ ∈ rs, ∀ δ : ℝ, 0 < δ → eval M ρ.1 - eval M ρ.2 ∉ core D δ

/-- **Corollary 1(1), `E_I` with `P_{I,δ}`.** -/
def Cor1_1_EI : Prop :=
  ∀ (n : ℕ) (rs : List (Word × Word)), IsSystem rs →
  ∀ (I : Finset (Fin n)) (M : Letter → Matrix (Fin n) (Fin n) ℝ),
    (∀ s, M s ∈ EI I) → WeakModel M rs →
  ∀ ρ ∈ rs, ∀ δ : ℝ, 0 < δ → eval M ρ.1 - eval M ρ.2 ∉ PI I δ

/-- **Corollary 1(1), `M_I` with `L_{I,δ}`** (no diagonal condition), `I` nonempty. -/
def Cor1_1_MI : Prop :=
  ∀ (n : ℕ) (rs : List (Word × Word)), IsSystem rs →
  ∀ (I : Finset (Fin n)), I.Nonempty →
  ∀ (M : Letter → Matrix (Fin n) (Fin n) ℝ), (∀ s, M s ∈ MI I) → WeakModel M rs →
  ∀ ρ ∈ rs, ∀ δ : ℝ, 0 < δ → eval M ρ.1 - eval M ρ.2 ∉ LI I δ

/-- **Corollary 1(2), `D = E_I`.** Unary affine interpretations `α(s)(x) = F₀(s) + F₁(s) x` with
`F₁(s) ∈ E_I`, `α(s)` mapping `E_I` into itself, all rules of the system weakly oriented on `E_I`
(`UnaryWeakE`); `F₀(s)` may have negative entries. No rule has its difference in `P_{I,δ}` on all
of `E_I`. -/
def Cor1_2_E : Prop :=
  ∀ (n : ℕ) (rs : List (Word × Word)), IsSystem rs →
  ∀ (I : Finset (Fin n)) (F0 F1 : Letter → Matrix (Fin n) (Fin n) ℝ), UnaryWeakE I F0 F1 rs →
  ∀ ρ ∈ rs, ∀ δ : ℝ, 0 < δ →
    ¬ ∀ x ∈ EI I, uapp F0 F1 ρ.1 x - uapp F0 F1 ρ.2 x ∈ PI I δ

/-- **Corollary 1(2), `D = M_I`** (no diagonal condition), `I` nonempty, with `L_{I,δ}`. -/
def Cor1_2_M : Prop :=
  ∀ (n : ℕ) (rs : List (Word × Word)), IsSystem rs →
  ∀ (I : Finset (Fin n)), I.Nonempty →
  ∀ (F0 F1 : Letter → Matrix (Fin n) (Fin n) ℝ), UnaryWeakM I F0 F1 rs →
  ∀ ρ ∈ rs, ∀ δ : ℝ, 0 < δ →
    ¬ ∀ x ∈ MI I, uapp F0 F1 ρ.1 x - uapp F0 F1 ρ.2 x ∈ LI I δ

/-- **Corollary 1(3)(i), corner form.** Nonnegative matrices with `(M_s)_ii ≥ 1` and
`(M_s)_jj ≥ 1` for every letter: no rule has `(M_ℓ - M_r)_ij ≥ δ`. -/
def Cor1_3_i : Prop :=
  ∀ (n : ℕ) (rs : List (Word × Word)), IsSystem rs →
  ∀ (M : Letter → Matrix (Fin n) (Fin n) ℝ) (i j : Fin n), WeakModel M rs →
    (∀ s, 1 ≤ M s i i) → (∀ s, 1 ≤ M s j j) →
  ∀ ρ ∈ rs, ∀ δ : ℝ, 0 < δ → ¬ δ ≤ eval M ρ.1 i j - eval M ρ.2 i j

/-- **Corollary 1(3)(ii), affine form, left-to-right composition.** Nonnegative `(A_s, b_s)` with
`(A_s)_ii ≥ 1`, all rules of the system weakly oriented in coefficient and constant (`AffWeak`): no rule
is strict by `δ` in the `(i, i)` coefficient or in component `i` of the constant. -/
def Cor1_3_ii_LR : Prop :=
  ∀ (n : ℕ) (rs : List (Word × Word)), IsSystem rs →
  ∀ (A : Letter → Matrix (Fin n) (Fin n) ℝ) (b : Letter → Fin n → ℝ) (i : Fin n),
    AffWeak A b rs → (∀ s, 1 ≤ A s i i) →
  ∀ ρ ∈ rs, ∀ δ : ℝ, 0 < δ →
    ¬ (δ ≤ eval A ρ.1 i i - eval A ρ.2 i i ∨ δ ≤ affb A b ρ.1 i - affb A b ρ.2 i)

/-- **Corollary 1(3)(ii), affine form, right-to-left composition**: the same with every word
read in reverse (`AffWeakRL`). -/
def Cor1_3_ii_RL : Prop :=
  ∀ (n : ℕ) (rs : List (Word × Word)), IsSystem rs →
  ∀ (A : Letter → Matrix (Fin n) (Fin n) ℝ) (b : Letter → Fin n → ℝ) (i : Fin n),
    AffWeakRL A b rs → (∀ s, 1 ≤ A s i i) →
  ∀ ρ ∈ rs, ∀ δ : ℝ, 0 < δ →
    ¬ (δ ≤ eval A ρ.1.reverse i i - eval A ρ.2.reverse i i ∨
        δ ≤ affb A b ρ.1.reverse i - affb A b ρ.2.reverse i)

/-- **Corollary 1(3)(iii), vector form.** Nonnegative vectors `λ₀`, `η₀` (`lam`, `rho` below) with `λ₀ M_s ≥ λ₀` and
`M_s η₀ ≥ η₀` for every letter: no rule has `λ₀ (M_ℓ - M_r) η₀ ≥ δ`. -/
def Cor1_3_iii : Prop :=
  ∀ (n : ℕ) (rs : List (Word × Word)), IsSystem rs →
  ∀ (M : Letter → Matrix (Fin n) (Fin n) ℝ) (lam rho : Fin n → ℝ), WeakModel M rs →
    (∀ i, 0 ≤ lam i) → (∀ i, 0 ≤ rho i) →
    (∀ s j, lam j ≤ (lam ᵥ* M s) j) → (∀ s i, rho i ≤ (M s *ᵥ rho) i) →
  ∀ ρ ∈ rs, ∀ δ : ℝ, 0 < δ → ¬ δ ≤ lam ⬝ᵥ ((eval M ρ.1 - eval M ρ.2) *ᵥ rho)

/-- **Corollary 1(4)(i) (and Corollary 2(2) for R_H^u), top rules, no diagonal bound.** Nonnegative affine interpretations in
written order. If all rules of the system are weakly oriented in coefficient and constant,
no top rule (`L0 → Lt`, `L1 → Lff`, `L2 → Lft` for H; `Rff → R0`, `Rttt → R22` for
H^rev) has a positive constant gap in component `i`. -/
def Cor1_4_i : Prop :=
  ∀ (n : ℕ) (I : Part4.AffineInterpretation (Fin n)) (i : Fin n),
    (Part4.WeakAffine I rulesH →
      ∀ p ∈ Part4.topRules, ¬ affb I.lin I.con p.2 i < affb I.lin I.con p.1 i) ∧
    (Part4.WeakAffine I (rev rulesH) →
      ∀ p ∈ Part4.topRulesRev, ¬ affb I.lin I.con p.2 i < affb I.lin I.con p.1 i)

/-- **Corollary 1(4)(ii) (and Corollary 2(2) for R_H^u), essential dependency pairs, no diagonal bound.** The marked root letter
has its own nonnegative affine coefficients (`J.marked`). If the usable rules are weakly oriented
by the unmarked interpretation and every pair of the essential component is weakly oriented in
row `i`, no pair has a positive constant gap in component `i`. -/
def Cor1_4_ii : Prop :=
  ∀ (n : ℕ) (J : Part4.MarkedInterpretation (Fin n)) (i : Fin n),
    Part4.AffineNonneg J.marked →
    (Part4.WeakAffine J.plain Part4.usableRules →
      (∀ p ∈ Part4.essentialPairs, Part4.WeakMarkedRow J i p) →
      ∀ p ∈ Part4.essentialPairs,
        ¬ Part4.markedCon J p.head p.rhs i < Part4.markedCon J p.head p.lhs i) ∧
    (Part4.WeakAffine J.plain Part4.usableRulesRev →
      (∀ p ∈ Part4.essentialPairsRev, Part4.WeakMarkedRow J i p) →
      ∀ p ∈ Part4.essentialPairsRev,
        ¬ Part4.markedCon J p.head p.rhs i < Part4.markedCon J p.head p.lhs i)

/-- The same two statements for R_H^u (top rules = its two used left rules) and R_H^u,rev. -/
def Cor1_4_i_R : Prop :=
  ∀ (n : ℕ) (I : Part4R.AffineInterpretation (Fin n)) (i : Fin n),
    (Part4R.WeakAffine I rulesRHu →
      ∀ p ∈ Part4R.topRules, ¬ affb I.lin I.con p.2 i < affb I.lin I.con p.1 i) ∧
    (Part4R.WeakAffine I (rev rulesRHu) →
      ∀ p ∈ Part4R.topRulesRev, ¬ affb I.lin I.con p.2 i < affb I.lin I.con p.1 i)

/-- **Corollary 1(4)(ii) (and Corollary 2(2) for R_H^u), essential dependency pairs, no diagonal bound.** The marked root letter
has its own nonnegative affine coefficients (`J.marked`). If the usable rules are weakly oriented
by the unmarked interpretation and every pair of the essential component is weakly oriented in
row `i`, no pair has a positive constant gap in component `i`. -/
def Cor1_4_ii_R : Prop :=
  ∀ (n : ℕ) (J : Part4R.MarkedInterpretation (Fin n)) (i : Fin n),
    Part4R.AffineNonneg J.marked →
    (Part4R.WeakAffine J.plain Part4R.usableRules →
      (∀ p ∈ Part4R.essentialPairs, Part4R.WeakMarkedRow J i p) →
      ∀ p ∈ Part4R.essentialPairs,
        ¬ Part4R.markedCon J p.head p.rhs i < Part4R.markedCon J p.head p.lhs i) ∧
    (Part4R.WeakAffine J.plain Part4R.usableRulesRev →
      (∀ p ∈ Part4R.essentialPairsRev, Part4R.WeakMarkedRow J i p) →
      ∀ p ∈ Part4R.essentialPairsRev,
        ¬ Part4R.markedCon J p.head p.rhs i < Part4R.markedCon J p.head p.lhs i)

/-! ## The proofs: each statement is an instance of the theorems of the part files -/

theorem cor1_1_all (hH : HMainBarrier) : Cor1_1 := by
  intro n rs hrs D hD M hMD hM ρ hρ δ hδ hcore
  rcases hrs with rfl | rfl | rfl | rfl
  · exact cor1_1 hH D hD M hMD hM ρ hρ δ hδ hcore
  · exact cor1_1_rev hH D hD M hMD hM ρ hρ δ hδ hcore
  · exact cor1_1 (barrier_RHu hH) D hD M hMD hM ρ hρ δ hδ hcore
  · exact cor1_1_rev (barrier_RHu hH) D hD M hMD hM ρ hρ δ hδ hcore

theorem cor1_1_EI_all (hH : HMainBarrier) : Cor1_1_EI := by
  intro n rs hrs I M hMD hM ρ hρ δ hδ hstrict
  rcases hrs with rfl | rfl | rfl | rfl
  · exact cor1_1_EI hH I M hMD hM ρ hρ δ hδ hstrict
  · exact cor1_1_EI_rev hH I M hMD hM ρ hρ δ hδ hstrict
  · exact cor1_1_EI (barrier_RHu hH) I M hMD hM ρ hρ δ hδ hstrict
  · exact cor1_1_EI_rev (barrier_RHu hH) I M hMD hM ρ hρ δ hδ hstrict

theorem cor1_1_MI_all (hH : HMainBarrier) : Cor1_1_MI := by
  intro n rs hrs I hI M hMD hM ρ hρ δ hδ hstrict
  rcases hrs with rfl | rfl | rfl | rfl
  · exact cor1_1_MI hH I hI M hMD hM ρ hρ δ hδ hstrict
  · exact cor1_1_MI_rev hH I hI M hMD hM ρ hρ δ hδ hstrict
  · exact cor1_1_MI (barrier_RHu hH) I hI M hMD hM ρ hρ δ hδ hstrict
  · exact cor1_1_MI_rev (barrier_RHu hH) I hI M hMD hM ρ hρ δ hδ hstrict

theorem cor1_2_E_all (hH : HMainBarrier) : Cor1_2_E := by
  intro n rs hrs I F0 F1 hW ρ hρ δ hδ hstrict
  rcases hrs with rfl | rfl | rfl | rfl
  · exact cor1_2_E hH I F0 F1 hW ρ hρ δ hδ hstrict
  · exact cor1_2_E_rev hH I F0 F1 hW ρ hρ δ hδ hstrict
  · exact cor1_2_E (barrier_RHu hH) I F0 F1 hW ρ hρ δ hδ hstrict
  · exact cor1_2_E_rev (barrier_RHu hH) I F0 F1 hW ρ hρ δ hδ hstrict

theorem cor1_2_M_all (hH : HMainBarrier) : Cor1_2_M := by
  intro n rs hrs I hI F0 F1 hW ρ hρ δ hδ hstrict
  rcases hrs with rfl | rfl | rfl | rfl
  · exact cor1_2_M hH I hI F0 F1 hW ρ hρ δ hδ hstrict
  · exact cor1_2_M_rev hH I hI F0 F1 hW ρ hρ δ hδ hstrict
  · exact cor1_2_M (barrier_RHu hH) I hI F0 F1 hW ρ hρ δ hδ hstrict
  · exact cor1_2_M_rev (barrier_RHu hH) I hI F0 F1 hW ρ hρ δ hδ hstrict

theorem cor1_3_i_all (hH : HMainBarrier) : Cor1_3_i := by
  intro n rs hrs M i j hM hi hj ρ hρ δ hδ hstrict
  rcases hrs with rfl | rfl | rfl | rfl
  · exact cor1_3_i hH M i j ρ δ hM hi hj hρ hδ hstrict
  · exact cor1_3_i_rev hH M i j ρ δ hM hi hj hρ hδ hstrict
  · exact cor1_3_i (barrier_RHu hH) M i j ρ δ hM hi hj hρ hδ hstrict
  · exact cor1_3_i_rev (barrier_RHu hH) M i j ρ δ hM hi hj hρ hδ hstrict

theorem cor1_3_ii_LR_all (hH : HMainBarrier) : Cor1_3_ii_LR := by
  intro n rs hrs A b i hw hi ρ hρ δ hδ hstrict
  rcases hrs with rfl | rfl | rfl | rfl
  · exact cor1_3_ii hH A b i ρ δ hw hi hρ hδ hstrict
  · exact cor1_3_ii_rev hH A b i ρ δ hw hi hρ hδ hstrict
  · exact cor1_3_ii (barrier_RHu hH) A b i ρ δ hw hi hρ hδ hstrict
  · exact cor1_3_ii_rev (barrier_RHu hH) A b i ρ δ hw hi hρ hδ hstrict

theorem cor1_3_ii_RL_all (hH : HMainBarrier) : Cor1_3_ii_RL := by
  intro n rs hrs A b i hw hi ρ hρ δ hδ hstrict
  rcases hrs with rfl | rfl | rfl | rfl
  · exact cor1_3_ii_RL hH A b i ρ δ hw hi hρ hδ hstrict
  · exact cor1_3_ii_RL_rev hH A b i ρ δ hw hi hρ hδ hstrict
  · exact cor1_3_ii_RL (barrier_RHu hH) A b i ρ δ hw hi hρ hδ hstrict
  · exact cor1_3_ii_RL_rev (barrier_RHu hH) A b i ρ δ hw hi hρ hδ hstrict

theorem cor1_3_iii_all (hH : HMainBarrier) : Cor1_3_iii := by
  intro n rs hrs M lam rho hM hlam hrho hl hr ρ hρ δ hδ hstrict
  rcases hrs with rfl | rfl | rfl | rfl
  · exact cor1_3_iii hH M lam rho ρ δ hM hlam hrho hl hr hρ hδ hstrict
  · exact cor1_3_iii_rev hH M lam rho ρ δ hM hlam hrho hl hr hρ hδ hstrict
  · exact cor1_3_iii (barrier_RHu hH) M lam rho ρ δ hM hlam hrho hl hr hρ hδ hstrict
  · exact cor1_3_iii_rev (barrier_RHu hH) M lam rho ρ δ hM hlam hrho hl hr hρ hδ hstrict

theorem cor1_4_i_all (hH : HMainBarrier) : Cor1_4_i := by
  intro n I i
  constructor
  · intro hI p hp hgap
    exact absurd (Part4.top_no_strict hH I hI i p hp) (not_le.mpr hgap)
  · intro hI p hp hgap
    exact absurd (Part4.top_rev_no_strict hH I hI i p hp) (not_le.mpr hgap)

theorem cor1_4_ii_all (hH : HMainBarrier) : Cor1_4_ii := by
  intro n J i hmarked
  constructor
  · intro hJ hpair p hp hgap
    exact absurd (Part4.dp_no_strict hH J hJ hmarked i hpair p hp) (not_le.mpr hgap)
  · intro hJ hpair p hp hgap
    exact absurd (Part4.dp_rev_no_strict hH J hJ hmarked i hpair p hp) (not_le.mpr hgap)


theorem cor1_4_i_R_all (hH : HMainBarrier) : Cor1_4_i_R := by
  intro n I i
  constructor
  · intro hI p hp hgap
    exact absurd (Part4R.top_no_strict (barrier_RHu hH) I hI i p hp) (not_le.mpr hgap)
  · intro hI p hp hgap
    exact absurd (Part4R.top_rev_no_strict (barrier_RHu hH) I hI i p hp) (not_le.mpr hgap)

theorem cor1_4_ii_R_all (hH : HMainBarrier) : Cor1_4_ii_R := by
  intro n J i hmarked
  constructor
  · intro hJ hpair p hp hgap
    exact absurd (Part4R.dp_no_strict (barrier_RHu hH) J hJ hmarked i hpair p hp) (not_le.mpr hgap)
  · intro hJ hpair p hp hgap
    exact absurd (Part4R.dp_rev_no_strict (barrier_RHu hH) J hJ hmarked i hpair p hp) (not_le.mpr hgap)


/-- **The corollary layer of the H paper**, from the single named hypothesis `HMainBarrier` (Theorem A, first
paragraph): Corollary 1(1)-(4) for H and H^rev, Corollary 2(1) (`barrier_RHu`), Corollary 2(2) for R_H^u and
R_H^u,rev, and the reversed barriers. -/
theorem corollaryH (hH : HMainBarrier) :
    Barrier rulesRHu ∧ BarrierRev rulesH ∧ BarrierRev rulesRHu ∧
    Cor1_1 ∧ Cor1_1_EI ∧ Cor1_1_MI ∧ Cor1_2_E ∧ Cor1_2_M ∧
    Cor1_3_i ∧ Cor1_3_ii_LR ∧ Cor1_3_ii_RL ∧ Cor1_3_iii ∧ Cor1_4_i ∧ Cor1_4_ii ∧ Cor1_4_i_R ∧ Cor1_4_ii_R :=
  ⟨barrier_RHu hH, barrierRev_of_barrier hH, barrierRev_of_barrier (barrier_RHu hH),
    cor1_1_all hH, cor1_1_EI_all hH, cor1_1_MI_all hH, cor1_2_E_all hH,
    cor1_2_M_all hH, cor1_3_i_all hH, cor1_3_ii_LR_all hH, cor1_3_ii_RL_all hH,
    cor1_3_iii_all hH, cor1_4_i_all hH, cor1_4_ii_all hH, cor1_4_i_R_all hH, cor1_4_ii_R_all hH⟩

#print axioms CollatzH.corollaryH
#print axioms CollatzH.bridge

end CollatzH
