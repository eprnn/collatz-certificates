import Base
import Part1Core
import Part2Unary
import Part3Classic
import Part4TopDP

/-!
# Corollary 1, assembled

Each part of Corollary 1 of the paper is one `def … : Prop` below, over the index type `Fin n`
(`n` is the paper's dimension `N`). The theorem `corollary1` proves all of them from the paper's
two analytic inputs, `TheoremA` and `StrictReduction` (see `Base.lean`). Both are hypotheses of
the theorem, not axioms: the proofs of Theorem A and of the strictness reduction (Lemmas 2.1 and
2.2 of the paper) are not formalized.

A *system* is `rules` (collatz-T) or `rulesRev` (collatz-T^rev). Words compose in written order.
Where the paper distinguishes the index `1`, an arbitrary index `i` is used here.
-/

namespace CollatzT

open Matrix BigOperators Letter

/-- The two systems of the corollary: collatz-T and its reversal. -/
def IsSystem (rs : List (Word × Word)) : Prop := rs = rules ∨ rs = rulesRev

/-! ## The statements -/

/-- **Corollary 1(1).** Over a domain `D` (nonnegative matrices, containing `1`, closed under
products), no interpretation that weakly orients all eleven rules has a rule whose difference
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
`F₁(s) ∈ E_I`, `α(s)` mapping `E_I` into itself, all eleven rules weakly oriented on `E_I`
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
`(A_s)_ii ≥ 1`, all eleven rules weakly oriented in coefficient and constant (`AffWeak`): no rule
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

/-- **Corollary 1(3)(iii), vector form.** Nonnegative vectors `λ₀`, `ρ₀` with `λ₀ M_s ≥ λ₀` and
`M_s ρ₀ ≥ ρ₀` for every letter: no rule has `λ₀ (M_ℓ - M_r) ρ₀ ≥ δ`. -/
def Cor1_3_iii : Prop :=
  ∀ (n : ℕ) (rs : List (Word × Word)), IsSystem rs →
  ∀ (M : Letter → Matrix (Fin n) (Fin n) ℝ) (lam rho : Fin n → ℝ), WeakModel M rs →
    (∀ i, 0 ≤ lam i) → (∀ i, 0 ≤ rho i) →
    (∀ s j, lam j ≤ (lam ᵥ* M s) j) → (∀ s i, rho i ≤ (M s *ᵥ rho) i) →
  ∀ ρ ∈ rs, ∀ δ : ℝ, 0 < δ → ¬ δ ≤ lam ⬝ᵥ ((eval M ρ.1 - eval M ρ.2) *ᵥ rho)

/-- **Corollary 1(4)(i), top rules, no diagonal bound.** Nonnegative affine interpretations in
written order. If all eleven rules of the system are weakly oriented in coefficient and constant,
no top rule (`L0 → Lt`, `L1 → Lff`, `L2 → Lft` for collatz-T; `Rf → R`, `Rt → R2` for
collatz-T^rev) has a positive constant gap in component `i`. -/
def Cor1_4_i : Prop :=
  ∀ (n : ℕ) (I : Part4.AffineInterpretation (Fin n)) (i : Fin n),
    (Part4.WeakAffine I rules →
      ∀ p ∈ Part4.topRules, ¬ affb I.lin I.con p.2 i < affb I.lin I.con p.1 i) ∧
    (Part4.WeakAffine I rulesRev →
      ∀ p ∈ Part4.topRulesRev, ¬ affb I.lin I.con p.2 i < affb I.lin I.con p.1 i)

/-- **Corollary 1(4)(ii), essential dependency pairs, no diagonal bound.** The marked root letter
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

/-! ## The proofs: each statement is an instance of the theorems of the part files -/

theorem cor1_1_all (hA : TheoremA) (hS : StrictReduction) : Cor1_1 := by
  intro n rs hrs D hD M hMD hM ρ hρ δ hδ hcore
  rcases hrs with rfl | rfl
  · exact cor1_1 hA hS D hD M hMD hM ρ hρ δ hδ hcore
  · exact cor1_1_rev hA hS D hD M hMD hM ρ hρ δ hδ hcore

theorem cor1_1_EI_all (hA : TheoremA) (hS : StrictReduction) : Cor1_1_EI := by
  intro n rs hrs I M hMD hM ρ hρ δ hδ hstrict
  rcases hrs with rfl | rfl
  · exact cor1_1_EI hA hS I M hMD hM ρ hρ δ hδ hstrict
  · exact cor1_1_EI_rev hA hS I M hMD hM ρ hρ δ hδ hstrict

theorem cor1_1_MI_all (hA : TheoremA) (hS : StrictReduction) : Cor1_1_MI := by
  intro n rs hrs I hI M hMD hM ρ hρ δ hδ hstrict
  rcases hrs with rfl | rfl
  · exact cor1_1_MI hA hS I hI M hMD hM ρ hρ δ hδ hstrict
  · exact cor1_1_MI_rev hA hS I hI M hMD hM ρ hρ δ hδ hstrict

theorem cor1_2_E_all (hA : TheoremA) (hS : StrictReduction) : Cor1_2_E := by
  intro n rs hrs I F0 F1 hW ρ hρ δ hδ hstrict
  rcases hrs with rfl | rfl
  · exact cor1_2_E hA hS I F0 F1 hW ρ hρ δ hδ hstrict
  · exact cor1_2_E_rev hA hS I F0 F1 hW ρ hρ δ hδ hstrict

theorem cor1_2_M_all (hA : TheoremA) (hS : StrictReduction) : Cor1_2_M := by
  intro n rs hrs I hI F0 F1 hW ρ hρ δ hδ hstrict
  rcases hrs with rfl | rfl
  · exact cor1_2_M hA hS I hI F0 F1 hW ρ hρ δ hδ hstrict
  · exact cor1_2_M_rev hA hS I hI F0 F1 hW ρ hρ δ hδ hstrict

theorem cor1_3_i_all (hA : TheoremA) (hS : StrictReduction) : Cor1_3_i := by
  intro n rs hrs M i j hM hi hj ρ hρ δ hδ hstrict
  rcases hrs with rfl | rfl
  · exact cor1_3_i hA hS M i j ρ δ hM hi hj hρ hδ hstrict
  · exact cor1_3_i_rev hA hS M i j ρ δ hM hi hj hρ hδ hstrict

theorem cor1_3_ii_LR_all (hA : TheoremA) (hS : StrictReduction) : Cor1_3_ii_LR := by
  intro n rs hrs A b i hw hi ρ hρ δ hδ hstrict
  rcases hrs with rfl | rfl
  · exact cor1_3_ii hA hS A b i ρ δ hw hi hρ hδ hstrict
  · exact cor1_3_ii_rev hA hS A b i ρ δ hw hi hρ hδ hstrict

theorem cor1_3_ii_RL_all (hA : TheoremA) (hS : StrictReduction) : Cor1_3_ii_RL := by
  intro n rs hrs A b i hw hi ρ hρ δ hδ hstrict
  rcases hrs with rfl | rfl
  · exact cor1_3_ii_RL hA hS A b i ρ δ hw hi hρ hδ hstrict
  · exact cor1_3_ii_RL_rev hA hS A b i ρ δ hw hi hρ hδ hstrict

theorem cor1_3_iii_all (hA : TheoremA) (hS : StrictReduction) : Cor1_3_iii := by
  intro n rs hrs M lam rho hM hlam hrho hl hr ρ hρ δ hδ hstrict
  rcases hrs with rfl | rfl
  · exact cor1_3_iii hA hS M lam rho ρ δ hM hlam hrho hl hr hρ hδ hstrict
  · exact cor1_3_iii_rev hA hS M lam rho ρ δ hM hlam hrho hl hr hρ hδ hstrict

theorem cor1_4_i_all (hA : TheoremA) (hS : StrictReduction) : Cor1_4_i := by
  intro n I i
  constructor
  · intro hI p hp hgap
    exact absurd (Part4.top_no_strict hA hS I hI i p hp) (not_le.mpr hgap)
  · intro hI p hp hgap
    exact absurd (Part4.top_rev_no_strict hA hS I hI i p hp) (not_le.mpr hgap)

theorem cor1_4_ii_all (hA : TheoremA) (hS : StrictReduction) : Cor1_4_ii := by
  intro n J i hmarked
  constructor
  · intro hJ hpair p hp hgap
    exact absurd (Part4.dp_no_strict hA hS J hJ hmarked i hpair p hp) (not_le.mpr hgap)
  · intro hJ hpair p hp hgap
    exact absurd (Part4.dp_rev_no_strict hA hS J hJ hmarked i hpair p hp) (not_le.mpr hgap)

/-- **Corollary 1 of the paper**, from Theorem A and the strictness reduction. -/
theorem corollary1 (hA : TheoremA) (hS : StrictReduction) :
    Cor1_1 ∧ Cor1_1_EI ∧ Cor1_1_MI ∧ Cor1_2_E ∧ Cor1_2_M ∧
    Cor1_3_i ∧ Cor1_3_ii_LR ∧ Cor1_3_ii_RL ∧ Cor1_3_iii ∧ Cor1_4_i ∧ Cor1_4_ii :=
  ⟨cor1_1_all hA hS, cor1_1_EI_all hA hS, cor1_1_MI_all hA hS, cor1_2_E_all hA hS,
    cor1_2_M_all hA hS, cor1_3_i_all hA hS, cor1_3_ii_LR_all hA hS, cor1_3_ii_RL_all hA hS,
    cor1_3_iii_all hA hS, cor1_4_i_all hA hS, cor1_4_ii_all hA hS⟩

/-! ## A distinguishing instance

The conclusion of Corollary 1(3)(i) fails for the ten-rule system obtained by deleting `tR → 2R`,
already in dimension one: the model below (bits `1`, trits `2`, `L` and `R` `1`) weakly orients
the other ten rules, has diagonal entries `≥ 1`, and strictly orients `L0 → Lt` by `1`. So the
hypotheses of the statements above can be met, their strictness condition can be met, and the
weak orientation of `tR → 2R` cannot be dropped. (Nothing is claimed here about the other ten
rules taken one at a time.) -/

/-- collatz-T without the rule `tR → 2R`. -/
def rulesWithoutTR : List (Word × Word) :=
  [ ([f, R], [R]),
    ([f, d0], [d0, f]), ([f, d1], [d0, t]), ([f, d2], [d1, f]),
    ([t, d0], [d1, t]), ([t, d1], [d2, f]), ([t, d2], [d2, t]),
    ([L, d0], [L, t]), ([L, d1], [L, f, f]), ([L, d2], [L, f, t]) ]

theorem rulesWithoutTR_eq : rulesWithoutTR = rules.erase ([t, R], [d2, R]) := by decide

/-- the value of a letter in the one-dimensional model -/
def toyVal : Letter → ℝ
  | d0 | d1 | d2 => 2
  | _ => 1

/-- the one-dimensional model -/
def toy (s : Letter) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => toyVal s

theorem eval_toy (w : Word) (i j : Fin 1) : eval toy w i j = (w.map toyVal).prod := by
  induction w generalizing i j with
  | nil =>
    have h : i = j := Subsingleton.elim i j
    subst h
    simp [eval]
  | cons s w ih => simp [eval, Matrix.mul_apply, ih, toy]

theorem toyVal_ge_one (s : Letter) : 1 ≤ toyVal s := by
  cases s <;> norm_num [toyVal]

theorem distinguishing_instance :
    WeakModel toy rulesWithoutTR ∧ (∀ s, 1 ≤ toy s 0 0) ∧
      (1 : ℝ) ≤ eval toy [L, d0] 0 0 - eval toy [L, t] 0 0 := by
  refine ⟨⟨fun s i j => le_trans zero_le_one (toyVal_ge_one s), ?_⟩, fun s => toyVal_ge_one s, ?_⟩
  · intro p hp i j
    simp only [rulesWithoutTR, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [eval_toy, toyVal]
  · norm_num [eval_toy, toyVal]

end CollatzT

#print axioms CollatzT.corollary1
#print axioms CollatzT.distinguishing_instance
