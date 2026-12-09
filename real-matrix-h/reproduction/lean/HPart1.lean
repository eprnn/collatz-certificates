import HBase
import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Corollary 1(1): core matrix interpretations of string rewriting systems

Thiemann, Hofbauer, Le Huitouze, Waldmann (FSCD 2026), Section 4.2 and Corollary 17.
A *domain* is a set of entrywise nonnegative matrices that contains `1` and is closed under
products (so `D* = D`). `core_δ(D)` is the set of nonnegative `A` such that `X A Y` has an entry
`≥ δ` for all `X, Y ∈ D`. A rule is strict when its difference lies in `core_δ(D)`; the other
rules are weakly oriented (entrywise). We show: under the framed-word barrier of the rule list
the single hypothesis `Barrier rs` (hypotheses, not axioms), no such interpretation strictly
orients a rule of the system or of the reversed system. The two concrete domains of Lemma 16
(`E_I` with `P_{I,δ}`, and `M_I` with `L_{I,δ}`, the latter with no diagonal condition)
follow as corollaries.
-/

namespace CollatzH

open Matrix BigOperators Letter

section
variable {N : Type} [Fintype N] [DecidableEq N]

/-! ## Generic drops: all contexts, and the reversed system by transposition -/

/-- a drop of `Φ` at every firing in every context is in particular a drop at framed firings -/
theorem no_strict_rule_all {rs : List (Word × Word)} (hB : Barrier rs)
    (M : Letter → Matrix N N ℝ) (c : N → N → ℝ) (ρ : Word × Word) (δ : ℝ)
    (hM : WeakModel M rs) (hc : ∀ i j, 0 ≤ c i j) (hρ : ρ ∈ rs) (hδ : 0 < δ)
    (hdrop : ∀ u v : Word, Phi M c (u ++ ρ.2 ++ v) + δ ≤ Phi M c (u ++ ρ.1 ++ v)) : False :=
  hB N M c ρ δ hM hc hρ hδ (fun u v _ => hdrop u v)

/-- the reversed system: transpose every matrix, which turns a weak model of `(rev rs)` into a
weak model of `rules` and reverses every word inside `Φ` -/
theorem no_strict_rule_rev_all {rs : List (Word × Word)} (hB : Barrier rs)
    (M : Letter → Matrix N N ℝ) (c : N → N → ℝ) (ρ : Word × Word) (δ : ℝ)
    (hM : WeakModel M (rev rs)) (hc : ∀ i j, 0 ≤ c i j) (hρ : ρ ∈ (rev rs)) (hδ : 0 < δ)
    (hdrop : ∀ u v : Word, Phi M c (u ++ ρ.2 ++ v) + δ ≤ Phi M c (u ++ ρ.1 ++ v)) : False := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hρ
  refine no_strict_rule_all hB (fun s => (M s)ᵀ) (fun i j => c j i) q δ
    (weakModel_transpose hM) (fun i j => hc j i) hq hδ ?_
  intro u v
  have h := hdrop v.reverse u.reverse
  rw [phi_transpose, phi_transpose]
  simpa [List.reverse_append, List.append_assoc] using h

omit [DecidableEq N] in
/-- helper: one product term is at most the matrix-product entry -/
theorem le_mul_apply {X Y : Matrix N N ℝ} (hX : ∀ i j, 0 ≤ X i j) (hY : ∀ i j, 0 ≤ Y i j)
    (i k j : N) : X i k * Y k j ≤ (X * Y) i j := by
  rw [Matrix.mul_apply]
  exact Finset.single_le_sum (f := fun l => X i l * Y l j)
    (fun l _ => mul_nonneg (hX i l) (hY l j)) (Finset.mem_univ k)

omit [DecidableEq N] in
theorem mul_nonneg' {X Y : Matrix N N ℝ} (hX : ∀ i j, 0 ≤ X i j) (hY : ∀ i j, 0 ≤ Y i j)
    (i j : N) : 0 ≤ (X * Y) i j := by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun l _ => mul_nonneg (hX i l) (hY l j)

/-- helper: if every entry weakly drops and one entry drops by `δ`, the all-ones `Φ` drops by `δ` -/
theorem phi_drop_of_entry {M : Letter → Matrix N N ℝ} {x y : Word} {δ : ℝ}
    (hle : ∀ i j, eval M y i j ≤ eval M x i j)
    (hent : ∃ i j, δ ≤ eval M x i j - eval M y i j) :
    Phi M (fun _ _ => 1) y + δ ≤ Phi M (fun _ _ => 1) x := by
  obtain ⟨a, b, hab⟩ := hent
  unfold Phi
  simp only [one_mul]
  have h1 : ∀ i, 0 ≤ ∑ j, (eval M x i j - eval M y i j) := fun i =>
    Finset.sum_nonneg fun j _ => sub_nonneg.2 (hle i j)
  have key : eval M x a b - eval M y a b ≤ ∑ i, ∑ j, (eval M x i j - eval M y i j) :=
    calc eval M x a b - eval M y a b ≤ ∑ j, (eval M x a j - eval M y a j) :=
          Finset.single_le_sum (f := fun j => eval M x a j - eval M y a j)
            (fun j _ => sub_nonneg.2 (hle a j)) (Finset.mem_univ b)
      _ ≤ ∑ i, ∑ j, (eval M x i j - eval M y i j) :=
          Finset.single_le_sum (f := fun i => ∑ j, (eval M x i j - eval M y i j))
            (fun i _ => h1 i) (Finset.mem_univ a)
  have hsplit : ∑ i, ∑ j, (eval M x i j - eval M y i j)
      = ∑ i, ∑ j, eval M x i j - ∑ i, ∑ j, eval M y i j := by
    simp [Finset.sum_sub_distrib]
  linarith

/-! ## Domains and cores -/

/-- STATEMENT. A domain: entrywise nonnegative matrices, containing `1`, closed under products. -/
def IsDomain (D : Set (Matrix N N ℝ)) : Prop :=
  (∀ X ∈ D, ∀ i j, 0 ≤ X i j) ∧ (1 : Matrix N N ℝ) ∈ D ∧ ∀ X ∈ D, ∀ Y ∈ D, X * Y ∈ D

/-- STATEMENT. `core_δ(D) = {A ≥ 0 : D A D ⊆ P_δ}`, `P_δ` = nonnegative matrices with an entry `≥ δ`. -/
def core (D : Set (Matrix N N ℝ)) (δ : ℝ) : Set (Matrix N N ℝ) :=
  {A | (∀ i j, 0 ≤ A i j) ∧ ∀ X ∈ D, ∀ Y ∈ D, ∃ i j, δ ≤ (X * A * Y) i j}

theorem eval_mem {D : Set (Matrix N N ℝ)} (hD : IsDomain D) {M : Letter → Matrix N N ℝ}
    (hMD : ∀ s, M s ∈ D) (w : Word) : eval M w ∈ D := by
  induction w with
  | nil => simpa [eval] using hD.2.1
  | cons s w ih => simpa [eval] using hD.2.2 _ (hMD s) _ ih

/-- the strict difference, placed in any context, keeps an entry `≥ δ` -/
theorem core_context {D : Set (Matrix N N ℝ)} (hD : IsDomain D) {M : Letter → Matrix N N ℝ}
    (hMD : ∀ s, M s ∈ D) {ρ : Word × Word} {δ : ℝ} (hcore : eval M ρ.1 - eval M ρ.2 ∈ core D δ)
    (u v : Word) : ∃ i j, δ ≤ eval M (u ++ ρ.1 ++ v) i j - eval M (u ++ ρ.2 ++ v) i j := by
  obtain ⟨-, hX⟩ := hcore
  obtain ⟨i, j, hij⟩ := hX _ (eval_mem hD hMD u) _ (eval_mem hD hMD v)
  refine ⟨i, j, ?_⟩
  have e : ∀ q : Word, eval M (u ++ q ++ v) = eval M u * eval M q * eval M v := fun q => by
    rw [eval_append, eval_append]
  have hd : eval M u * (eval M ρ.1 - eval M ρ.2) * eval M v =
      eval M u * eval M ρ.1 * eval M v - eval M u * eval M ρ.2 * eval M v := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [e, e]
  rw [hd] at hij
  simpa [Matrix.sub_apply] using hij

/-- **Corollary 1(1), the system.** No domain interpretation weakly orienting all rules of the system
has a rule whose difference lies in `core_δ(D)`. -/
theorem cor1_1 {rs : List (Word × Word)} (hB : Barrier rs) (D : Set (Matrix N N ℝ)) (hD : IsDomain D)
    (M : Letter → Matrix N N ℝ) (hMD : ∀ s, M s ∈ D) (hM : WeakModel M rs)
    (ρ : Word × Word) (hρ : ρ ∈ rs) (δ : ℝ) (hδ : 0 < δ)
    (hcore : eval M ρ.1 - eval M ρ.2 ∈ core D δ) : False :=
  no_strict_rule_all hB M (fun _ _ => 1) ρ δ hM (fun _ _ => zero_le_one) hρ hδ
    (fun u v => phi_drop_of_entry (eval_context_le hM hρ u v) (core_context hD hMD hcore u v))

/-- **Corollary 1(1), the reversed system.** -/
theorem cor1_1_rev {rs : List (Word × Word)} (hB : Barrier rs) (D : Set (Matrix N N ℝ))
    (hD : IsDomain D) (M : Letter → Matrix N N ℝ) (hMD : ∀ s, M s ∈ D)
    (hM : WeakModel M (rev rs)) (ρ : Word × Word) (hρ : ρ ∈ (rev rs)) (δ : ℝ) (hδ : 0 < δ)
    (hcore : eval M ρ.1 - eval M ρ.2 ∈ core D δ) : False :=
  no_strict_rule_rev_all hB M (fun _ _ => 1) ρ δ hM (fun _ _ => zero_le_one) hρ hδ
    (fun u v => phi_drop_of_entry (eval_context_le hM hρ u v) (core_context hD hMD hcore u v))

/-! ## The two concrete domains of FSCD 2026, Section 4.2 (Lemma 16) -/

/-- STATEMENT. `E_I = {A ≥ 0 : ∀ i ∈ I, A_ii ≥ 1}`. -/
def EI (I : Finset N) : Set (Matrix N N ℝ) := {A | (∀ i j, 0 ≤ A i j) ∧ ∀ i ∈ I, 1 ≤ A i i}

/-- STATEMENT. `M_I = {A ≥ 0 : ∀ i ∈ I, ∃ j ∈ I, A_ij ≥ 1}` (no diagonal condition). -/
def MI (I : Finset N) : Set (Matrix N N ℝ) :=
  {A | (∀ i j, 0 ≤ A i j) ∧ ∀ i ∈ I, ∃ j ∈ I, 1 ≤ A i j}

/-- STATEMENT. `P_{I,δ} = {A ≥ 0 : ∃ i, j ∈ I, A_ij ≥ δ}`. -/
def PI (I : Finset N) (δ : ℝ) : Set (Matrix N N ℝ) :=
  {A | (∀ i j, 0 ≤ A i j) ∧ ∃ i ∈ I, ∃ j ∈ I, δ ≤ A i j}

/-- STATEMENT. `L_{I,δ} = {A ≥ 0 : ∀ i ∈ I, ∃ j ∈ I, A_ij ≥ δ}`. -/
def LI (I : Finset N) (δ : ℝ) : Set (Matrix N N ℝ) :=
  {A | (∀ i j, 0 ≤ A i j) ∧ ∀ i ∈ I, ∃ j ∈ I, δ ≤ A i j}

omit [Fintype N] in
theorem one_nonneg' (i j : N) : 0 ≤ (1 : Matrix N N ℝ) i j := by
  rw [Matrix.one_apply]; split_ifs <;> norm_num

theorem isDomain_EI (I : Finset N) : IsDomain (EI I) := by
  refine ⟨fun X hX => hX.1, ⟨one_nonneg', fun i _ => by simp⟩, fun X hX Y hY => ⟨?_, ?_⟩⟩
  · exact mul_nonneg' hX.1 hY.1
  · intro i hi
    have h1 := le_mul_apply hX.1 hY.1 i i i
    have h2 : 1 ≤ X i i * Y i i := one_le_mul_of_one_le_of_one_le (hX.2 i hi) (hY.2 i hi)
    linarith

theorem isDomain_MI (I : Finset N) : IsDomain (MI I) := by
  refine ⟨fun X hX => hX.1, ⟨one_nonneg', fun i hi => ⟨i, hi, by simp⟩⟩,
    fun X hX Y hY => ⟨mul_nonneg' hX.1 hY.1, ?_⟩⟩
  intro i hi
  obtain ⟨k, hk, hXk⟩ := hX.2 i hi
  obtain ⟨l, hl, hYl⟩ := hY.2 k hk
  refine ⟨l, hl, ?_⟩
  have h1 := le_mul_apply hX.1 hY.1 i k l
  have h2 : 1 ≤ X i k * Y k l := one_le_mul_of_one_le_of_one_le hXk hYl
  linarith

omit [DecidableEq N] in
/-- FSCD 2026 Lemma 16, the inclusion used: `P_{I,δ} ⊆ core_δ(E_I)`. -/
theorem PI_sub_core {I : Finset N} {δ : ℝ} {A : Matrix N N ℝ} (hA : A ∈ PI I δ) :
    A ∈ core (EI I) δ := by
  refine ⟨hA.1, fun X hX Y hY => ?_⟩
  obtain ⟨i, hi, j, hj, hAij⟩ := hA.2
  refine ⟨i, j, ?_⟩
  have hXA : ∀ a b, 0 ≤ (X * A) a b := mul_nonneg' hX.1 hA.1
  have h1 : X i i * A i j ≤ (X * A) i j := le_mul_apply hX.1 hA.1 i i j
  have h2 : (X * A) i j * Y j j ≤ (X * A * Y) i j := le_mul_apply hXA hY.1 i j j
  have h3 : A i j ≤ X i i * A i j := le_mul_of_one_le_left (hA.1 i j) (hX.2 i hi)
  have h4 : (X * A) i j ≤ (X * A) i j * Y j j := le_mul_of_one_le_right (hXA i j) (hY.2 j hj)
  linarith

omit [DecidableEq N] in
/-- FSCD 2026 Lemma 16, the inclusion used: `L_{I,δ} ⊆ core_δ(M_I)` for nonempty `I`. -/
theorem LI_sub_core {I : Finset N} (hI : I.Nonempty) {δ : ℝ} {A : Matrix N N ℝ}
    (hA : A ∈ LI I δ) : A ∈ core (MI I) δ := by
  refine ⟨hA.1, fun X hX Y hY => ?_⟩
  obtain ⟨i, hi⟩ := hI
  obtain ⟨k, hk, hXk⟩ := hX.2 i hi
  obtain ⟨j, hj, hAkj⟩ := hA.2 k hk
  obtain ⟨l, hl, hYjl⟩ := hY.2 j hj
  refine ⟨i, l, ?_⟩
  have hXA : ∀ a b, 0 ≤ (X * A) a b := mul_nonneg' hX.1 hA.1
  have h1 : X i k * A k j ≤ (X * A) i j := le_mul_apply hX.1 hA.1 i k j
  have h2 : (X * A) i j * Y j l ≤ (X * A * Y) i l := le_mul_apply hXA hY.1 i j l
  have h3 : A k j ≤ X i k * A k j := le_mul_of_one_le_left (hA.1 k j) hXk
  have h4 : (X * A) i j ≤ (X * A) i j * Y j l := le_mul_of_one_le_right (hXA i j) hYjl
  linarith

/-- **Corollary 1(1) for `E_I` with `P_{I,δ}`, the system and the reversed system.** -/
theorem cor1_1_EI {rs : List (Word × Word)} (hB : Barrier rs) (I : Finset N)
    (M : Letter → Matrix N N ℝ) (hMD : ∀ s, M s ∈ EI I) (hM : WeakModel M rs)
    (ρ : Word × Word) (hρ : ρ ∈ rs) (δ : ℝ) (hδ : 0 < δ)
    (hstrict : eval M ρ.1 - eval M ρ.2 ∈ PI I δ) : False :=
  cor1_1 hB (EI I) (isDomain_EI I) M hMD hM ρ hρ δ hδ (PI_sub_core hstrict)

theorem cor1_1_EI_rev {rs : List (Word × Word)} (hB : Barrier rs) (I : Finset N)
    (M : Letter → Matrix N N ℝ) (hMD : ∀ s, M s ∈ EI I) (hM : WeakModel M (rev rs))
    (ρ : Word × Word) (hρ : ρ ∈ (rev rs)) (δ : ℝ) (hδ : 0 < δ)
    (hstrict : eval M ρ.1 - eval M ρ.2 ∈ PI I δ) : False :=
  cor1_1_rev hB (EI I) (isDomain_EI I) M hMD hM ρ hρ δ hδ (PI_sub_core hstrict)

/-- **Corollary 1(1) for `M_I` with `L_{I,δ}` (no diagonal condition), the system and
the reversed system.** -/
theorem cor1_1_MI {rs : List (Word × Word)} (hB : Barrier rs) (I : Finset N) (hI : I.Nonempty)
    (M : Letter → Matrix N N ℝ) (hMD : ∀ s, M s ∈ MI I) (hM : WeakModel M rs)
    (ρ : Word × Word) (hρ : ρ ∈ rs) (δ : ℝ) (hδ : 0 < δ)
    (hstrict : eval M ρ.1 - eval M ρ.2 ∈ LI I δ) : False :=
  cor1_1 hB (MI I) (isDomain_MI I) M hMD hM ρ hρ δ hδ (LI_sub_core hI hstrict)

theorem cor1_1_MI_rev {rs : List (Word × Word)} (hB : Barrier rs) (I : Finset N) (hI : I.Nonempty)
    (M : Letter → Matrix N N ℝ) (hMD : ∀ s, M s ∈ MI I) (hM : WeakModel M (rev rs))
    (ρ : Word × Word) (hρ : ρ ∈ (rev rs)) (δ : ℝ) (hδ : 0 < δ)
    (hstrict : eval M ρ.1 - eval M ρ.2 ∈ LI I δ) : False :=
  cor1_1_rev hB (MI I) (isDomain_MI I) M hMD hM ρ hρ δ hδ (LI_sub_core hI hstrict)

end

#print axioms CollatzH.cor1_1
#print axioms CollatzH.cor1_1_rev
#print axioms CollatzH.cor1_1_EI
#print axioms CollatzH.cor1_1_EI_rev
#print axioms CollatzH.cor1_1_MI
#print axioms CollatzH.cor1_1_MI_rev

end CollatzH
