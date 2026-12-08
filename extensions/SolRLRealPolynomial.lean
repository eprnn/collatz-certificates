import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.Linarith
import RLSliceResult

namespace SolRLRealPolynomial

open Filter
open UniformSliceThreshold (Vec update Constant Bound SliceDichotomy)
open PowerCliqueWQO (Sym rules)

/-- A monotone natural-valued real polynomial sequence is either constant or
    eventually at least the identity. No coefficient sign is imposed. -/
theorem natural_valued_polynomial_slice (g : Nat → Nat) (p : Polynomial ℝ)
    (agrees : ∀ n : Nat, (g n : ℝ) = p.eval (n : ℝ)) (mono : Monotone g) :
    (∀ n, g n = g 0) ∨ ∃ C, ∀ n, C ≤ n → n ≤ g n := by
  by_cases small : p.natDegree ≤ 1
  · have shape := Polynomial.eq_X_add_C_of_natDegree_le_one small
    have affine (n : Nat) : (g n : ℝ) = p.coeff 1 * (n : ℝ) + p.coeff 0 := by
      calc
        (g n : ℝ) = p.eval (n : ℝ) := agrees n
        _ = _ := by simpa using congrArg (Polynomial.eval (n : ℝ)) shape
    have a0 : (g 0 : ℝ) = p.coeff 0 := by simpa using affine 0
    have a1 : (g 1 : ℝ) = p.coeff 1 + p.coeff 0 := by simpa using affine 1
    by_cases same : g 1 = g 0
    · have flat : p.coeff 1 = 0 := by
        rw [same] at a1
        linarith
      refine .inl (fun n => ?_)
      have castEq : (g n : ℝ) = (g 0 : ℝ) := by rw [affine n, flat, zero_mul, zero_add, a0]
      exact Nat.cast_inj.mp castEq
    · have rise : g 0 + 1 ≤ g 1 := by
        have ordered := mono (Nat.zero_le 1)
        omega
      have riseReal : (g 0 : ℝ) + 1 ≤ (g 1 : ℝ) := by exact_mod_cast rise
      have slope : 1 ≤ p.coeff 1 := by linarith
      refine .inr ⟨0, fun n _ => ?_⟩
      have hMul := mul_le_mul_of_nonneg_right slope (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have hBase : 0 ≤ p.coeff 0 := a0 ▸ Nat.cast_nonneg (g 0)
      have out : (n : ℝ) ≤ (g n : ℝ) := by
        rw [affine n]
        simpa only [one_mul] using le_trans hMul (le_add_of_nonneg_right hBase)
      exact_mod_cast out
  · have degreeLt : (Polynomial.X : Polynomial ℝ).degree < p.degree := by
      apply Polynomial.degree_lt_degree
      simpa using Nat.lt_of_not_ge small
    have pPos : 0 < p.degree := lt_trans (by simp) degreeLt
    have castAlong : Tendsto (fun n : Nat => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have lead : 0 ≤ p.leadingCoeff := by
      by_contra neg
      have down := (Polynomial.tendsto_atBot_of_leadingCoeff_nonpos pPos (le_of_lt (lt_of_not_ge neg))).comp castAlong
      obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atBot.1 down (-1 : ℝ))
      have bad := hN N le_rfl
      change p.eval (N : ℝ) ≤ -1 at bad
      rw [← agrees N] at bad
      linarith [Nat.cast_nonneg (α := ℝ) (g N)]
    have diffPos : 0 < (p - Polynomial.X).degree := by
      rwa [Polynomial.degree_sub_eq_left_of_degree_lt degreeLt]
    have diffLead : 0 ≤ (p - Polynomial.X).leadingCoeff := by
      rwa [Polynomial.leadingCoeff_sub_of_degree_lt degreeLt]
    have up := (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg diffPos diffLead).comp castAlong
    obtain ⟨C, hC⟩ := eventually_atTop.1 (tendsto_atTop.1 up (0 : ℝ))
    refine .inr ⟨C, fun n hn => ?_⟩
    have useful := hC n hn
    change 0 ≤ (p - Polynomial.X).eval (n : ℝ) at useful
    rw [Polynomial.eval_sub, Polynomial.eval_X, ← agrees n] at useful
    have compare : (n : ℝ) ≤ (g n : ℝ) := sub_nonneg.mp useful
    exact_mod_cast compare

/-- Each coordinate of a map on natural vectors agrees with a real
    multivariate polynomial on the natural grid. -/
def HasRealPolynomialCoordinates {d : Nat} (F : Vec d → Vec d) : Prop :=
  ∀ j, ∃ p : MvPolynomial (Fin d) ℝ, ∀ x : Vec d,
    (F x j : ℝ) = MvPolynomial.eval (fun k => (x k : ℝ)) p

private theorem realizeSlice {d : Nat} {F : Vec d → Vec d} (poly : HasRealPolynomialCoordinates F)
    (x : Vec d) (i j : Fin d) : ∃ q : Polynomial ℝ, ∀ n : Nat,
    (F (update x i n) j : ℝ) = q.eval (n : ℝ) := by
  obtain ⟨p, hp⟩ := poly j
  let specialize : Fin d → Polynomial ℝ := fun k => if k = i then Polynomial.X else Polynomial.C (x k : ℝ)
  refine ⟨MvPolynomial.eval₂Hom Polynomial.C specialize p, fun n => ?_⟩
  rw [hp]
  symm
  change Polynomial.evalRingHom (n : ℝ) (MvPolynomial.eval₂Hom Polynomial.C specialize p) = _
  rw [MvPolynomial.map_eval₂Hom]
  have constHom : (Polynomial.evalRingHom (n : ℝ)).comp Polynomial.C = RingHom.id ℝ := by
    ext q
    simp
  rw [constHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_id]
  have evalArgs : (fun k => Polynomial.evalRingHom (n : ℝ) (specialize k)) =
      (fun k => (update x i n k : ℝ)) := by
    funext k
    by_cases equal : k = i <;> simp [specialize, update, equal]
  rw [evalArgs]

/-- The slice dichotomy holds for any coordinatewise monotone real-polynomial
    map sending every natural vector to a natural vector. -/
theorem sliceDichotomy_of_real_polynomial {d : Nat} (F : Vec d → Vec d)
    (mono : UniformSliceThreshold.Mono F) (polynomial : HasRealPolynomialCoordinates F) : SliceDichotomy F := by
  intro x i j
  obtain ⟨p, hp⟩ := realizeSlice polynomial x i j
  apply natural_valued_polynomial_slice _ p hp
  intro a b ab
  apply mono _ _ _ j
  intro k
  by_cases equal : k = i
  · simpa [update, equal] using ab
  · simp [update, equal]

/-- An end-to-end right-to-left direct barrier on natural vectors. Only
    the f map needs natural-valued real polynomial coordinates. -/
theorem no_uniform_rule_RL_real_polynomial {d : Nat} (I : Sym → Vec d → Vec d)
    (lt : Vec d → Vec d → Prop) (compatible : ∀ {a b}, lt a b → ¬ ∀ j, b j ≤ a j)
    (mono : RLPumpBridge.Preserves (fun a b : Vec d => ∀ j, a j ≤ b j) I)
    (strictMono : RLPumpBridge.Preserves lt I)
    (weak : RLPumpBridge.WeakRulesRL (fun a b : Vec d => ∀ j, a j ≤ b j) I)
    (polynomial : HasRealPolynomialCoordinates (I .f)) :
    ∀ rule ∈ rules, ¬ ∀ p, lt (RLPumpBridge.evalRL I rule.2 p) (RLPumpBridge.evalRL I rule.1 p) :=
  RLSliceResult.no_uniform_rule_RL I lt compatible mono strictMono weak
    (sliceDichotomy_of_real_polynomial (I .f) (mono .f) polynomial)

#print axioms natural_valued_polynomial_slice
#print axioms sliceDichotomy_of_real_polynomial
#print axioms no_uniform_rule_RL_real_polynomial

end SolRLRealPolynomial
