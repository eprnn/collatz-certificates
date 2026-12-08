import SolRLRealPolynomial
import Mathlib.Data.Nat.Choose.Basic

namespace SolRLRealPolynomialControls

/-- The nonintegral coefficients of x(x-1)/2 still give natural values. -/
theorem choose_two_dominates : ∃ C, ∀ n : Nat, C ≤ n → n ≤ n.choose 2 := by
  let p : Polynomial ℝ := Polynomial.C (1 / 2) * Polynomial.X * (Polynomial.X - 1)
  have agrees (n : Nat) : (n.choose 2 : ℝ) = p.eval (n : ℝ) := by
    cases n with
    | zero => simp [p]
    | succ k =>
      have twice := Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 1)).two_dvd
      rw [← Nat.choose_two_right] at twice
      have twiceReal := congrArg (fun x : Nat => (x : ℝ)) twice
      push_cast at twiceReal
      simp [p]
      nlinarith [twiceReal]
  rcases SolRLRealPolynomial.natural_valued_polynomial_slice _ p agrees (Nat.choose_mono 2) with flat | grows
  · have impossible := flat 2
    simp at impossible
  · exact grows

#print axioms choose_two_dominates

end SolRLRealPolynomialControls
