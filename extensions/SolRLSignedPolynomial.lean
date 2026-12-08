import SolRLSliceClipping
import RLSliceResult

namespace SolRLSignedPolynomial

open PowerCliqueWQO
open UniformSliceThreshold (Vec update SliceDichotomy)

/-- Integer polynomial expressions evaluated on natural vectors. -/
inductive Expr (d : Nat) where
  | const : Int → Expr d
  | var : Fin d → Expr d
  | add : Expr d → Expr d → Expr d
  | sub : Expr d → Expr d → Expr d
  | mul : Expr d → Expr d → Expr d

def Expr.eval {d : Nat} (x : Vec d) : Expr d → Int
  | .const c => c
  | .var i => x i
  | .add p q => p.eval x + q.eval x
  | .sub p q => p.eval x - q.eval x
  | .mul p q => p.eval x * q.eval x

private theorem addDiff (a b c d : Int) :
    (a + b) - (c + d) = (a - c) + (b - d) := by omega

private theorem subDiff (a b c d : Int) :
    (a - b) - (c - d) = (a - c) - (b - d) := by omega

private theorem mulDiff (a b c d : Int) :
    a * b - c * d = (a - c) * b + c * (b - d) := by
  rw [Int.sub_mul, Int.mul_sub]
  omega

/-- Substituting n for zero in one variable changes the value by a multiple of n. -/
theorem dvd_slice_difference {d : Nat} (p : Expr d) (x : Vec d) (i : Fin d) (n : Nat) :
    (n : Int) ∣ p.eval (update x i n) - p.eval (update x i 0) := by
  induction p with
  | const c =>
    simp [Expr.eval]
  | var k =>
    by_cases h : k = i <;> simp [Expr.eval, update, h]
  | add p q ihp ihq =>
    simp only [Expr.eval, addDiff]
    exact Int.dvd_add ihp ihq
  | sub p q ihp ihq =>
    simp only [Expr.eval]
    rw [subDiff]
    exact Int.dvd_sub ihp ihq
  | mul p q ihp ihq =>
    simp only [Expr.eval]
    rw [mulDiff]
    obtain ⟨u, hu⟩ := ihp
    obtain ⟨v, hv⟩ := ihq
    rw [hu, hv]
    refine ⟨u * q.eval (update x i n) + p.eval (update x i 0) * v, ?_⟩
    rw [Int.mul_add]
    congr 1 <;> ac_rfl

/-- Each coordinate of F agrees with an integer polynomial on natural inputs. -/
def HasSignedPolynomialCoordinates {d : Nat} (F : Vec d → Vec d) : Prop :=
  ∀ j, ∃ p : Expr d, ∀ x, p.eval x = (F x j : Int)

/-- Monotonicity transfers the integer divisibility statement to natural increments. -/
theorem sliceDichotomy_of_signed_polynomial {d : Nat} (F : Vec d → Vec d)
    (mono : UniformSliceThreshold.Mono F)
    (polynomial : HasSignedPolynomialCoordinates F) : SliceDichotomy F := by
  intro x i j
  obtain ⟨p, hp⟩ := polynomial j
  let g := fun n => F (update x i n) j
  have sliceMono {a b : Nat} (hab : a ≤ b) : g a ≤ g b := by
    apply mono _ _ _ j
    intro k
    by_cases h : k = i
    · simpa [update, h] using hab
    · simp [update, h]
  apply SolRLSliceClipping.constantOrEventuallyDominatesOfDvd g sliceMono
  intro n
  apply Int.ofNat_dvd.mp
  rw [Int.ofNat_sub (sliceMono (Nat.zero_le n))]
  simpa only [hp] using dvd_slice_difference p x i n

/-- A direct right-to-left barrier when the zero symbol is signed polynomial. -/
theorem no_uniform_rule_RL_signed_polynomial {d : Nat} (I : Sym → Vec d → Vec d)
    (lt : Vec d → Vec d → Prop) (compatible : ∀ {a b}, lt a b → ¬ ∀ j, b j ≤ a j)
    (mono : RLPumpBridge.Preserves (fun a b : Vec d => ∀ j, a j ≤ b j) I)
    (strictMono : RLPumpBridge.Preserves lt I)
    (weak : RLPumpBridge.WeakRulesRL (fun a b : Vec d => ∀ j, a j ≤ b j) I)
    (polynomial : HasSignedPolynomialCoordinates (I .f)) :
    ∀ rule ∈ rules, ¬ ∀ p, lt (RLPumpBridge.evalRL I rule.2 p)
                              (RLPumpBridge.evalRL I rule.1 p) :=
  RLSliceResult.no_uniform_rule_RL I lt compatible mono strictMono weak
    (sliceDichotomy_of_signed_polynomial (I .f) (mono .f) polynomial)

#print axioms dvd_slice_difference
#print axioms sliceDichotomy_of_signed_polynomial
#print axioms no_uniform_rule_RL_signed_polynomial

end SolRLSignedPolynomial
