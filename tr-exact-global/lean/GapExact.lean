import GapRule0
import GapRule1
import GapRule2
import GapRule3
import GapRule4
import GapRule5
import GapRule6
import GapRule7
import GapRule8

namespace Gap

/-- The order is f0,f1,f2,t0,t1,t2,L0,L1,L2. -/
def bound (r : Nat) := #[4,2,1,6,4,7,2,4,4].getD r 0

def witness (r : Nat) := #[25,3,3,9,9,4865,3,73,43].getD r 0

private theorem cases_rule {r : Nat} (hr : r < 9) :
  r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 := by omega

theorem upper (r : Nat) (hr : r < 9) (w : Word) : avoids r (bound r + 1) w = false := by
  rcases cases_rule hr with h|h|h|h|h|h|h|h|h <;> subst r
  · exact R0.upper w
  · exact R1.upper w
  · exact R2.upper w
  · exact R3.upper w
  · exact R4.upper w
  · exact R5.upper w
  · exact R6.upper w
  · exact R7.upper w
  · exact R8.upper w

theorem lower (r : Nat) (hr : r < 9) : avoids r (bound r) (bits (witness r / 2)) = true := by
  rcases cases_rule hr with h|h|h|h|h|h|h|h|h <;> subst r
  · exact R0.lower
  · exact R1.lower
  · exact R2.lower
  · exact R3.lower
  · exact R4.lower
  · exact R5.lower
  · exact R6.lower
  · exact R7.lower
  · exact R8.lower

theorem witness_odd (r : Nat) (hr : r < 9) : witness r % 2 = 1 ∧ 1 < witness r := by
  rcases cases_rule hr with h|h|h|h|h|h|h|h|h <;> subst r <;> decide +kernel

theorem prefix_of_avoids (r : Nat) {k m : Nat} (h : k ≤ m) (w : Word) :
    avoids r m w = true → avoids r k w = true := by
  induction k generalizing m w with
  | zero => intro _; rfl
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [avoids]
      cases next r w with
      | none => exact id
      | some v => exact ih (by omega) v

/-- Exact maximum over odd canonical integer inputs, with an explicit attaining integer. -/
theorem exact_max (r : Nat) (hr : r < 9) :
    (∀ n k, avoids r k (bits (n/2)) = true → k ≤ bound r) ∧
    (witness r % 2 = 1 ∧ 1 < witness r ∧ avoids r (bound r) (bits (witness r / 2)) = true) := by
  refine ⟨?_, (witness_odd r hr).1, (witness_odd r hr).2, lower r hr⟩
  intro n k h
  by_cases hn : k ≤ bound r
  · exact hn
  exfalso
  have t := prefix_of_avoids r (k := bound r + 1) (by omega) _ h
  rw [upper r hr] at t
  contradiction

end Gap
