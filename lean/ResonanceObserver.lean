import ResonanceGreedy
import ResonanceFiniteControl
import ResonancePolynomialShell

namespace ResonanceObserver
open ResonancePolynomialShell

/-- Two inputs give the same zero patterns and exact 2-adic polynomial orders.
The polynomials are in the variable n+1 with integer coefficients. -/
def Agree (fs : List (List Int)) (m n : Nat) : Prop :=
  ∀ c ∈ fs, (eval c (↑m+1)=0 ∧ eval c (↑n+1)=0) ∨
    ∃ k, HasOrder (eval c (↑m+1)) k ∧ HasOrder (eval c (↑n+1)) k

private theorem toIntOrder (n k : Nat) (hv : ResonanceSchedules.V n k) :
    HasOrder (n : Int) k := by
  induction k generalizing n with
  | zero =>
    exact ⟨(n:Int),by change n%2=1 at hv; omega,by simp⟩
  | succ k ih =>
    rcases hv with ⟨even,h⟩
    obtain ⟨u,hu,eq⟩ := ih (n/2) h
    refine ⟨u,hu,?_⟩
    calc
      (n:Int) = 2*((n/2:Nat):Int) := by omega
      _ = 2*(2^k*u) := by rw [eq]
      _ = 2^(k+1)*u := by rw [Int.pow_succ]; ac_rfl

/-- For any finite fixed polynomial list and number of possible memory tags,
there is a legal finite trajectory of increasing O^r B checkpoints on which
the polynomial valuation profiles agree. Every period carries both resonances.
An observer whose rank is nondecreasing in the integer inside each profile
and memory tag cannot strictly lower that rank in every period. -/
theorem polynomial_observer_barrier (fs : List (List Int)) (q lower : Nat) :
    ∃ (a : Nat) (g : Nat → Nat),
      (∀ i, i ≤ q → lower < g i) ∧
      (∀ i j, i ≤ q → j ≤ q → Agree fs (g i) (g j)) ∧
      (∀ i, i < q →
        ResonanceSchedules.Path (ResonancePeriods.period a) (g i) (g (i+1)) ∧
        g i < g (i+1) ∧ ResonancePeriods.Switches a (g i) (g (i+1))) ∧
      (∀ i, i < q → ResonanceGreedy.choose (g i) = some (a+4,1,g (i+1))) ∧
      ∀ {α : Type} (lt : α → α → Prop), (∀ x, ¬ lt x x) →
        (∀ {x y z}, lt x y → lt y z → lt x z) →
        ∀ (tag : Nat → Fin q) (H : Nat → Fin q → α),
          (∀ t m n, g 0 ≤ m → m ≤ n → Agree fs m n →
            ResonanceFiniteControl.Weak lt (H m t) (H n t)) →
          ¬ (∀ i, i < q → lt (H (g (i+1)) (tag (i+1))) (H (g i) (tag i))) := by
  obtain ⟨a,hs⟩ := finite_shell fs
  obtain ⟨g,head,steps⟩ := ResonancePeriods.checkpoints q a lower
  have eqs (i j : Nat) (hi : i ≤ q) (hj : j ≤ q) : Agree fs (g i) (g j) := by
    have vi := toIntOrder _ _ (head i hi).2
    have vj := toIntOrder _ _ (head j hj).2
    simpa only [Agree,Int.natCast_add,Int.natCast_one] using hs (a+6) (by omega) _ _ vi vj
  refine ⟨a,g,fun i hi => (head i hi).1,eqs,steps,fun i hi => ResonanceGreedy.forced (steps i hi).1 (steps i hi).2.2,?_⟩
  intro α lt irrefl trans tag H mono drops
  have inc (i j : Nat) (hi : i<j) (hj : j≤q) : g i < g j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have s := (steps j (by omega)).2.1
      by_cases h : i=j
      · simpa only [h] using s
      · exact Nat.lt_trans (ih (by omega) (by omega)) s
  have dec (i j : Nat) (hi : i<j) (hj : j≤q) : lt (H (g j) (tag j)) (H (g i) (tag i)) := by
    induction j with
    | zero => omega
    | succ j ih =>
      have s := drops j (by omega)
      by_cases h : i=j
      · simpa only [h] using s
      · exact trans s (ih (by omega) (by omega))
  obtain ⟨i,j,hij,same⟩ := ResonanceFiniteControl.repeatTag q (fun k => tag k.val)
  have hi := Nat.le_of_lt_succ i.isLt
  have hj := Nat.le_of_lt_succ j.isLt
  have falling := dec i j hij hj
  change tag i.val = tag j.val at same
  rw [same] at falling
  have base : g 0 ≤ g i := by
    by_cases hz : i.val=0
    · simp [hz]
    · exact Nat.le_of_lt (inc 0 i.val (by omega) hi)
  rcases mono (tag j) (g i) (g j) base (Nat.le_of_lt (inc i j hij hj))
    (eqs i j hi hj) with eq | rising
  · rw [eq] at falling
    exact irrefl _ falling
  · exact irrefl _ (trans rising falling)

#print axioms polynomial_observer_barrier
end ResonanceObserver
