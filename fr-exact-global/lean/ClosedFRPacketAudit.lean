import ClosedFRWords
import FinalCostFormula
import Chambers

namespace ClosedFRPacket
open PowerCliqueWQO
open ClosedFRSimulation

/-- Two finite integer sums. The empty payload is handled separately. -/
def maximum (m : Nat) := if m=0 then 0 else
    ClosedFR.sumBelow m (fun i => ClosedFR.exponent m-ClosedFR.floorLogThree (i+1)) +
    ClosedFR.sumBelow (ClosedFR.exponent m) (fun j => ClosedFR.exponent m-j+ClosedFR.ceilLogThree j)

theorem maximum_eq (m : Nat) : ClosedFR.score (ClosedFR.starWord m)=maximum m := by
  by_cases zero : m=0
  · subst m; decide +kernel
  · simpa only [maximum,ite_eq_right zero] using ClosedFR.exact_maximum_formula m (by omega)

theorem raw_attainment (m : Nat) :
    Digits (render (ClosedFR.starWord m)) ∧ (input (ClosedFR.starWord m)).length=m+2 ∧
    IsHeight (input (ClosedFR.starWord m)) (maximum m) := by
  rw [← maximum_eq]; exact winner m

/-- All raw mixed payloads, with both markers fixed. At each length the formula
is an attained upper bound, and equality characterizes exactly one literal word. -/
theorem raw_maximum (w : Word) (hw : Digits w) {h : Nat} (p : IsHeight (closeWord w) h) :
    h ≤ maximum w.length ∧ (h=maximum w.length ↔ w=render (ClosedFR.starWord w.length)) := by
  cases w with
  | nil =>
    have zero := height_unique p empty_height
    subst h
    decide +kernel
  | cons d w =>
    rw [← maximum_eq]
    exact all_closed_champion _ hw _ rfl (by simp) p

#print axioms ClosedFRSimulation.all_closed
#print axioms ClosedFRSimulation.normal_length
#print axioms ClosedFRSimulation.all_closed_champion
#print axioms ClosedFRSimulation.empty_height
#print axioms ClosedFR.unique_maximum
#print axioms ClosedFR.exact_maximum_formula
#print axioms raw_attainment
#print axioms raw_maximum
#print axioms Chambers.all_words
#print axioms Chambers.one_sided
#print axioms OneSidedCost.one_sided

end ClosedFRPacket
