import CanonicalHorizon
import DeletedDiamond

namespace BinaryDeletion
open PowerCliqueWQO PowerCliqueWQO.Sym PowerCliqueCoverage
open PowerCliqueLift (Parity step)
open PowerCliqueTrace (canonicalTrace)
open GapAllTen (endpoint)
open GapCanonical (Guarded odds)
open CanonicalHorizon
open DeletedDiamond (Allow lookup)

def allowed (ban : Rule) (r : Rule) := r ≠ ban

/-- Locate the first unavailable rule in a specific complete trace. -/
theorem first_wall (allow : Allow) {s rs v} (h : Traced rs s v) :
    (∀ q ∈ rs, allow q) ∨ ∃ ps tail pre a b out post,
      rs = ps++tail ∧ Traced ps s (pre ++ a::b::post) ∧ (∀ q ∈ ps, allow q) ∧
      lookup a b = some out ∧ ¬allow ([a,b],out) := by
  classical
  induction h with
  | nil => exact .inl (by simp)
  | @snoc rs x pre post lhs rhs h valid ih =>
    rcases ih with ok | ⟨ps,tail,u,a,b,out,z,eq,ht,good,hl,bad⟩
    · by_cases last : allow (lhs,rhs)
      · apply Or.inl
        intro q hq
        rcases List.mem_append.mp hq with mem | mem
        · exact ok q mem
        · obtain rfl := List.mem_singleton.mp mem
          exact last
      · obtain ⟨a,b,eq,hl⟩ := DeletedDiamond.rules_lookup valid
        change lhs=[a,b] at eq
        subst lhs
        exact .inr ⟨rs,[([a,b],rhs)],pre,a,b,rhs,post,rfl,by simpa using h,ok,hl,last⟩
    · exact .inr ⟨ps,tail++[(lhs,rhs)],u,a,b,out,z,by simp [eq,List.append_assoc],ht,good,hl,bad⟩

theorem odds_length (ps : List Parity) : odds ps ≤ ps.length := by
  induction ps with
  | nil => decide
  | cons p ps ih => cases p <;> simp only [odds,List.length_cons] <;> omega

theorem bitlength (x : Nat) : (encode x).length=x.log2 := by
  by_cases large : 2≤x
  · rw [encode,ite_eq_left large,List.length_append,bitlength (x/2)]
    rw [Nat.log2_def (n := x),ite_eq_left large]
    rfl
  · rw [encode,ite_eq_right large,Nat.log2_def (n := x),ite_eq_right large]
    rfl
termination_by x
decreasing_by omega

theorem lr_normal (allow : Allow) : DeletedDiamond.Normal allow (closed (encode 1)) := by
  intro r y first
  rw [show closed (encode 1) = [L,R] by decide +kernel] at first
  cases first with
  | here hl _ => contradiction
  | there _ h => cases h with | there _ empty => cases empty

private theorem small_trace (ps : List Parity) (x : Nat) (g : Guarded ps x)
    (hk : ps.length ≤ x.log2+15) :
    (canonicalTrace ps x).length ≤ 88*((x.log2+2)*(x.log2+2)) := by
  have ab := odds_length ps
  let m := x.log2+2
  have a1 : odds ps + 1 ≤ 8*m := by dsimp [m]; omega
  have a2 : odds ps ≤ 8*m := by omega
  have a3 : odds ps + 3 ≤ 9*m := by dsimp [m]; omega
  have prod := Nat.mul_le_mul a2 a3
  have prod2 := Nat.mul_le_mul a1 (by dsimp [m]; omega : x.log2≤m)
  have hc := GapComplexity.literal_length_bound ps x g
  rw [Nat.mul_assoc 2] at hc
  have e1 : 8*m*(9*m)=72*(m*m) := by grind
  have e2 : 8*m*m=8*(m*m) := by rw [Nat.mul_assoc]
  rw [e1] at prod; rw [e2] at prod2
  change _ ≤ 88*(m*m)
  omega

theorem cutoff_bound (x : Nat) (pos : 0<x) (ban : Rule) (member : ban∈rules) :
    let k := x.log2+15
    let ps := chunk k x
    let rs := canonicalTrace ps x
    Traced rs (closed (encode x)) (closed (encode (endpoint ps x))) ∧
    rs.length ≤ 88*((x.log2+2)*(x.log2+2)) ∧ growthCount rs ≤ x.log2+15 ∧
    ((∀ q∈rs, allowed ban q) → endpoint ps x=1) := by
  dsimp only
  let k := x.log2+15
  obtain ⟨g,len,ext⟩ := chunk_spec k x pos
  refine ⟨GapAllTen.guarded_trace _ _ g,small_trace _ _ g len,?_,?_⟩
  · rw [(trace_metrics _ _).1]
    exact Nat.le_trans (odds_length _) len
  · intro ok
    rcases ext with all | done
    · have h := full_coverage _ x g (Nat.le_of_eq all.symm) ban member
      exact False.elim (ok ban h rfl)
    · exact done

end BinaryDeletion
