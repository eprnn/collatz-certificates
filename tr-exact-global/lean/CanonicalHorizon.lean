import GapAllTen
import ClockedTags
import Init.Data.Nat.Coprime

namespace CanonicalHorizon
open PowerCliqueWQO PowerCliqueWQO.Sym PowerCliqueCoverage
open PowerCliqueLift (Parity step)
open PowerCliqueTrace (canonicalTrace)
open GapCanonical (Guarded odds)
open GapAllTen (endpoint)

def chunk : Nat → Nat → List Parity
  | 0, _ => []
  | k+1, x => if x ≤ 1 then [] else (if x%2=0 then .even else .odd) :: chunk k (step x)

theorem chunk_spec (k x : Nat) (hx : 0 < x) :
    Guarded (chunk k x) x ∧ (chunk k x).length ≤ k ∧
    ((chunk k x).length=k ∨ endpoint (chunk k x) x=1) := by
  induction k generalizing x with
  | zero => exact ⟨trivial,by simp [chunk],.inl rfl⟩
  | succ k ih =>
    by_cases small : x≤1
    · simp [chunk,Guarded,endpoint,show x=1 by omega]
    · have hp : 0 < step x := by unfold step; split <;> omega
      obtain ⟨g,b,e⟩ := ih (step x) hp
      by_cases even : x%2=0 <;> simp only [chunk,ite_eq_right small, even, ite_true, ite_false,
        Guarded, List.length_cons, endpoint, reduceCtorEq] <;> grind

private theorem absent_even_div (ps : List Parity) (x : Nat) (g : Guarded ps x)
    (miss : ([f,R],[R]) ∉ canonicalTrace ps x) : 2^ps.length ∣ x+1 := by
  induction ps generalizing x with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨large,par,gr⟩ := g
    have tail := ih (step x) gr (fun hit => miss (List.mem_append_right _ hit))
    cases p with
    | even => exact (miss (List.mem_append_left _ (List.mem_cons_self (a := ([f,R],[R]))))).elim
    | odd =>
      have ho : x%2=1 := par
      obtain ⟨w,hw⟩ := tail
      have twice : 2*(step x + 1) = 3*(x+1) := by simp [step,ho]; omega
      have cop := Nat.Coprime.pow_left (ps.length+1) (by decide : Nat.Coprime 2 3)
      apply cop.dvd_of_dvd_mul_left
      refine ⟨w,?_⟩
      rw [← twice,hw,Nat.pow_succ]
      ac_rfl

/-- After log₂(x)+15 complete updates every one of the eleven rules has fired. -/
theorem full_coverage (ps : List Parity) (x : Nat) (g : Guarded ps x)
    (long : x.log2+15 ≤ ps.length) : ∀ q ∈ rules, q ∈ canonicalTrace ps x := by
  intro q hq
  by_cases even : q=([f,R],[R])
  · subst q
    apply Classical.byContradiction
    intro miss
    have h := Nat.le_of_dvd (by omega) (absent_even_div ps x g miss)
    have upper : x < 2^(x.log2+1) := Nat.lt_log2_self
    have le : 2^ps.length ≤ 2^(x.log2+1) := by omega
    have := (Nat.pow_le_pow_iff_right (by decide : 1<(2:Nat))).mp le
    omega
  · have := GapComplexity.shortcut_bound ps x g
    exact (GapAllTen.ten_rule_window ps x g (by omega)).2 q hq even

def growth (r : Rule) : Nat := if L ∈ r.1 then 1 else 0
def growthCount (rs : List Rule) := (rs.map growth).sum

@[simp] theorem growth_append (rs ss : List Rule) :
    growthCount (rs++ss) = growthCount rs + growthCount ss := by simp [growthCount]

private theorem metrics_internal (b : Bool) (c : Carry) :
    growth (internalRule b c) = 0 ∧ ClockedYAH.cost (internalRule b c)=0 := by
  cases b <;> cases c <;> decide
private theorem metrics_boundary (c : Carry) :
    growth (boundaryRule c) = 1 ∧ ClockedYAH.cost (boundaryRule c)=0 := by cases c <;> decide

private theorem sweep_metrics (bs : Bits) (c : Carry) :
    growthCount (sweep bs c).trace = 0 ∧ ClockedYAH.spent (sweep bs c).trace = 0 := by
  induction bs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih =>
    obtain ⟨k,s⟩ := ih
    simp [sweep,growthCount,ClockedYAH.spent, (metrics_internal b (sweep bs c).carry).1,
      (metrics_internal b (sweep bs c).carry).2] at *
    exact ⟨k,s⟩

theorem trace_metrics (ps : List Parity) (x : Nat) :
    growthCount (canonicalTrace ps x) = odds ps ∧ ClockedYAH.spent (canonicalTrace ps x) = ps.length := by
  induction ps generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨k,s⟩ := ih (step x)
    cases p with
    | even =>
      change growthCount ([([f,R],[R])] ++ _) = _ ∧ ClockedYAH.spent ([([f,R],[R])] ++ _) = _
      rw [growth_append,ClockedYAH.spent_append,k,s]
      simp [growthCount,growth,ClockedYAH.spent,ClockedYAH.cost,odds,Nat.add_comm]
    | odd =>
      have sm := sweep_metrics (encode (x/2)) .two
      obtain ⟨kc,sc⟩ := metrics_boundary (sweep (encode (x/2)) .two).carry
      change growthCount (oddTrace _ ++ _) = _ ∧ ClockedYAH.spent (oddTrace _ ++ _) = _
      rw [growth_append,ClockedYAH.spent_append,k,s]
      simp only [oddTrace,growth_append,ClockedYAH.spent_append,sm.1,sm.2]
      simp [growthCount,growth,ClockedYAH.spent,ClockedYAH.cost,odds,Nat.add_comm] at *
      exact ⟨kc,sc⟩

theorem size_bound {rs u v} (h : Traced rs u v) : v.length ≤ u.length + growthCount rs := by
  induction h with
  | nil => simp [growthCount]
  | @snoc rs x pre post lhs rhs h rule ih =>
    have diff : rhs.length ≤ lhs.length + growth (lhs,rhs) := by
      simp [rules] at rule
      rcases rule with h|h|h|h|h|h|h|h|h|h|h <;> rcases h with ⟨rfl,rfl⟩ <;> decide
    simp only [List.length_append] at ih ⊢
    rw [growth_append]
    change _ ≤ _ + (growthCount rs + (growth (lhs,rhs)+0))
    omega

end CanonicalHorizon
