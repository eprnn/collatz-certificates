import ResonancePeriods

namespace ResonanceGreedy
open ResonanceSchedules ResonancePeriods
open ResonanceSchedules.Block

/-- At zero we use zero as a default. Only strictly positive arguments are queried. -/
def ord (n : Nat) : Nat :=
  if _ : n>0 ∧ n%2=0 then ord (n/2)+1 else 0
termination_by n
decreasing_by omega

theorem read_order {n k : Nat} (hn : 0<n) (h : V n k) : ord n=k := by
  induction k generalizing n with
  | zero =>
    change n%2=1 at h
    rw [ord]
    split <;> omega
  | succ k ih =>
    rcases h with ⟨he,h⟩
    rw [ord, dite_eq_left ⟨hn,he⟩,ih (by omega) h]

/-- At an O-entry of depth at least three, reserve the final two odd steps for
the first B, then take the maximal number of consecutive B blocks. -/
def choose (n : Nat) : Option (Nat × Nat × Nat) :=
  if ord (n+1) < 3 then none else
    let a := ord (n+1)-2
    let mid := orbit a n
    let b := ord (mid+5)/3
    some (a,b,orbit (3*b) mid)

private theorem timeO (a : Nat) : time (copies O a)=a := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [copies,time,ih]

theorem orbit_add (k l n : Nat) : orbit (k+l) n = orbit l (orbit k n) := by
  induction k generalizing n with
  | zero => simp [orbit]
  | succ k ih => rw [Nat.succ_add]; exact ih _

/-- The arithmetic policy deterministically chooses this very period.
The choice uses the current integer and the two exact valuations only. -/
theorem forced {a n m} (p : Path (period a) n m) (s : Switches a n m) :
    choose n = some (a+4,1,m) := by
  have hn := read_order (by omega : 0<n+1) (period_shell p)
  obtain ⟨u,v,h₁,h₂,h₃,_,h₅,_⟩ := s
  have hv := read_order (by omega : 0<v+5) h₅
  have hfirst := (first_descent_guard h₁).1
  rw [timeO] at hfirst
  have hsecond : orbit 1 u = v := (first_descent_guard h₂).1
  have hlast : orbit 3 v = m := (first_descent_guard h₃).1
  have home : orbit (a+4) n = v := by
    rw [show a+4=a+3+1 by omega,orbit_add,hfirst,hsecond]
  simp only [choose,hn,show ¬ a+6<3 by omega,ite_false,
    show a+6-2=a+4 by omega,home,hv]
  exact congrArg (fun w => some (a+4,1,w)) hlast

#print axioms forced
end ResonanceGreedy
