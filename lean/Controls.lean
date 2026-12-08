import ResonanceCofactor
import ResonanceGreedy

open ResonanceSchedules ResonanceGreedy ResonancePeriods
open ResonanceSchedules.Block

example : choose 1471 = some (4,1,8383) := by
  have h := read_order (n:=1472) (k:=6) (by decide) (by simp [V])
  have j := read_order (n:=7456) (k:=5) (by decide) (by simp [V])
  simp only [choose,show 1471+1=1472 by decide,h,show ¬ 6<3 by decide,ite_false,
    show 6-2=4 by decide,show orbit 4 1471=7451 by decide,show 7451+5=7456 by decide,j]
  decide
example : (List.range 8).map (fun i => orbit i 1471) =
  [1471,2207,3311,4967,7451,11177,16766,8383] := by decide
example : 2^(4+3*1)*131+8^1=3^(4+2*1)*23+9^1 := by decide
example : ∃ v, Path (copies O 4) 1471 v ∧ Path (copies B 1) v 8383 :=
  (ResonanceCofactor.cofactor_return_iff (a:=4) (a':=4) (u:=23) (u':=131) (b:=1)
    (by decide) (by decide)).mpr (by decide)
example : ¬∃ v, Path (copies O 4) 1471 v ∧ Path (copies B 1) v 8319 := by
  intro h
  have E := (ResonanceCofactor.cofactor_return_iff (a:=4) (a':=4) (u:=23) (u':=130) (b:=1)
    (by decide) (by decide)).mp h
  contradiction
