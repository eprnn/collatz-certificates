import TRExact
import FinalCostFormula

namespace TRGlobal
open PowerCliqueWQO PowerCliqueWQO.Sym
open ClosedFR (Digit)
open ClosedFRSimulation (render decode)

/-- Least permitted encoded integer, including the implicit leading ternary one. -/
def threshold : Nat → Nat
  | 0 => 1
  | m+1 => 3*max (threshold m) (2^(Peak m).log2)

private theorem full_width (ds : List Digit) :
    ClosedFR.width (ClosedFR.value ds)=term ds.length ↔
      2^(Peak ds.length).log2 ≤ ClosedFR.value ds := by
  let n:=ClosedFR.value ds
  let m:=ds.length
  have npos : 0<n := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (ClosedFR.value_bounds ds).1
  have top := (ClosedFR.value_bounds ds).2
  have cap : n≤Peak m := by dsimp [n,m,Peak]; omega
  have w := ClosedFR.width_mono cap
  change n.log2+1=(Peak m).log2+1 ↔ 2^(Peak m).log2≤n
  change n.log2+1≤(Peak m).log2+1 at w
  rw [← Nat.le_log2 (by omega : n≠0)]
  omega

theorem interval (ds : List Digit) :
    Saturated ds ↔ ClosedFR.Pure ds ∧ threshold ds.length≤ClosedFR.value ds := by
  induction ds with
  | nil => simp [Saturated,ClosedFR.Pure,ClosedFR.count,threshold,ClosedFR.value]
  | cons d ds ih =>
    cases d with
    | bin d =>
      have c := ClosedFR.count_le ds
      simp only [Saturated,ClosedFR.Pure,ClosedFR.count,List.length_cons,false_iff,not_and]
      omega
    | ter d =>
      simp only [Saturated,ih,full_width,ClosedFR.Pure,ClosedFR.count,List.length_cons,ClosedFR.value,threshold,
        Nat.add_right_cancel_iff] at *
      have digit_lt := d.isLt
      by_cases c : threshold ds.length ≤ 2^(Peak ds.length).log2
      · rw [Nat.max_eq_right c]; omega
      · rw [Nat.max_eq_left (by omega : 2^(Peak ds.length).log2≤threshold ds.length)]; omega

private theorem threshold_lower (m : Nat) : 3^m≤threshold m := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    rw [threshold,Nat.pow_succ,Nat.mul_comm (3^m) 3]
    exact Nat.mul_le_mul_left 3 (Nat.le_trans ih (Nat.le_max_left _ _))

theorem threshold_bounds (m : Nat) : 3^m≤threshold m ∧ threshold m<2*3^m := by
  have sat := (prep_tie (twos m)).mp (by simpa [twos] using (two_values m).2)
  have lim := ((interval _).mp sat).2
  rw [(two_values m).1] at lim
  simp only [twos,List.length_replicate,Peak] at lim
  have low := threshold_lower m
  have pos : 0<3^m := Nat.pow_pos (by decide)
  exact ⟨low,by omega⟩

private theorem U_strict {a b : Nat} (h : a<b) : U a < U b := by
  have up := U_mono (show a+1≤b by omega)
  have step := term_ge a
  change U a+term a≤U b at up
  omega

/-- All ties at input-length cap m+1≥3, with a choice of exactly one pure
ternary representation per integer in the interval. -/
theorem winners_iff {m : Nat} (hm : 2≤m) (w : Word) (size : w.length≤m+1) :
    IsHeight w (U m) ↔
      ∃ v, threshold m≤v ∧ v<2*3^m ∧ w=L::render (ClosedFR.ternary m v) := by
  constructor
  · rintro ⟨⟨ls,z,len,path,_⟩,_⟩
    obtain ⟨bound,tie⟩ := sharp path
    have exact_size : w.length=m+1 := by
      by_cases eq : w.length=m+1
      · exact eq
      · have gap := U_strict (show w.length-1<m by omega)
        omega
    have diff : w.length-1=m := by omega
    obtain ⟨ds,same,sat⟩ := tie (by omega) (by rwa [diff])
    obtain ⟨pure,lower⟩ := (interval ds).mp sat
    have digits : ds.length=m := by
      have h := congrArg List.length same
      simp only [List.length_cons,ClosedFRSimulation.render_length] at h; omega
    have high := (ClosedFR.value_bounds ds).2
    have repr := ClosedFR.pure_recovers ds pure
    rw [digits] at lower high repr
    exact ⟨_,lower,high,by rwa [repr]⟩
  · rintro ⟨v,lo,hi,rfl⟩
    obtain ⟨len,pure,val⟩ := ClosedFR.ternary_spec m v (Nat.le_trans (threshold_bounds _).1 lo) hi
    have sat := (interval (ClosedFR.ternary m v)).mpr ⟨pure,by rwa [len,val]⟩
    have cost := (prep_tie _).mpr sat
    rw [len] at cost
    exact cost ▸ left_height _

def winnerCount (m : Nat) := 2*3^m-threshold m
def winnerAt (m : Nat) (i : Fin (winnerCount m)) : Word := L::render (ClosedFR.ternary m (threshold m+i.val))
def winners (m : Nat) : List Word := (List.finRange (winnerCount m)).map (winnerAt m)

private theorem in_interval {m : Nat} (i : Fin (winnerCount m)) :
    3^m≤threshold m+i.val ∧ threshold m+i.val<2*3^m := by
  have h := i.isLt
  have lim := threshold_bounds m
  unfold winnerCount at h
  omega

private theorem recover_index {m : Nat} (i : Fin (winnerCount m)) :
    ClosedFR.value (decode (winnerAt m i).tail) = threshold m+i.val := by
  change ClosedFR.value (decode (render _))=_
  rw [ClosedFRSimulation.decode_render]
  exact (ClosedFR.ternary_spec m _ (in_interval i).1 (in_interval i).2).2.2

theorem winners_nodup (m : Nat) : (winners m).Nodup := by
  apply List.Pairwise.map _ _ (List.nodup_finRange _)
  intro x y ne eq
  have same := congrArg (fun w:Word => ClosedFR.value (decode w.tail)) eq
  simp only [recover_index,Nat.add_left_cancel_iff] at same
  exact ne (Fin.ext same)

theorem winners_card (m : Nat) : (winners m).length=2*3^m-threshold m := by
  rw [winners,List.length_map,List.length_finRange]; rfl

theorem listed_winners (m : Nat) (hm : 2≤m) (w : Word) :
    w∈winners m ↔ w.length≤m+1 ∧ IsHeight w (U m) := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    have len : (winnerAt m i).length=m+1 := by
      simp only [winnerAt,List.length_cons,ClosedFRSimulation.render_length,
        (ClosedFR.ternary_spec m _ (in_interval i).1 (in_interval i).2).1]
    have size : (winnerAt m i).length≤m+1 := Nat.le_of_eq len
    exact ⟨size,(winners_iff hm _ size).mpr ⟨_,Nat.le_add_right _ _,(in_interval i).2,rfl⟩⟩
  · rintro ⟨len,h⟩
    obtain ⟨v,lo,hi,eq⟩ := (winners_iff hm w len).mp h
    let i : Fin (winnerCount m) := ⟨v-threshold m,by unfold winnerCount; omega⟩
    apply List.mem_map.mpr
    refine ⟨i,List.mem_finRange _,?_⟩
    have ident : threshold m+i.val=v := by dsimp [i]; omega
    simp [winnerAt,ident,eq]

theorem first_threshold : threshold 1=3 := by decide +kernel

/-- Floor and ceiling values are encoded by exact integer binary logarithms. -/
theorem term_formula (j : Nat) : term j=1+ClosedFR.ceilLogThree j := by
  simpa only [term,Peak,Nat.pow_one] using ClosedFR.width_odd_point 1 j (by decide)

theorem sum_formula (m : Nat) :
    U m=ClosedFR.sumBelow m (fun i => 1+ClosedFR.ceilLogThree i) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [U,ih,term_formula]; simp [ClosedFR.sumBelow,List.range_succ]

#print axioms sum_formula
#print axioms winners_card
#print axioms winners_nodup
#print axioms listed_winners

end TRGlobal
