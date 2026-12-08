import FRTiny
import Chambers

namespace FRGlobal
open PowerCliqueWQO PowerCliqueWQO.Sym PowerCliqueCoverage
open ClosedFRSimulation

private theorem combine_small (a b : Nat) (ha : 3≤a) (hb : 0<b) (sm : b≤2) :
    B a+B b < B (a+b) := by
  have side := absorb_side (a-2) b (by omega) hb
  have bnd : B b ≤ b*(b+1) := by
    rcases (show b=1 ∨ b=2 by omega) with rfl|rfl <;> decide
  rw [b_large ha,b_large (by omega : 3≤a+b),show a+b-2=(a-2)+b by omega]
  omega

theorem combine (a b : Nat) (ha : 0<a) (hb : 0<b) (tot : 3≤a+b) :
    B a + B b < B (a+b) := by
  by_cases smA : a≤2
  · by_cases smB : b≤2
    · rcases (show a=1 ∨ a=2 by omega) with rfl|rfl <;>
        rcases (show b=1 ∨ b=2 by omega) with rfl|rfl <;> first | omega | decide +kernel
    · simpa only [Nat.add_comm b a,Nat.add_comm (B b) (B a)] using combine_small b a (by omega) ha smA
  · by_cases smB : b≤2
    · exact combine_small a b (by omega) hb smB
    · rw [b_large (by omega : 3≤a),b_large (by omega : 3≤b),b_large tot]
      rw [show a+b-2=(a-2)+(b-2)+2 by omega]
      exact absorb_closed _ _ (by omega) (by omega)

theorem b_strict {a n : Nat} (hn : 3≤n) (lt : a<n) : B a<B n := by
  by_cases az : a=0
  · subst a
    by_cases small : n=3
    · subst n; decide +kernel
    · have h := side_strict n (by omega)
      rw [b_large hn]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) h
  · have c := combine a (n-a) (by omega) (by omega) (by omega)
    rw [show a+(n-a)=n by omega] at c
    omega

/-- At fixed input size all schedules obey the envelope. From size three on,
even an unfinished path attaining the envelope must start at the stated word. -/
theorem sharp {w : Word} {rs z} (p : ClosedFRSimulation.Path w rs z) :
    rs.length≤B w.length ∧ (3≤w.length → rs.length=B w.length → w=winnerN w.length) := by
  by_cases sm : w.length≤3
  · exact tiny sm p
  have big : 4≤w.length := by omega
  rcases Chambers.classify w with side | ⟨ds,clean,eq⟩ | ⟨u,v,hu,hv,eq,cut⟩
  · have s := Chambers.one_sided p side
    have k := side_strict w.length big
    rw [b_large (by omega : 3≤w.length)]
    exact ⟨by omega,by omega⟩
  · have wid : w.length=ds.length+2 := by rw [eq]; simp
    have source : w=closeWord ds := eq
    have ht := all_closed ds clean
    have hit := ht.2 rs z (source ▸ p)
    have hpos : 0<ds.length := by omega
    obtain ⟨le,iff⟩ := all_closed_champion ds clean _ rfl hpos ht
    rw [b_large (by omega : 3≤w.length),show w.length-2=ds.length by omega]
    refine ⟨Nat.le_trans hit le,?_⟩
    intro _ full
    rw [full] at hit
    have same := iff.mp (Nat.le_antisymm le hit)
    change w=closeWord (render (ClosedFR.starWord (w.length-2)))
    rw [show w.length-2=ds.length by omega]
    exact source.trans (congrArg closeWord same)
  · obtain ⟨x,y,ls,ts,_,left,right,perm⟩ := Chambers.split_path u v cut (eq ▸ p)
    have a := (sharp left).1
    have b := (sharp right).1
    have us := List.length_pos_iff.mpr hu
    have vs := List.length_pos_iff.mpr hv
    have width : w.length=u.length+v.length := by rw [eq,List.length_append]
    have c := combine _ _ us vs (by omega)
    rw [perm.length_eq,List.length_append,width]
    exact ⟨by omega,by omega⟩
termination_by w.length
decreasing_by
  all_goals
    have width : w.length=u.length+v.length := by rw [eq,List.length_append]
    have us := List.length_pos_iff.mpr hu
    have vs := List.length_pos_iff.mpr hv
    omega

/-- Arbitrary initial words of at most n letters, all redex choices and arbitrary endpoints. -/
theorem cap {n : Nat} (hn : 3≤n) {w rs z} (bound : w.length≤n)
    (p : ClosedFRSimulation.Path w rs z) :
    rs.length≤H (n-2) ∧ (rs.length=H (n-2) → w=winnerN n) := by
  rw [←b_large hn]
  obtain ⟨le,tie⟩ := sharp p
  by_cases eq : w.length=n
  · rw [←eq]; exact ⟨le,tie (by omega)⟩
  · have gap := b_strict hn (by omega : w.length<n)
    exact ⟨by omega,by omega⟩

theorem winner_attains (n : Nat) (hn : 3≤n) :
    (winnerN n).length=n ∧ IsHeight (winnerN n) (H (n-2)) := by
  obtain ⟨_,len,ht⟩ := winner (n-2)
  exact ⟨len.trans (by omega),ht⟩

/-- Equality in the all-word problem characterizes precisely the ternary
Mersenne champion. The length bound allows all incomplete initial sizes. -/
theorem only_winner (n : Nat) (hn : 3≤n) (w : Word) (bound : w.length≤n) :
    IsHeight w (H (n-2)) ↔ w=winnerN n := by
  constructor
  · rintro ⟨⟨ls,z,len,path,_⟩,_⟩
    exact (cap hn bound path).2 len
  · rintro rfl
    exact (winner_attains n hn).2

theorem envelope_mono {a n : Nat} (le : a≤n) : B a≤B n := by
  by_cases eq : a=n
  · rw [eq]; exact Nat.le_refl _
  by_cases hn : 3≤n
  · exact Nat.le_of_lt (b_strict hn (by omega))
  · have tab : ∀ i j : Fin 3, i.val≤j.val → B i.val≤B j.val := by decide +kernel
    exact tab ⟨a,by omega⟩ ⟨n,by omega⟩ le

/-- Exact, attained envelope for all N. Its first three values are 0, 0, 1. -/
theorem all_sizes (n : Nat) :
    (∀ (w : Word) (ls : List Rule) (z : Word), w.length≤n →
      ClosedFRSimulation.Path w ls z → ls.length≤B n) ∧
    ∃ w : Word, w.length=n ∧ IsHeight w (B n) := by
  have up (w : Word) (ls : List Rule) (z : Word) (bound : w.length≤n)
      (p : ClosedFRSimulation.Path w ls z) : ls.length ≤ B n :=
    Nat.le_trans (sharp p).1 (envelope_mono bound)
  refine ⟨up,?_⟩
  by_cases large : 3≤n
  · obtain ⟨len,ht⟩ := winner_attains n large
    exact ⟨_,len,b_large large ▸ ht⟩
  have somePath : ∃ (w : Word) (ls : List Rule) (z : Word),
      w.length=n ∧ ls.length=B n ∧ ClosedFRSimulation.Path w ls z := by
    rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with rfl|rfl|rfl
    · exact ⟨[],[],[],rfl,rfl,.nil _⟩
    · exact ⟨[f],[],[f],rfl,rfl,.nil _⟩
    · have step : DeletedDiamond.Step allowed [f,d0] ([f,d0],[d0,f]) [d0,f] :=
        .here rfl (by decide +kernel)
      exact ⟨_,[_],_,rfl,rfl,.cons step (.nil _)⟩
  obtain ⟨w,ls,z,len,cost,p⟩ := somePath
  have norm : ClosedFRSimulation.Normal z := by
    intro r y st
    have impossible := up w _ _ (by omega) (p.snoc st)
    rw [List.length_append,List.length_singleton,cost] at impossible; omega
  exact ⟨w,len,⟨⟨ls,z,cost,p,norm⟩,fun rs y q => up w rs y (by omega) q⟩⟩

/-- The finite floor-log expression is an attained maximum over all words,
with equality in the starting-word height exactly at the explicit champion. -/
theorem floor_sum_maximum (n : Nat) (hn : 3≤n) :
    let m:=n-2
    let k:=ClosedFR.exponent m
    let h:=ClosedFR.sumBelow m (fun i => k-ClosedFR.floorLogThree (i+1)) +
      ClosedFR.sumBelow k (fun j => k-j+ClosedFR.ceilLogThree j)
    (∀ (w : Word) (ls : List Rule) (z : Word), w.length≤n →
      ClosedFRSimulation.Path w ls z → ls.length≤h) ∧
    ((winnerN n).length=n ∧ IsHeight (winnerN n) h) ∧
    (∀ w : Word, w.length≤n → (IsHeight w h ↔ w=winnerN n)) := by
  dsimp only
  rw [← ClosedFR.exact_maximum_formula (n-2) (by omega)]
  exact ⟨fun _ _ _ l q => (cap hn l q).1,winner_attains n hn,only_winner n hn⟩

#print axioms floor_sum_maximum
#print axioms all_sizes

#print axioms sharp
#print axioms cap
#print axioms winner_attains
#print axioms only_winner

end FRGlobal
