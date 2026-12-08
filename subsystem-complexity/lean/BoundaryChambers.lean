import BoundaryLinear
import DeletionBound

namespace BoundaryLinear
open PowerCliqueWQO PowerCliqueWQO.Sym PowerCliqueCoverage
open BinaryDeletion (allowed)
open ChamberPrep (chamber)

/-- The guarded horizon supplies a linear number of boundary events followed
by a fixed normal form or a permanent wall with linearly bounded free length. -/
theorem binary (bs : Bits) (ban : Rule) (member : ban∈rules) :
    HasBound (allowed ban) (closed bs) (11*bs.length+48) := by
  let x := value bs
  have enc : encode x=bs := encode_value _
  have width : x.log2=bs.length := (BinaryDeletion.bitlength x).symm.trans (congrArg List.length enc)
  obtain ⟨qs,w,p,_,g,d,size,last⟩ := DeletionBound.binary_prefix x (value_positive _) ban member
  have suffixCost : HasBound (allowed ban) w w.length := by
    rcases last with normal|wallHit
    · exact (normal_bound normal).weaken (Nat.zero_le _)
    · exact wall_normal wallHit
  rw [enc] at p
  apply (suffixCost.prefix p).weaken
  unfold boundaryCount
  omega

private theorem chamber_bound (ds : Word) (hd : Chambers.Digits ds) (ban : Rule) (member : ban∈rules) :
    HasBound (allowed ban) (chamber ds) (25*(chamber ds).length) := by
  obtain ⟨rs,ws,p,noR,hl,_,endState⟩ := ChamberPrep.prepare (allowed ban) ds hd
  have tc := no_right p.traced.1 noR
  have sourceCount := OneSidedCost.count_le (chamber ds)
  have initial : (chamber ds).length = ds.length+2 := by simp [chamber]
  have last : (chamber ws).length = ws.length+2 := by simp [chamber]
  rcases endState with ⟨bs,rfl⟩|wallHit
  · have hb := binary bs ban member
    have after : HasBound (allowed ban) (chamber (bs.map bit)) (11*bs.length+48) := hb
    apply (after.prefix p).weaken
    simp only [List.length_map] at hl
    omega
  · apply ((wall_normal wallHit).prefix p).weaken
    omega

/-- Arbitrary initial words, arbitrary endpoints and arbitrary interleavings.
Each permanently omitted original rule gives the same absolute linear bound. -/
theorem global_path (ban : Rule) (member : ban∈rules) (w : Word) {rs t}
    (p : DeletedDiamond.Path (allowed ban) w rs t) : boundaryCount rs ≤ 25*w.length := by
  rcases Chambers.classify w with side | ⟨d,hd,rfl⟩ | ⟨u,v,hu,hv,rfl,cut⟩
  · have h := one_sided p.traced.1 side; omega
  · exact (chamber_bound d hd ban member).all p
  · obtain ⟨x,y,ls,ms,_,hl,hm,perm⟩ := Chambers.split_path u v cut p
    have left := global_path ban member u hl
    have right := global_path ban member v hm
    rw [boundary_perm perm,boundary_append,List.length_append]
    omega
termination_by w.length
decreasing_by
  all_goals
    have e : w = u++v := by assumption
    rw [e,List.length_append]
    have hp := List.length_pos_iff.mpr hu
    have hq := List.length_pos_iff.mpr hv
    omega

theorem global_bound {rs w t} (p : Traced rs w t) (ban : Rule) (member : ban∈rules)
    (omitted : ban ∉ rs) : boundaryCount rs ≤ 25*w.length := by
  apply global_path ban member w (DeletedDiamond.of_traced p ?_)
  intro q hq h
  exact omitted (h ▸ hq)

end BoundaryLinear
