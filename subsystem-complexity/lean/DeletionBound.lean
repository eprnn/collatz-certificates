import BinaryDeletion
import ChamberPrep

namespace DeletionBound
open PowerCliqueWQO PowerCliqueWQO.Sym PowerCliqueCoverage
open PowerCliqueLift (Parity step)
open PowerCliqueTrace (canonicalTrace)
open GapAllTen (endpoint)
open GapCanonical (Guarded odds)
open CanonicalHorizon
open BinaryDeletion (allowed)
open ChamberPrep (Wall Digits chamber)
open DeletedDiamond (Allow lookup)

theorem binary_digits (bs : Bits) : Digits (bs.map bit) := by
  induction bs with
  | nil => exact ⟨by simp,by simp⟩
  | cons b bs ih =>
    cases b <;> simp [Digits,Chambers.Digits,bit,ih.1,ih.2]

theorem closed_len (bs : Bits) : (closed bs).length = bs.length+2 := by
  simp [closed,binaryPrefix,Nat.add_assoc]

/-- A chosen path to a normal word or to an irreversible, separating wall.
Right activations and left conversions are bounded individually. -/
theorem binary_prefix (x : Nat) (hx : 0<x) (ban : Rule) (hq : ban∈rules) :
    ∃ qs w, DeletedDiamond.Path (allowed ban) (closed (encode x)) qs w ∧
      qs.length ≤ 88*((x.log2+2)*(x.log2+2)) ∧ growthCount qs ≤ x.log2+15 ∧
      ClockedYAH.spent qs ≤ x.log2+15 ∧ w.length ≤ 9*(x.log2+2) ∧
      (DeletedDiamond.Normal (allowed ban) w ∨ Wall (allowed ban) w) := by
  let k := x.log2+15
  let ps := chunk k x
  let rs := canonicalTrace ps x
  obtain ⟨h,lt,gt,last⟩ := BinaryDeletion.cutoff_bound x hx ban hq
  have full : Traced rs (closed (encode x)) (closed (encode (endpoint ps x))) := h
  have ct : ClockedYAH.spent rs ≤ k := by
    rw [(trace_metrics ps x).2]
    exact (chunk_spec k x hx).2.1
  have start : (closed (encode x)).length=x.log2+2 := by rw [closed_len,BinaryDeletion.bitlength]
  rcases BinaryDeletion.first_wall (allowed ban) full with good | bad
  · have one : endpoint ps x=1 := last good
    have sz := size_bound full
    rw [start] at sz
    refine ⟨rs,_,DeletedDiamond.of_traced full good,lt,gt,ct,?_,.inl ?_⟩
    · change growthCount rs ≤ k at gt
      dsimp [k] at gt
      omega
    · rw [one]; exact BinaryDeletion.lr_normal _
  · obtain ⟨qs,tail,pre,a,b,out,post,eq,path,ok,found,banned⟩ := bad
    let w := pre ++ a::b::post
    have ds := binary_digits (encode x)
    have chw : chamber ((encode x).map bit) = closed (encode x) := rfl
    obtain ⟨ws,shape,digits⟩ := ChamberPrep.traced_chamber ds (chw ▸ path)
    have separated := ChamberPrep.wall_of_chamber_context digits shape.symm found banned
    have wall : Wall (allowed ban) w := by dsimp only [w]; rw [shape]; exact separated
    have size := size_bound path
    rw [start] at size
    change growthCount rs ≤ k at gt
    change rs.length ≤ _ at lt
    rw [eq,growth_append] at gt
    rw [eq,ClockedYAH.spent_append] at ct
    rw [eq,List.length_append] at lt
    dsimp [k] at gt ct
    refine ⟨qs,w,DeletedDiamond.of_traced path ok,by omega,by omega,by omega,?_,.inr wall⟩
    dsimp only [w]
    omega

private theorem normal_length {allow : Allow} {w rs z}
    (n : DeletedDiamond.Normal allow w) (h : DeletedDiamond.Path allow w rs z) : rs.length = 0 := by
  cases h with
  | nil => rfl
  | cons s _ => exact False.elim (n _ _ s)

theorem binary_bound (x : Nat) (hx : 0<x) (ban : Rule) (hq : ban∈rules) {rs z}
    (h : DeletedDiamond.Path (allowed ban) (closed (encode x)) rs z) :
    rs.length ≤ 200*((x.log2+2)*(x.log2+2)) := by
  obtain ⟨qs,w,path,ql,_,_,size,finish⟩ := binary_prefix x hx ban hq
  let m := x.log2+2
  have after : ∀ {ss v}, DeletedDiamond.Path (allowed ban) w ss v → ss.length ≤ 90*(m*m) := by
    intro ss v later
    rcases finish with n | wall
    · rw [normal_length n later]; omega
    · have a := ChamberPrep.wall_length_bound wall later
      have n1 : w.length+1≤10*m := by dsimp [m]; omega
      have p := Nat.mul_le_mul size n1
      change _ ≤ (9*m)*(10*m) at p
      have e : 9*m*(10*m)=90*(m*m) := by grind
      rw [e] at p
      omega
  have b := DeletedDiamond.transport_bound path after h
  change qs.length ≤ 88*(m*m) at ql
  change _ ≤ 200*(m*m)
  omega

theorem chamber_bound (ban : Rule) (hq : ban∈rules) (ds : Word) (hd : Digits ds) {rs z}
    (h : DeletedDiamond.Path (allowed ban) (chamber ds) rs z) :
    rs.length ≤ 801*((chamber ds).length*((chamber ds).length+1)) := by
  obtain ⟨qs,ws,prep,noR,sz,_,done⟩ := ChamberPrep.prepare (allowed ban) ds hd
  let n := (chamber ds).length
  have lc := OneSidedCost.one_sided prep.traced.1 (.inr noR)
  have ws_size : (chamber ws).length ≤ 2*n := by
    dsimp [n,chamber]; simp only [List.length_cons,List.length_append]; omega
  have tail : ∀ {ss v}, DeletedDiamond.Path (allowed ban) (chamber ws) ss v →
      ss.length ≤ 800*(n*(n+1)) := by
    intro ss v next
    rcases done with ⟨bs,rfl⟩ | wall
    · have p : DeletedDiamond.Path (allowed ban) (closed (encode (value bs))) ss v := by
        rw [encode_value]; exact next
      have bound := binary_bound _ (value_positive bs) ban hq p
      have width : (value bs).log2+2 ≤ 2*n := by
        rw [← BinaryDeletion.bitlength,encode_value]
        simpa [chamber] using ws_size
      have sq := Nat.mul_le_mul width width
      have nSq := Nat.mul_le_mul_left n (by omega : n≤n+1)
      have norm : 2*n*(2*n)=4*(n*n) := by grind
      rw [norm] at sq
      omega
    · have b := ChamberPrep.wall_length_bound wall next
      have p := Nat.mul_le_mul ws_size (by omega : (chamber ws).length+1≤2*(n+1))
      have norm : 2*n*(2*(n+1))=4*(n*(n+1)) := by grind
      rw [norm] at p
      omega
  have bound := DeletedDiamond.transport_bound prep tail h
  change qs.length ≤ n*(n+1) at lc
  change _ ≤ 801*(n*(n+1))
  omega

/-- Each of the eleven single-deletion systems has quadratic derivation length
on arbitrary initial words, for arbitrary schedules and arbitrary terminal prefixes. -/
theorem all_words (ban : Rule) (hq : ban∈rules) {w rs z} (trace : Traced rs w z) (miss : ban∉rs) :
    rs.length ≤ 801*(w.length*(w.length+1)) := by
  apply Chambers.quadratic 801 (by decide)
    (fun ds hd _ _ path => chamber_bound ban hq ds hd path) (DeletedDiamond.of_traced trace ?_)
  intro r hr eq
  exact miss (eq ▸ hr)

end DeletionBound
