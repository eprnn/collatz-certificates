import ClosedFRWords
import Chambers

namespace TRGlobal
open PowerCliqueWQO PowerCliqueWQO.Sym PowerCliqueCoverage
open ClosedFRSimulation (render decode closeWord)
abbrev ban : Rule := ([t,R],[d2,R])
abbrev allowed (r : Rule) : Prop := r ≠ ban
abbrev Path := DeletedDiamond.Path allowed
abbrev Normal := DeletedDiamond.Normal allowed

private theorem marker_rhs (q : Rule) (official : q∈rules) (m : Sym) (hm : m=L ∨ m=R) :
    m∈q.2 → m∈q.1 := by
  rcases hm with rfl|rfl <;>
    simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at official <;>
    rcases official with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem no_marker {w z rs} (h : Traced rs w z) (m : Sym) (hm : m=L ∨ m=R) (no : m∉w) :
    (∀ q∈rs, m∉q.1) ∧ m∉z := by
  induction h with
  | nil => exact ⟨by simp,no⟩
  | @snoc rs x pre post lhs rhs h valid ih =>
    obtain ⟨prior,missing⟩ := ih no
    simp only [List.mem_append,not_or] at missing
    have right : m∉rhs := fun hx => missing.1.2 (marker_rhs _ valid _ hm hx)
    exact ⟨fun q hq => by
      rcases List.mem_append.mp hq with mem|last
      · exact prior q mem
      · rw [List.mem_singleton.mp last]; exact missing.1.2,
      by simp [missing.1.1,right,missing.2]⟩

theorem convert (ds : List ClosedFR.Digit) :
    ∃ qs, qs.length=ClosedFR.prep ds ∧
       Path (L::render ds) qs (binaryPrefix (encode (ClosedFR.value ds))) := by
  obtain ⟨qs,len,p⟩ := ClosedFRSimulation.prepare ds
  have noR : R ∉ L::render ds := by simp [((ClosedFRSimulation.render_clean ds).2)]
  have cut := (no_marker p.traced.1 R (.inr rfl) noR).1
  refine ⟨qs,len,DeletedDiamond.of_traced p.traced.1 ?_⟩
  intro q h eq
  subst q; exact cut _ h (by decide)

private theorem add_inert {a b : Sym} {w : Word} (h : DeletedDiamond.lookup a b=none)
    (tail : Normal (b::w)) : Normal (a::b::w) := by
  intro r y st
  cases st with
  | here look _ => rw [h] at look; contradiction
  | there _ st => exact tail _ _ st

theorem bits_inert (bs : Bits) (a : Sym) : Normal (a::bs.map bit) := by
  induction bs generalizing a with
  | nil => intro r y st; cases st with | there _ e => cases e
  | cons b bs ih =>
    exact add_inert (by cases a <;> cases b <;> rfl) (ih _)

private theorem blocked_tR : Normal [t,R] := by
  intro r y st
  cases st with
  | here look ok => cases look; exact ok rfl
  | there _ st => cases st with | there _ emp => cases emp

private theorem odd_inert (bs : Bits) (a : Sym) : Normal (a :: (bs.map bit ++ [t,R])) := by
  induction bs generalizing a with
  | nil => exact add_inert (by cases a <;> rfl) blocked_tR
  | cons b bs ih => exact add_inert (by cases a <;> cases b <;> rfl) (ih _)

def trailingZeros (bs : Bits) : Nat := (bs.reverse.takeWhile (fun b => !b)).length

/-- Strip trailing binary zeroes by fR. The result at 1 or at an odd numeral is normal. -/
theorem binary_exact (bs : Bits) : ∃ cs z, cs.length=trailingZeros bs ∧ Path (closed bs) cs z ∧ Normal z := by
  rcases List.eq_nil_or_concat bs with rfl | ⟨w,b,eq⟩
  · have norm : Normal [L,R] := add_inert rfl (by intro r y st; cases st with | there _ e => cases e)
    exact ⟨[],_,by decide,.nil _,norm⟩
  · rw [List.concat_eq_append] at eq
    subst bs
    cases b with
    | true =>
      have norm : Normal (closed (w++[true])) := by
        simpa [closed,binaryPrefix,bit,List.append_assoc] using odd_inert w L
      exact ⟨[],_,by simp [trailingZeros],.nil _,norm⟩
    | false =>
      obtain ⟨cs,z,len,path,norm⟩ := binary_exact w
      have st : DeletedDiamond.Step allowed [f,R] ([f,R],[R]) [R] := .here rfl (by decide)
      have use : DeletedDiamond.Step allowed (closed (w++[false])) ([f,R],[R]) (closed w) := by
        simpa [closed,binaryPrefix,bit,List.append_assoc] using st.prefix (binaryPrefix w)
      exact ⟨_::cs,z,by simp [trailingZeros,List.reverse_append] at len ⊢; omega,.cons use path,norm⟩
termination_by bs.length
decreasing_by all_goals simp_all

theorem binary_tail (bs : Bits) : ∃ cs z, cs.length≤bs.length ∧ Path (closed bs) cs z ∧ Normal z := by
  obtain ⟨cs,z,len,p,norm⟩ := binary_exact bs
  refine ⟨cs,z,?_,p,norm⟩
  rw [len]
  simpa only [trailingZeros,List.length_reverse] using (List.takeWhile_prefix (l:=bs.reverse) (fun b => !b)).length_le

abbrev Peak (m : Nat) := 2*3^m-1
def term (m : Nat) := ClosedFR.width (Peak m)
def U : Nat → Nat
  | 0 => 0
  | m+1 => U m + term m

theorem prep_le (ds : List ClosedFR.Digit) : ClosedFR.prep ds≤U ds.length := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    have ub := (ClosedFR.value_bounds ds).2
    have width := ClosedFR.width_mono (show ClosedFR.value ds≤Peak ds.length by dsimp [Peak]; omega)
    cases d <;> simp only [ClosedFR.prep,List.length_cons,U,term] <;> omega

theorem left_exact (ds : List ClosedFR.Digit) :
    (∃ qs z, qs.length=ClosedFR.prep ds ∧ Path (L::render ds) qs z ∧ Normal z) ∧
    ∀ qs z, Path (L::render ds) qs z → qs.length≤ClosedFR.prep ds := by
  obtain ⟨qs,len,p⟩ := convert ds
  have norm := bits_inert (encode (ClosedFR.value ds)) L
  exact ⟨⟨_,_,len,p,norm⟩,fun _ _ q => len ▸ DeletedDiamond.prefix_length p norm q⟩

theorem closed_strict (ds : List ClosedFR.Digit) {qs z}
    (p : Path (closeWord (render ds)) qs z) : qs.length < U (ds.length+1) := by
  obtain ⟨prep,len,q⟩ := convert ds
  obtain ⟨tail,dst,cover,pp,normal⟩ := binary_tail (encode (ClosedFR.value ds))
  have b := DeletedDiamond.prefix_length ((q.suffix [R]).trans pp) normal p
  have m := prep_le ds
  have val := (ClosedFR.value_bounds ds).2
  have w := ClosedFR.width_mono (show ClosedFR.value ds ≤ Peak ds.length by dsimp [Peak]; omega)
  rw [BinaryDeletion.bitlength] at cover
  simp only [List.length_append,len] at b
  simp only [U,term,ClosedFR.width] at w ⊢
  omega

def twos (n : Nat) := List.replicate n (ClosedFR.Digit.ter 2)
theorem two_values (m : Nat) : ClosedFR.value (twos m)=Peak m ∧ ClosedFR.prep (twos m)=U m := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    have unfoldTwos : twos (m+1)=.ter 2::twos m := List.replicate_succ
    rw [unfoldTwos]
    simp only [ClosedFR.value,ClosedFR.prep,ih.1,ih.2,U,term]

    have three : 0<3^m := Nat.pow_pos (by decide)
    simp only [Peak,Nat.pow_succ]
    constructor <;> omega

end TRGlobal
