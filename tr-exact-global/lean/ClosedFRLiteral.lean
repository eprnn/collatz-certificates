import BinaryDeletion
import Extremal

namespace ClosedFRSimulation
open PowerCliqueWQO PowerCliqueWQO.Sym PowerCliqueCoverage

abbrev ban : Rule := ([f,R],[R])
abbrev allowed (r : Rule) : Prop := r ≠ ban
abbrev Path := DeletedDiamond.Path allowed
abbrev Normal := DeletedDiamond.Normal allowed

private theorem middle_allowed (b : Bool) (c : Carry) : allowed (internalRule b c) := by
  cases b <;> cases c <;> decide +kernel

private theorem left_allowed (c : Carry) : allowed (boundaryRule c) := by
  cases c <;> decide +kernel

private theorem sweep_allowed (w : Bits) (c : Carry) :
    ∀ q ∈ (sweep w c).trace, allowed q := by
  induction w generalizing c with
  | nil => simp [sweep]
  | cons b w ih =>
    simp only [sweep,List.mem_append,List.mem_singleton]
    intro q h
    rcases h with old | rfl
    · exact ih c q old
    · exact middle_allowed _ _

private theorem sweep_len (w : Bits) (c : Carry) : (sweep w c).trace.length = w.length := by
  induction w generalizing c with
  | nil => rfl
  | cons b w ih => simp [sweep,ih]

/-- Sweeping one ternary digit through a binary prefix costs exactly its bit length,
including the implicit leading one represented by L. -/
theorem one_conversion (n : Nat) (hn : 0<n) (c : Carry) :
    ∃ qs, qs.length=ClosedFR.width n ∧
      Path (binaryPrefix (encode n) ++ [c.sym]) qs (binaryPrefix (encode (3*n+c.val))) := by
  let w := encode n
  let s := sweep w c
  have body : Traced s.trace (binaryPrefix w ++ [c.sym]) ([L,s.carry.sym] ++ s.output.map bit) := by
    simpa [binaryPrefix,s,List.append_assoc] using (sweep_traced w c).inContext [L] []
  have num : value (s.carry.head ++ s.output) = 3*n+c.val := by
    have hh : valueFrom 1 s.carry.head = 3+s.carry.val := by cases s.carry <;> rfl
    rw [value,valueFrom_append,hh]
    have eq := sweep_value w c 1
    change 3*value (encode n)+c.val = _ at eq
    rw [value_encode _ hn] at eq
    exact eq.symm
  have complete := Traced.snoc [] (s.output.map bit) body (boundaryRule_mem s.carry)
  refine ⟨s.trace++[boundaryRule s.carry],?_,DeletedDiamond.of_traced ?_ ?_⟩
  · simp [s,w,sweep_len,BinaryDeletion.bitlength,ClosedFR.width]
  · rw [←num,encode_value]
    simpa [boundaryRule,binaryPrefix,List.map_append,List.append_assoc] using complete
  · intro q h
    rcases List.mem_append.mp h with old | last
    · exact sweep_allowed w c q old
    · rw [List.mem_singleton.mp last]
      exact left_allowed _

theorem append_bit (n : Nat) (hn : 0<n) (b : Bool) :
    encode (2*n+b.toNat) = encode n ++ [b] := by
  have h := encode_value (encode n ++ [b])
  rw [value_snoc,value_encode n hn] at h; exact h

private theorem split_encode (n : Nat) (hn : 1<n) (b : Bool) (p : n%2=b.toNat) :
    encode n = encode (n/2) ++ [b] := by
  have h := append_bit (n/2) (by omega) b
  rw [show 2*(n/2)+b.toNat=n by omega] at h
  exact h

theorem odd_update (n : Nat) (hn : 1<n) (ho : n%2=1) :
    ∃ qs, qs.length=ClosedFR.width n ∧ Path (closed (encode n)) qs
      (closed (encode ((3*n+1)/2))) := by
  let v := n/2
  obtain ⟨qs,len,p⟩ := one_conversion v (by dsimp [v]; omega) .two
  have split := split_encode n hn true ho
  have activation : DeletedDiamond.Step allowed (closed (encode n)) ([t,R],[d2,R])
      ((binaryPrefix (encode v) ++ [d2]) ++ [R]) := by
    rw [split]
    have st : DeletedDiamond.Step allowed [t,R] ([t,R],[d2,R]) [d2,R] := .here rfl (by decide)
    simpa [v,closed,binaryPrefix,List.map_append,bit,List.append_assoc] using st.prefix (binaryPrefix (encode v))
  refine ⟨([t,R],[d2,R])::qs,?_,.cons activation ?_⟩
  · have x := congrArg List.length split
    simp only [List.length_append,List.length_singleton,BinaryDeletion.bitlength] at x
    simp only [List.length_cons,len,ClosedFR.width,v]; omega
  · have eq : 3*v+Carry.two.val=(3*n+1)/2 := by change 3*(n/2)+2=_; omega
    rw [eq] at p
    exact p.suffix [R]

private theorem prefix_inert {a b : Sym} {w : Word} (h : DeletedDiamond.lookup a b=none)
    (tail : Normal (b::w)) : Normal (a::b::w) := by
  intro r y st
  cases st with
  | here look _ => rw [h] at look; contradiction
  | there _ st => exact tail _ _ st

private theorem normal_fR : Normal [f,R] := by
  intro r y st
  cases st with
  | here look ok => cases look; exact ok rfl
  | there _ st => cases st with | there _ emp => cases emp

private theorem prefix_even (bs : Bits) (a : Sym) : Normal (a :: (bs.map bit ++ [f,R])) := by
  induction bs generalizing a with
  | nil => exact prefix_inert (by cases a <;> rfl) normal_fR
  | cons b bs ih =>
    apply prefix_inert (by cases a <;> cases b <;> rfl)
    exact ih _

theorem stop_normal (n : Nat) (hn : 0<n) (stop : n≤1 ∨ n%2=0) : Normal (closed (encode n)) := by
  by_cases one : n=1
  · subst n; exact BinaryDeletion.lr_normal _
  · have even : n%2=0 := by omega
    rw [split_encode n (by omega) false even]
    simpa [closed,binaryPrefix,bit,List.map_append,List.append_assoc] using prefix_even (encode (n/2)) L

theorem odd_normalizes {n c : Nat} (hc : ClosedFR.OddCost n c) (hn : 0<n) :
    ∃ qs z, qs.length=c ∧ Path (closed (encode n)) qs z ∧ Normal z := by
  induction hc with
  | stop stop => exact ⟨[],_,rfl,.nil _,stop_normal _ hn stop⟩
  | step big odd rest ih =>
    obtain ⟨ps,plen,step⟩ := odd_update _ big odd
    obtain ⟨qs,z,qlen,path,norm⟩ := ih (by omega)
    exact ⟨ps++qs,z,by simp [plen,qlen],step.trans path,norm⟩

end ClosedFRSimulation
