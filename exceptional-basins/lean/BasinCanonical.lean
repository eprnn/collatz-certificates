import BasinMachines
import GapCanonical

namespace GapBasin
open GapArithmetic GapCanonical
open PowerCliqueWQO PowerCliqueWQO.Sym PowerCliqueCoverage
open PowerCliqueLift (Parity step)
open PowerCliqueTrace (canonicalTrace)

private theorem bits_encode (n : Nat) (hn : 0 < n) :
    Gap.bits n = (encode n).reverse ++ [true] := by
  by_cases large : 2 ≤ n
  · have ih := bits_encode (n/2) (by omega)
    rw [encode, ite_eq_left large, Gap.bits]
    simp [Gap.oddBit, show n ≠ 0 by omega, ih]
  · have en : n=1 := by omega
    subst n
    decide +kernel
termination_by n
decreasing_by omega

private theorem raw_cons (r c : Nat) (b : Bool) (w : Gap.Word) (ne : w ≠ []) :
    Gap.raw r c (b::w) =
      if 3 * Gap.digit b + c = r then none
      else (Gap.raw r ((3*Gap.digit b+c)/2) w).map (Gap.oddBit (3*Gap.digit b+c) :: ·) := by
  cases w with
  | nil => exact False.elim (ne rfl)
  | cons d t => rfl

private theorem internal_id (b : Bool) (c : Carry) : ∀ r : Fin 9,
    literal r = internalRule b c ↔ 3*Gap.digit b+c.val = r := by
  cases b <;> cases c <;> decide +kernel

private theorem boundary_id (c : Carry) : ∀ r : Fin 9,
    literal r = boundaryRule c ↔ 6+c.val = r := by
  cases c <;> decide +kernel

private theorem boundaryT : ∀ r : Fin 9, literal r ≠ ([t,R],[Sym.d2,R]) := by decide +kernel
private theorem boundaryF : ∀ r : Fin 9, literal r ≠ ([f,R],[R]) := by decide +kernel

private theorem carry_eq (b : Bool) (c : Carry) :
    (3*Gap.digit b+c.val)/2 = (push b c).1.val := by cases b <;> cases c <;> rfl

private theorem raw_sound (r : Fin 9) (u : Bits) (c : Carry) (ys : Gap.Word)
    (h : Gap.raw r c.val (u ++ [true]) = some ys) :
    literal r ∉ (sweep u.reverse c).trace ∧ literal r ≠ boundaryRule (sweep u.reverse c).carry := by
  induction u generalizing c ys with
  | nil =>
    have ne : 6+c.val ≠ r := by
      intro eq
      simp [Gap.raw,eq] at h
    exact ⟨by simp [sweep], fun eq => ne ((boundary_id c r).mp eq)⟩
  | cons b u ih =>
    rw [List.cons_append, raw_cons _ _ _ _ (by simp)] at h
    split at h
    · contradiction
    · rename_i hn
      rw [carry_eq] at h
      cases sh : Gap.raw r (push b c).1.val (u++[true]) with
      | none => simp [sh] at h
      | some v =>
        obtain ⟨a,bnd⟩ := ih _ v sh
        simp only [List.reverse_cons, sweep_append, sweep, List.nil_append,
          List.singleton_append,List.mem_cons,not_or]
        exact ⟨⟨fun eq => hn ((internal_id b c r).mp eq), a⟩,bnd⟩

theorem raw_iff_absent (r : Fin 9) (n : Nat) (hn : 1<n) :
    (∃ ys, Gap.raw r 2 (Gap.bits (n/2)) = some ys) ↔ literal r ∉ oddTrace (encode (n/2)) := by
  constructor
  · rintro ⟨v,hv⟩
    rw [bits_encode (n/2) (by omega)] at hv
    have h := raw_sound r (encode (n/2)).reverse .two v hv
    simp only [List.reverse_reverse] at h
    simpa [oddTrace, boundaryT r] using h
  · exact raw_exists_of_absent _ _ hn

def Omitted (r : Fin 9) (n : Nat) :=
  ∀ ps, Guarded ps n → literal r ∉ canonicalTrace ps n

private def singleTrace : Parity → Nat → List Rule
  | .even, _ => [([f,R],[R])]
  | .odd, n => oddTrace (encode (n/2))

private theorem trace_cons (p : Parity) (ps : List Parity) (n : Nat) :
    canonicalTrace (p::ps) n = singleTrace p n ++ canonicalTrace ps (step n) := by cases p <;> rfl

private theorem omitted_step (r : Fin 9) (n : Nat) (hn : 1<n) (p : Parity)
    (hp : n%2 = if p=.odd then 1 else 0) :
    Omitted r n ↔ literal r ∉ singleTrace p n ∧ Omitted r (step n) := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · have f := h [p] ⟨hn,hp,True.intro⟩
      rw [trace_cons] at f
      exact fun hit => f (List.mem_append_left _ hit)
    · intro ps g hit
      exact h (p::ps) ⟨hn,hp,g⟩ (by rw [trace_cons]; exact List.mem_append_right _ hit)
  · rintro ⟨a,b⟩ ps g
    cases ps with
    | nil => simp [canonicalTrace]
    | cons j rest =>
      obtain ⟨_,hj,gr⟩ := g
      have eq : j=p := by cases j <;> cases p <;> simp_all
      subst j
      rw [trace_cons,List.mem_append]
      exact fun h => h.elim a (b _ gr)

theorem odd_reduction (r : Fin 9) (n : Nat) (hn : 0<n) :
    Omitted r n ↔ Omitted r (oddPart n) := by
  by_cases ho : n%2=1
  · rw [oddPart_of_odd n ho]
  · have e : n=2*(n/2) := by omega
    have ih := odd_reduction r (n/2) (by omega)
    have st : step n = n/2 := by simp [step, show n%2=0 by omega]
    have od : oddPart n = oddPart (n/2) := by conv => lhs; rw [e,oddPart_even]
    rw [omitted_step r n (by omega) .even (by simp; omega), st, od]
    simpa [singleTrace, boundaryF r] using ih
termination_by n
decreasing_by omega

private theorem omit_one (r : Fin 9) : Omitted r 1 := by
  intro ps g
  cases ps with
  | nil => simp [canonicalTrace]
  | cons p ps => exact False.elim ((by decide : ¬1<1) g.1)

private theorem omit_odd (r : Fin 9) (n : Nat) (hn : 1<n) (ho : n%2=1) :
    Omitted r n ↔ (∃ v, Gap.next r (Gap.bits (n/2)) = some v) ∧ Omitted r (oddSuccessor n) := by
  have st : step n = (3*n+1)/2 := by simp [step,ho]
  rw [omitted_step r n hn .odd (by simpa using ho),st,
    odd_reduction r ((3*n+1)/2) (by omega)]
  change (_ ∧ _) ↔ (_ ∧ _)
  apply and_congr_left
  intro _
  unfold singleTrace
  rw [← raw_iff_absent r n hn]
  cases h : Gap.raw r 2 (Gap.bits (n/2)) <;> simp [Gap.next,h]

private theorem omitted_progress (r : Fin 9) (k n : Nat) (ho : n%2=1) (h : Omitted r n) :
    Stops r (Gap.bits (n/2)) ∨ Gap.avoids r k (Gap.bits (n/2)) = true := by
  induction k generalizing n with
  | zero => exact Or.inr rfl
  | succ k ih =>
    by_cases one : n=1
    · subst n
      exact Or.inl (by change Stops r (Gap.bits 0); rw [bits_zero]; exact .one)
    obtain ⟨⟨v,hv⟩,nextO⟩ := (omit_odd r n (by omega) ho).mp h
    have eq := next_odd_successor r n ho v hv
    subst v
    rcases ih (oddSuccessor n) (oddSuccessor_is_odd n (by omega)) nextO with halt | more
    · exact Or.inl (.step hv halt)
    · exact Or.inr (by simpa only [Gap.avoids,hv,Option.map_some,Option.getD_some] using more)

private theorem omitted_of_stops (r : Fin 9) (w : Gap.Word) (h : Stops r w) :
    ∀ n : Nat, n%2=1 → w = Gap.bits (n/2) → Omitted r n := by
  induction h with
  | one =>
    intro n ho h
    by_cases one : n=1
    · subst n; exact omit_one _
    · have eq := bits_step (n/2) (by omega)
      rw [← h] at eq
      contradiction
  | @step w v hv _ ih =>
    intro n ho eq
    subst w
    have large : 1<n := by
      by_cases one : n=1
      · subst n; rw [one_has_no_next] at hv; contradiction
      · omega
    apply (omit_odd r n large ho).mpr
    exact ⟨⟨v,hv⟩, ih _ (oddSuccessor_is_odd n (by omega)) (next_odd_successor r n ho _ hv)⟩

theorem omitted_iff_stops (r : Fin 9) (n : Nat) (hn : 0<n) :
    Omitted r n ↔ Stops r (Gap.strip (Gap.bits n)) := by
  rw [odd_reduction r n hn,strip_bits]
  have ho := oddPart_is_odd n hn
  constructor
  · intro h
    rcases omitted_progress r (Gap.bound r+1) _ ho h with st | more
    · exact st
    · rw [Gap.upper r r.isLt] at more; contradiction
  · intro h
    exact omitted_of_stops _ _ h _ ho rfl

/-- Absence anywhere on the entire guarded canonical trajectory, including a
hypothetical infinite trajectory, is equivalent to omission of t0 or L0. -/
theorem whole_trajectory (n : Nat) (hn : 0<n) :
    (∃ r : Fin 9, Omitted r n) ↔ Omitted 3 n ∨ Omitted 6 n := by
  simp only [omitted_iff_stops _ _ hn]
  exact two_rules _

/-- Odd-to-odd iterates. Evaluation starts at the positive odd part. -/
def afterOdds : Nat → Nat → Nat
  | 0, n => n
  | k+1, n => afterOdds k (oddSuccessor n)

private theorem depth_or_prefix (r : Fin 9) (k n : Nat)
    (ho : n%2=1) (h : Omitted r n) :
    (∃ i, i<k ∧ afterOdds i n=1) ∨ Gap.avoids r k (Gap.bits (n/2))=true := by
  induction k generalizing n with
  | zero => exact Or.inr rfl
  | succ k ih =>
    by_cases one : n=1
    · exact Or.inl ⟨0,by omega,one⟩
    obtain ⟨⟨v,hv⟩,nextO⟩ := (omit_odd r n (by omega) ho).mp h
    have eq := next_odd_successor r n ho v hv
    subst v
    rcases ih (oddSuccessor n) (oddSuccessor_is_odd n (by omega)) nextO with halt | more
    · obtain ⟨i,hi,hit⟩ := halt
      exact Or.inl ⟨i+1,by omega,hit⟩
    · exact Or.inr (by simpa only [Gap.avoids,hv,Option.map_some,Option.getD_some] using more)

theorem omitted_depth (r : Fin 9) (n : Nat) (hn : 0<n) (h : Omitted r n) :
    ∃ i, i ≤ Gap.bound r ∧ afterOdds i (oddPart n)=1 := by
  have ho := oddPart_is_odd n hn
  have om := (odd_reduction r n hn).mp h
  rcases depth_or_prefix r (Gap.bound r+1) _ ho om with ⟨i,hi,hit⟩ | more
  · exact ⟨i,by omega,hit⟩
  · rw [Gap.upper r r.isLt] at more; contradiction

theorem exceptional_depth (n : Nat) (hn : 0<n) (h : ∃ r : Fin 9, Omitted r n) :
    ∃ i, i ≤ 6 ∧ afterOdds i (oddPart n)=1 := by
  rcases (whole_trajectory n hn).mp h with t | l
  · obtain ⟨i,hi,hit⟩ := omitted_depth 3 n hn t
    rw [show Gap.bound (3:Fin 9)=6 by decide +kernel] at hi
    exact ⟨i,hi,hit⟩
  · obtain ⟨i,hi,hit⟩ := omitted_depth 6 n hn l
    rw [show Gap.bound (6:Fin 9)=2 by decide +kernel] at hi
    exact ⟨i,by omega,hit⟩

/-- The source 9 attains the bound of six odd steps. -/
theorem six_sharp : Omitted 3 9 ∧ afterOdds 6 9=1 ∧ ∀ i : Fin 6, afterOdds i 9≠1 := by
  refine ⟨?_,by decide +kernel,by decide +kernel⟩
  rw [omitted_iff_stops _ 9 (by decide), ← flag_stops (3 : Fin 9)]
  decide +kernel

end GapBasin
