import GapArithmetic
import GapExact
import PowerCliqueTrace

namespace GapCanonical
open PowerCliqueWQO PowerCliqueWQO.Sym PowerCliqueCoverage
open PowerCliqueLift (Parity step)
open PowerCliqueTrace (canonicalTrace)

def literal : Nat → Rule
  | 0 => internalRule false .zero
  | 1 => internalRule false .one
  | 2 => internalRule false .two
  | 3 => internalRule true .zero
  | 4 => internalRule true .one
  | 5 => internalRule true .two
  | 6 => boundaryRule .zero
  | 7 => boundaryRule .one
  | _ => boundaryRule .two

private theorem id_internal (b : Bool) (c : Carry) :
    literal (3 * Gap.digit b + c.val) = internalRule b c := by cases b <;> cases c <;> rfl

private theorem id_boundary (c : Carry) :
    literal (6+c.val) = boundaryRule c := by cases c <;> rfl

private theorem val_push (b : Bool) (c : Carry) :
    (3 * Gap.digit b + c.val) / 2 = (push b c).1.val := by cases b <;> cases c <;> rfl

private theorem raw_cons (r c : Nat) (b : Bool) (w : Gap.Word) (ne : w ≠ []) :
    Gap.raw r c (b::w) =
      if 3 * Gap.digit b + c = r then none
      else (Gap.raw r ((3*Gap.digit b+c)/2) w).map (Gap.oddBit (3*Gap.digit b+c) :: ·) := by
  cases w with
  | nil => exact False.elim (ne rfl)
  | cons d t => rfl

private theorem raw_exists (r : Nat) (u : Bits) (c : Carry)
    (hi : literal r ∉ (sweep u.reverse c).trace)
    (hb : literal r ≠ boundaryRule (sweep u.reverse c).carry) :
    ∃ ys, Gap.raw r c.val (u ++ [true]) = some ys := by
  induction u generalizing c with
  | nil =>
    have hh : 6+c.val ≠ r := fun e => hb (e ▸ id_boundary c)
    exact ⟨Gap.high c.val, by simp [Gap.raw, hh]⟩
  | cons b u ih =>
    simp only [List.reverse_cons, sweep_append, sweep, List.nil_append,
      List.singleton_append, List.mem_cons, not_or] at hi hb
    have hne : 3 * Gap.digit b + c.val ≠ r := by
      intro e
      exact hi.1 (e ▸ id_internal b c)
    obtain ⟨out, eq⟩ := ih (push b c).1 hi.2 hb
    rw [List.cons_append, raw_cons _ _ _ _ (by simp), ite_eq_right hne, val_push, eq]
    exact ⟨_, rfl⟩

private theorem bits_encode (n : Nat) (hn : 0 < n) :
    Gap.bits n = (encode n).reverse ++ [true] := by
  by_cases large : 2 ≤ n
  · have ih := bits_encode (n/2) (by omega)
    rw [encode, ite_eq_left large, Gap.bits]
    simp [Gap.oddBit, show n ≠ 0 by omega, ih]
  · have eq : n=1 := by omega
    subst n
    decide +kernel
termination_by n
decreasing_by omega

theorem raw_exists_of_absent (r n : Nat) (hn : 1 < n)
    (absent : literal r ∉ oddTrace (encode (n/2))) :
    ∃ ys, Gap.raw r 2 (Gap.bits (n/2)) = some ys := by
  let w := encode (n/2)
  have he : Gap.bits (n/2) = w.reverse ++ [true] := bits_encode _ (by omega)
  rw [he]
  simp [oddTrace] at absent
  have hi : literal r ∉ (sweep w .two).trace := absent.2.1
  have hb : literal r ≠ boundaryRule (sweep w .two).carry := absent.2.2
  simpa only [Carry.val] using raw_exists r w.reverse .two (by simpa using hi) (by simpa using hb)

/-- A finite shortcut itinerary, stopped on first reaching one. A terminal one
is allowed; every source in the itinerary must be greater than one. -/
def Guarded : List Parity → Nat → Prop
  | [], _ => True
  | p :: ps, x => 1 < x ∧ x%2 = (if p = .odd then 1 else 0) ∧ Guarded ps (step x)

def odds : List Parity → Nat
  | [] => 0
  | .even :: ps => odds ps
  | .odd :: ps => odds ps + 1

theorem absent_implies_avoid (r : Nat) (ps : List Parity) (x : Nat) (guarded : Guarded ps x)
    (miss : literal r ∉ canonicalTrace ps x) :
    Gap.avoids r (odds ps) (Gap.strip (Gap.bits x)) = true := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨large, parity, tail⟩ := guarded
    have right : literal r ∉ canonicalTrace ps (step x) :=
      fun hit => miss (List.mem_append_right _ hit)
    have rest := ih (step x) tail right
    cases p with
    | even =>
      have he : x % 2 = 0 := parity
      have ex : 2*(x/2) = x := by omega
      have strip := GapArithmetic.strip_bits_even (x/2)
      rw [ex] at strip
      simpa only [odds, strip, step, he, ite_true] using rest
    | odd =>
      have ho : x % 2 = 1 := parity
      have ex : 2*(x/2)+1 = x := by omega
      have strip := GapArithmetic.strip_bits_odd (x/2)
      rw [ex] at strip
      have absent : literal r ∉ oddTrace (encode (x/2)) :=
        fun hit => miss (List.mem_append_left _ hit)
      obtain ⟨ys,hy⟩ := raw_exists_of_absent r x large absent
      have num := GapArithmetic.raw_some_bits r 2 (x/2) ys hy
      have st : step x = 3*(x/2)+2 := by simp [step,ho]; omega
      rw [odds, strip]
      simp only [Gap.avoids, Gap.next, hy, Option.map_some, Option.getD_some, num]
      rwa [st] at rest

theorem missing_rule_bound (r : Nat) (hr : r < 9) (ps : List Parity) (x : Nat)
    (guarded : Guarded ps x) (miss : literal r ∉ canonicalTrace ps x) :
    odds ps ≤ Gap.bound r := by
  have full := absent_implies_avoid r ps x guarded miss
  apply Classical.byContradiction
  intro g
  have part := Gap.prefix_of_avoids r (by omega : Gap.bound r + 1 ≤ odds ps)
      (Gap.strip (Gap.bits x)) full
  rw [Gap.upper r hr] at part
  contradiction

theorem eight_odd_steps_cover (ps : List Parity) (x : Nat)
    (guarded : Guarded ps x) (many : 8 ≤ odds ps) :
    ∀ r < 9, literal r ∈ canonicalTrace ps x := by
  intro r hr
  apply Classical.byContradiction
  intro miss
  have bound := missing_rule_bound r hr ps x guarded miss
  have finite : ∀ i : Fin 9, Gap.bound i < 8 := by decide +kernel
  have small : Gap.bound r < 8 := finite ⟨r, hr⟩
  omega

end GapCanonical
