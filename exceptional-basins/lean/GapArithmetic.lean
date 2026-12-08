import GapCore

namespace GapArithmetic
open Gap

/-- The odd factor after removing every power of two, with zero mapped to zero. -/
def oddPart (n : Nat) : Nat :=
  if n = 0 then 0 else if n % 2 = 1 then n else oddPart (n / 2)
termination_by n
decreasing_by omega

theorem bits_zero : bits 0 = [] := by rw [bits]; simp

theorem bits_double {n : Nat} (hn : 0 < n) :
    bits (2*n) = false :: bits n := by
  rw [bits]; simp [oddBit, show 2*n ≠ 0 by omega, show 2*n % 2 = 0 by omega,
    show 2*n / 2 = n by omega]

theorem bits_double_add_one (n : Nat) : bits (2*n+1) = true :: bits n := by
  rw [bits]; simp [oddBit, show (2*n+1) % 2 = 1 by omega,
    show (2*n+1) / 2 = n by omega]

theorem strip_bits_even (n : Nat) : strip (bits (2*n)) = strip (bits n) := by
  cases n with
  | zero => rfl
  | succ n => rw [bits_double (Nat.zero_lt_succ n)]; rfl

theorem strip_bits_odd (n : Nat) : strip (bits (2*n+1)) = bits n := by
  rw [bits_double_add_one]; rfl

theorem oddPart_even (n : Nat) : oddPart (2*n) = oddPart n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [oddPart]
    simp [show 2*(n+1) ≠ 0 by omega, show 2*(n+1)/2=n+1 by omega]

theorem oddPart_of_odd (n : Nat) (hn : n % 2 = 1) : oddPart n = n := by
  rw [oddPart]; simp [hn, show n ≠ 0 by omega]

theorem strip_bits (n : Nat) : strip (bits n) = bits (oddPart n / 2) := by
  by_cases hz : n = 0
  · subst n
    rw [oddPart, bits_zero]
    simp [strip, bits_zero]
  by_cases ho : n % 2 = 1
  · have eq : n = 2*(n/2)+1 := by omega
    rw [oddPart_of_odd n ho]
    exact (congrArg (fun k => strip (bits k)) eq).trans (strip_bits_odd _)
  · have eq : n = 2*(n/2) := by omega
    have ih := strip_bits (n/2)
    calc
      strip (bits n) = strip (bits (2*(n/2))) := congrArg (fun k => strip (bits k)) eq
      _ = strip (bits (n/2)) := strip_bits_even _
      _ = bits (oddPart (n/2)/2) := ih
      _ = bits (oddPart n/2) := congrArg (fun k => bits (k/2))
        ((oddPart_even _).symm.trans (congrArg oddPart eq.symm))
termination_by n
decreasing_by omega

theorem oddPart_is_odd (n : Nat) (hn : 0 < n) : oddPart n % 2 = 1 := by
  by_cases ho : n % 2 = 1
  · rwa [oddPart_of_odd n ho]
  · have eq : n = 2*(n/2) := by omega
    have ih := oddPart_is_odd (n/2) (by omega)
    rw [← oddPart_even (n/2), ← eq] at ih
    exact ih
termination_by n
decreasing_by omega

theorem oddPart_pos (n : Nat) (hn : 0 < n) : 0 < oddPart n := by
  have := oddPart_is_odd n hn
  omega

theorem odd_rule_output (n : Nat) (hn : n % 2 = 1) : 3*(n/2)+2 = (3*n+1)/2 := by omega

def oddSuccessor (n : Nat) : Nat := oddPart ((3*n+1)/2)

theorem strip_odd_rule_output (n : Nat) (hn : n % 2 = 1) :
    strip (bits (3*(n/2)+2)) = bits (oddSuccessor n / 2) := by
  rw [odd_rule_output n hn,strip_bits]
  rfl

theorem bits_step (n : Nat) (hn : 0 < n) :
    bits n = oddBit n :: bits (n/2) := by
  rw [bits]
  simp [Nat.ne_of_gt hn]

theorem digit_oddBit (n : Nat) : digit (oddBit n) = n%2 := by
  by_cases ho : n%2 = 1
  · simp [oddBit, digit, ho]
  · have he : n%2 = 0 := by omega
    simp [oddBit, digit, he]

/-- Every accepting digit sweep computes the same arithmetic output.
The rule parameter determines only whether the sweep rejects. -/
theorem raw_some_bits (r c n : Nat) (v : Word)
    (accepted : raw r c (bits n) = some v) : v = bits (3*n+c) := by
  by_cases zero : n = 0
  · subst n
    simp [bits_zero, raw] at accepted
  by_cases one : n = 1
  · subst n
    have h1 : bits 1 = [true] := (bits_double_add_one 0).trans (by rw [bits_zero])
    rw [h1] at accepted
    simp only [raw] at accepted
    split at accepted
    · simpa [high] using (Option.some.inj accepted).symm
    · contradiction
  have hn : 0 < n/2 := by omega
  cases tailEq : bits (n/2) with
  | nil =>
    have impossible := bits_step (n/2) hn
    rw [tailEq] at impossible
    contradiction
  | cons b tail =>
    let z := 3 * digit (oddBit n) + c
    rw [bits_step n (by omega),tailEq] at accepted
    change (if z = r then none else (raw r (z/2) (b::tail)).map (oddBit z :: ·)) = some v at accepted
    split at accepted
    · contradiction
    · cases he : raw r (z/2) (b::tail) with
      | none => simp [he] at accepted
      | some out =>
        rw [he] at accepted
        have outEq := raw_some_bits r (z/2) (n/2) out (by rwa [tailEq])
        have bitEq : oddBit (3*n+c) = oddBit z := by
          unfold oddBit
          apply congrArg (· == 1)
          dsimp [z]
          rw [digit_oddBit]
          omega
        have divEq : (3*n+c)/2 = 3*(n/2) + z/2 := by
          dsimp [z]
          rw [digit_oddBit]
          omega
        rw [← Option.some.inj accepted, outEq, bits_step (3*n+c) (by omega), bitEq, divEq]
termination_by n
decreasing_by omega

theorem next_odd_successor (r n : Nat) (hn : n%2 = 1) (w : Word)
    (accepted : next r (bits (n/2)) = some w) :
    w = bits (oddSuccessor n / 2) := by
  unfold next at accepted
  cases h : raw r 2 (bits (n/2)) with
  | none => simp [h] at accepted
  | some v =>
    rw [h] at accepted
    exact (Option.some.inj accepted).symm.trans
      ((congrArg strip (raw_some_bits r 2 (n/2) v h)).trans (strip_odd_rule_output n hn))

theorem next_of_raw_some (r n : Nat) (hn : n%2 = 1) (v : Word)
    (accepted : raw r 2 (bits (n/2)) = some v) :
    next r (bits (n/2)) = some (bits (oddSuccessor n / 2)) := by
  simp only [next, accepted, Option.map_some, Option.some.injEq]
  exact (congrArg strip (raw_some_bits r 2 (n/2) v accepted)).trans (strip_odd_rule_output n hn)

/-- One avoiding step strips precisely the factors of two following the odd step. -/
theorem avoids_succ_iff (r k n : Nat) (hn : n%2 = 1) :
    avoids r (k+1) (bits (n/2)) = true ↔
      (∃ v, raw r 2 (bits (n/2)) = some v) ∧
        avoids r k (bits (oddSuccessor n/2)) = true := by
  cases h : raw r 2 (bits (n/2)) with
  | none => simp [avoids,next,h]
  | some v => simp [avoids, next_of_raw_some r n hn v h]

theorem oddSuccessor_is_odd (n : Nat) (hn : 0 < n) : oddSuccessor n % 2 = 1 :=
  oddPart_is_odd _ (by omega)

theorem oddSuccessor_pos (n : Nat) (hn : 0 < n) : 0 < oddSuccessor n :=
  oddPart_pos _ (by omega)

theorem one_has_no_next (r : Nat) : next r (bits (1/2)) = none := by
  change next r (bits 0) = none
  rw [bits_zero]
  rfl

end GapArithmetic
