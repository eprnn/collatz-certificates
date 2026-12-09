import HPadSpelling

namespace CollatzH.Pad

open Letter

/-- The witness may be placed after any unchanged prefix. -/
theorem Counted.prepend {u v : Word} {n a b : Nat} (pre : Word)
    (steps : Counted u n a b v) : Counted (pre ++ u) n a b (pre ++ v) := by
  induction steps with
  | refl w => exact .refl _
  | carry before after rule member =>
      simpa only [List.append_assoc] using Counted.carry (pre ++ before) after rule member
  | ff before => simpa only [List.append_assoc] using Counted.ff (pre ++ before)
  | ttt before => simpa only [List.append_assoc] using Counted.ttt (pre ++ before)
  | trans _ _ left right => exact left.trans right

private def carriedTrit (bit : Bool) (digit : Fin 3) : Fin 3 :=
  ⟨(3 * bitValue bit + digit.val) / 2, by
    have bound := digit.isLt
    cases bit <;> simp [bitValue] <;> omega⟩

private def carriedBit (bit : Bool) (digit : Fin 3) : Bool :=
  decide ((3 * bitValue bit + digit.val) % 2 = 1)

private theorem carry_rule (bit : Bool) (digit : Fin 3) :
    ([bitLetter bit, tritLetter digit],
      [tritLetter (carriedTrit bit digit), bitLetter (carriedBit bit digit)]) ∈ carries := by
  revert bit digit
  decide

private theorem carry_value (bit : Bool) (digit : Fin 3) :
    3 * bitValue bit + digit.val =
      2 * (carriedTrit bit digit).val + bitValue (carriedBit bit digit) := by
  revert bit digit
  decide

/-- Move a single trit left over the whole bit list, firing one carry per bit. -/
private theorem carry_one (bits : List Bool) (digit : Fin 3) (pre post : Word) :
    ∃ (out : Fin 3) (rest : List Bool),
      rest.length = bits.length ∧
      3 * offsetBits bits + digit.val = out.val * 2 ^ bits.length + offsetBits rest ∧
      Counted (pre ++ bitsWord bits ++ [tritLetter digit] ++ post) bits.length 0 0
        (pre ++ [tritLetter out] ++ bitsWord rest ++ post) := by
  induction bits generalizing pre with
  | nil => exact ⟨digit, [], rfl, by simp [offsetBits], by simpa [bitsWord] using Counted.refl (pre ++ [tritLetter digit] ++ post)⟩
  | cons bit bits ih =>
      obtain ⟨middle, bs, hlen, hval, hpath⟩ := ih (pre ++ [bitLetter bit])
      refine ⟨carriedTrit bit middle, carriedBit bit middle :: bs, by simp [hlen], ?_, ?_⟩
      · rw [offsetBits, offsetBits, List.length_cons, hlen, Nat.pow_succ]
        calc
          3 * (bitValue bit * 2 ^ bits.length + offsetBits bits) + digit.val
              = 3 * bitValue bit * 2 ^ bits.length + (3 * offsetBits bits + digit.val) := by
                  rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
          _ = (3 * bitValue bit + middle.val) * 2 ^ bits.length + offsetBits bs := by
                rw [hval, Nat.add_mul, Nat.add_assoc]
          _ = (carriedTrit bit middle).val * (2 ^ bits.length * 2) +
                (bitValue (carriedBit bit middle) * 2 ^ bits.length + offsetBits bs) := by
                rw [carry_value, Nat.add_mul, Nat.add_assoc]
                ac_rfl
      · have first : Counted (pre ++ bitsWord (bit :: bits) ++ [tritLetter digit] ++ post)
            bits.length 0 0 (pre ++ [bitLetter bit, tritLetter middle] ++ bitsWord bs ++ post) := by
              simpa [bitsWord, List.append_assoc] using hpath
        have last : Counted (pre ++ [bitLetter bit, tritLetter middle] ++ bitsWord bs ++ post)
            1 0 0 (pre ++ [tritLetter (carriedTrit bit middle)] ++
              bitsWord (carriedBit bit middle :: bs) ++ post) := by
              simpa [bitsWord, List.append_assoc] using
                Counted.carry pre (bitsWord bs ++ post) _ (carry_rule bit middle)
        exact first.trans last

/-- Sort a bit block followed by a trit block, preserving both widths and the offset. -/
theorem carrySort (bits : List Bool) (digits : List (Fin 3)) (pre post : Word) :
    ∃ (out : List (Fin 3)) (rest : List Bool),
      out.length = digits.length ∧ rest.length = bits.length ∧
      3 ^ digits.length * offsetBits bits + offsetTrits digits =
        2 ^ bits.length * offsetTrits out + offsetBits rest ∧
      Counted (pre ++ bitsWord bits ++ tritsWord digits ++ post) (bits.length * digits.length) 0 0
        (pre ++ tritsWord out ++ bitsWord rest ++ post) := by
  induction digits generalizing bits pre with
  | nil =>
      exact ⟨[], bits, rfl, rfl, by simp [offsetTrits], by
        simpa [tritsWord] using Counted.refl (pre ++ bitsWord bits ++ post)⟩
  | cons digit digits ih =>
      obtain ⟨head, bs, hblen, hbval, hbpath⟩ :=
        carry_one bits digit pre (tritsWord digits ++ post)
      obtain ⟨tail, rest, htlen, hrlen, hrval, hrpath⟩ :=
        ih bs (pre ++ [tritLetter head])
      refine ⟨head :: tail, rest, by simp [htlen], hrlen.trans hblen, ?_, ?_⟩
      · rw [offsetTrits, offsetTrits, List.length_cons, htlen, Nat.pow_succ]
        calc
          (3 ^ digits.length * 3) * offsetBits bits +
                (digit.val * 3 ^ digits.length + offsetTrits digits)
              = 3 ^ digits.length * (3 * offsetBits bits + digit.val) + offsetTrits digits := by
                  rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
                  ac_rfl
          _ = (2 ^ bits.length * (head.val * 3 ^ digits.length)) +
                (3 ^ digits.length * offsetBits bs + offsetTrits digits) := by
                  rw [hbval, Nat.mul_add, Nat.add_assoc]
                  ac_rfl
          _ = 2 ^ bits.length * (head.val * 3 ^ digits.length + offsetTrits tail) +
                offsetBits rest := by
                  rw [hrval, hblen, Nat.mul_add, Nat.add_assoc]
      · have first : Counted (pre ++ bitsWord bits ++ tritsWord (digit :: digits) ++ post)
            bits.length 0 0 (pre ++ [tritLetter head] ++ bitsWord bs ++ tritsWord digits ++ post) := by
              simpa [tritsWord, List.append_assoc] using hbpath
        have last : Counted (pre ++ [tritLetter head] ++ bitsWord bs ++ tritsWord digits ++ post)
            (bs.length * digits.length) 0 0 (pre ++ tritsWord (head :: tail) ++ bitsWord rest ++ post) := by
              simpa [tritsWord, List.append_assoc] using hrpath
        simpa [hblen, Nat.mul_add, Nat.add_comm] using first.trans last

private def inputTail : Branch → List Bool
  | .a => [false, false]
  | .b => [true, true, true]

private def emission : Branch → List (Fin 3)
  | .a => [0]
  | .b => [2, 2]

private def normalizedOffset (bits : List Bool) (digits : List (Fin 3)) : Nat :=
  2 ^ bits.length * offsetTrits digits + offsetBits bits

private theorem guard_tail (branch : Branch) (preValue tailValue : Nat)
    (bound : tailValue < 2 ^ branch.bits)
    (guard : branch.guard (2 ^ branch.bits * preValue + tailValue)) :
    tailValue = offsetBits (inputTail branch) ∧
      branch.next (2 ^ branch.bits * preValue + tailValue) =
        3 ^ branch.trits * preValue + offsetTrits (emission branch) := by
  cases branch <;>
    simp [Branch.bits, Branch.trits, Branch.guard, Branch.next, inputTail, emission,
      offsetBits, offsetTrits, bitValue] at * <;> omega

private theorem literal_right (branch : Branch) (pre : Word) :
    Counted (pre ++ bitsWord (inputTail branch) ++ [R]) 0
      ([branch].count .a) ([branch].count .b) (pre ++ tritsWord (emission branch) ++ [R]) := by
  cases branch with
  | a =>
      change Counted _ 0 1 0 _
      simpa [bitsWord, tritsWord, inputTail, emission, bitLetter, tritLetter, List.append_assoc]
        using Counted.ff pre
  | b =>
      change Counted _ 0 0 1 _
      simpa [bitsWord, tritsWord, inputTail, emission, bitLetter, tritLetter, List.append_assoc]
        using Counted.ttt pre

/-- Perform one guarded right firing and carry its emitted trits left over the remaining bits. -/
private theorem normalizeBranch (branch : Branch) (bits : List Bool) (digits : List (Fin 3))
    (width : branch.bits ≤ bits.length) (guard : branch.guard (normalizedOffset bits digits)) :
    ∃ (rest : List Bool) (out : List (Fin 3)),
      rest.length = bits.length - branch.bits ∧
      out.length = digits.length + branch.trits ∧
      normalizedOffset rest out = branch.next (normalizedOffset bits digits) ∧
      Counted (tritsWord digits ++ bitsWord bits ++ [R])
        ((bits.length - branch.bits) * branch.trits) ([branch].count .a) ([branch].count .b)
        (tritsWord out ++ bitsWord rest ++ [R]) := by
  let keep := bits.take (bits.length - branch.bits)
  let last := bits.drop (bits.length - branch.bits)
  have split : keep ++ last = bits := List.take_append_drop _ _
  have keepLength : keep.length = bits.length - branch.bits := by
    simp [keep, Nat.min_eq_left (Nat.sub_le _ _)]
  have lastLength : last.length = branch.bits := by
    simp [last]
    omega
  have offsetSplit : normalizedOffset bits digits =
      2 ^ branch.bits * normalizedOffset keep digits + offsetBits last := by
    conv => lhs; rw [← split]
    simp only [normalizedOffset, offsetBits_append, List.length_append, Nat.pow_add, lastLength]
    rw [Nat.mul_add]
    ac_rfl
  rw [offsetSplit] at guard
  have lastBound : offsetBits last < 2 ^ branch.bits := by
    rw [← lastLength]
    exact offsetBits_lt last
  obtain ⟨tailOffset, branchValue⟩ := guard_tail branch (normalizedOffset keep digits)
    (offsetBits last) lastBound guard
  have lastShape : last = inputTail branch := by
    apply offsetBits_injective_of_length _ tailOffset
    rw [lastLength]
    cases branch <;> rfl
  obtain ⟨extra, rest, extraLength, restLength, sortValue, sortPath⟩ :=
    carrySort keep (emission branch) (tritsWord digits) [R]
  have emittedWidth : (emission branch).length = branch.trits := by cases branch <;> rfl
  refine ⟨rest, digits ++ extra, restLength.trans keepLength, by simp [extraLength, emittedWidth], ?_, ?_⟩
  · rw [offsetSplit, branchValue]
    simp only [normalizedOffset, offsetTrits_append, restLength]
    calc
      2 ^ keep.length * (offsetTrits digits * 3 ^ extra.length + offsetTrits extra) + offsetBits rest
          = 3 ^ extra.length * (2 ^ keep.length * offsetTrits digits) +
              (2 ^ keep.length * offsetTrits extra + offsetBits rest) := by
                rw [Nat.mul_add, Nat.add_assoc]
                ac_rfl
      _ = 3 ^ branch.trits * (2 ^ keep.length * offsetTrits digits + offsetBits keep) +
            offsetTrits (emission branch) := by
              rw [← sortValue, extraLength, emittedWidth, Nat.mul_add, Nat.add_assoc]
  · have rightStep : Counted (tritsWord digits ++ bitsWord bits ++ [R]) 0
        ([branch].count .a) ([branch].count .b)
        (tritsWord digits ++ bitsWord keep ++ tritsWord (emission branch) ++ [R]) := by
      simpa only [← split, bitsWord, List.map_append, lastShape, List.append_assoc] using
        literal_right branch (tritsWord digits ++ bitsWord keep)
    simpa [tritsWord, keepLength, emittedWidth, List.append_assoc] using rightStep.trans sortPath

private theorem runNormalized {history : List Branch} {n m : Nat} (run : Runs history n m)
    (bits : List Bool) (digits : List (Fin 3))
    (width : bits.length = bitWidth history) (value : normalizedOffset bits digits = n) :
    ∃ (out : List (Fin 3)), out.length = digits.length + tritWidth history ∧ offsetTrits out = m ∧
      Counted (tritsWord digits ++ bitsWord bits ++ [R]) (carryCost history)
        (history.count .a) (history.count .b) (tritsWord out ++ [R]) := by
  induction run generalizing bits digits with
  | nil n =>
      have emptyBits : bits = [] := List.length_eq_zero_iff.mp width
      subst bits
      exact ⟨digits, by simp [tritWidth], by simpa [normalizedOffset, offsetBits] using value, by
        simpa [bitsWord, carryCost] using Counted.refl (tritsWord digits ++ [R])⟩
  | @cons branch rest n m guard tailRun ih =>
      have enough : branch.bits ≤ bits.length := by
        rw [width, bitWidth]
        exact Nat.le_add_right _ _
      obtain ⟨nextBits, nextDigits, bitsLength, digitsLength, nextValue, step⟩ :=
        normalizeBranch branch bits digits enough (value ▸ guard)
      have nextWidth : nextBits.length = bitWidth rest := by
        rw [bitsLength, width, bitWidth]
        omega
      obtain ⟨out, outLength, outValue, tail⟩ :=
        ih nextBits nextDigits nextWidth (nextValue.trans (congrArg branch.next value))
      refine ⟨out, by rw [outLength, digitsLength, tritWidth, Nat.add_assoc], outValue, ?_⟩
      have remaining : bits.length - branch.bits = bitWidth rest := bitsLength.symm.trans nextWidth
      simpa [remaining, carryCost, List.count_cons, Nat.mul_comm, Nat.add_comm] using step.trans tail

/-- Realize a legal history as literal H steps, including all carry and right-firing counts. -/
theorem realizeHistory (B : List Bool) (S V : List (Fin 3)) (history : List Branch)
    (width : B.length = bitWidth history) (outWidth : V.length = S.length + tritWidth history)
    (run : Runs history (3 ^ S.length * offsetBits B + offsetTrits S) (offsetTrits V)) :
    Counted (bitsWord B ++ tritsWord S ++ [R]) (B.length * S.length + carryCost history)
      (history.count .a) (history.count .b) (tritsWord V ++ [R]) := by
  obtain ⟨first, rest, firstLength, restLength, sortedValue, sortedPath⟩ := carrySort B S [] [R]
  have H : normalizedOffset rest first = 3 ^ S.length * offsetBits B + offsetTrits S := by
    simpa only [normalizedOffset, restLength] using sortedValue.symm
  obtain ⟨out, outLength, outValue, path⟩ := runNormalized run rest first (restLength.trans width) H
  have outEq : out = V := offsetTrits_injective_of_length
    (by rw [outLength, firstLength, outWidth]) outValue
  simpa [outEq] using sortedPath.trans path

/-- Offset recurrence for repetitions of a fixed binary block. -/
theorem offsetBits_repeatWord_succ (n : Nat) (bits : List Bool) :
    offsetBits (repeatWord (n + 1) bits) =
      offsetBits bits * 2 ^ (n * bits.length) + offsetBits (repeatWord n bits) := by
  simp [repeatWord, offsetBits_append]

/-- The finite geometric sum identity without subtraction or division. -/
theorem offsetBits_repeatWord_scaled (n : Nat) (bits : List Bool) :
    2 ^ bits.length * offsetBits (repeatWord n bits) + offsetBits bits =
      offsetBits (repeatWord n bits) + 2 ^ (n * bits.length) * offsetBits bits := by
  induction n with
  | zero => simp [repeatWord, offsetBits]
  | succ n ih =>
      rw [offsetBits_repeatWord_succ, Nat.succ_mul, Nat.pow_add]
      calc
        2 ^ bits.length * (offsetBits bits * 2 ^ (n * bits.length) + offsetBits (repeatWord n bits)) +
              offsetBits bits
            = 2 ^ bits.length * (offsetBits bits * 2 ^ (n * bits.length)) +
              (2 ^ bits.length * offsetBits (repeatWord n bits) + offsetBits bits) := by
                rw [Nat.mul_add, Nat.add_assoc]
        _ = (offsetBits bits * 2 ^ (n * bits.length) + offsetBits (repeatWord n bits)) +
              (2 ^ (n * bits.length) * 2 ^ bits.length) * offsetBits bits := by
                rw [ih]
                ac_rfl

theorem bitWidth_append (first second : List Branch) :
    bitWidth (first ++ second) = bitWidth first + bitWidth second := by
  induction first with
  | nil => simp [bitWidth]
  | cons branch rest ih => simp [bitWidth, ih, Nat.add_assoc]

theorem tritWidth_append (first second : List Branch) :
    tritWidth (first ++ second) = tritWidth first + tritWidth second := by
  induction first with
  | nil => simp [tritWidth]
  | cons branch rest ih => simp [tritWidth, ih, Nat.add_assoc]

theorem bitWidth_repeatWord (n : Nat) (history : List Branch) :
    bitWidth (repeatWord n history) = n * bitWidth history := by
  induction n with
  | zero => simp [repeatWord, bitWidth]
  | succ n ih => simp [repeatWord, bitWidth_append, ih, Nat.succ_mul, Nat.add_comm]

theorem tritWidth_repeatWord (n : Nat) (history : List Branch) :
    tritWidth (repeatWord n history) = n * tritWidth history := by
  induction n with
  | zero => simp [repeatWord, tritWidth]
  | succ n ih => simp [repeatWord, tritWidth_append, ih, Nat.succ_mul, Nat.add_comm]

theorem count_repeatWord (n : Nat) (history : List Branch) (branch : Branch) :
    (repeatWord n history).count branch = n * history.count branch := by
  induction n with
  | zero => simp [repeatWord]
  | succ n ih => simp [repeatWord, List.count_append, ih, Nat.succ_mul, Nat.add_comm]

/-- The widths and right-rule counts of one literal `a b^q` block. -/
theorem cycleWidthsCounts (q : Nat) :
    let history : List Branch := .a :: List.replicate q .b
    bitWidth history = 3 * q + 2 ∧ tritWidth history = 2 * q + 1 ∧
      history.count .a = 1 ∧ history.count .b = q := by
  have repeated : ∀ n : Nat, bitWidth (List.replicate n Branch.b) = 3 * n ∧
        tritWidth (List.replicate n Branch.b) = 2 * n ∧
        (List.replicate n Branch.b).count .a = 0 ∧ (List.replicate n Branch.b).count .b = n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
        obtain ⟨hb, ht, ha, hc⟩ := ih
        rw [List.replicate_succ]
        rw [bitWidth, tritWidth, List.count_cons, List.count_cons, hb, ht, ha, hc]
        change (3 + 3*n = 3*(n+1)) ∧ (2+2*n = 2*(n+1)) ∧ (0 = 0) ∧ (n+1 = n+1)
        omega
  obtain ⟨hb, ht, ha, hc⟩ := repeated q
  dsimp only
  rw [bitWidth, tritWidth, List.count_cons, List.count_cons, hb, ht, ha, hc]
  change (2+3*q = 3*q+2) ∧ (1+2*q = 2*q+1) ∧ (1 = 1) ∧ (q = q)
  omega

end CollatzH.Pad
