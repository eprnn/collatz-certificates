import PowerCliqueWQO

namespace PowerCliqueCoverage

open PowerCliqueWQO Sym

abbrev Rule := Word × Word

/-- The original internal rewrite at the active carry. -/
def internalRule (b : Bool) (c : Carry) : Rule :=
  ([bit b, c.sym], [(push b c).1.sym, bit (push b c).2])

/-- The original left-boundary rewrite at the final carry. -/
def boundaryRule (c : Carry) : Rule :=
  ([L, c.sym], binaryPrefix c.head)

theorem internalRule_mem (b : Bool) (c : Carry) : internalRule b c ∈ rules := by
  cases b <;> cases c <;> decide

theorem boundaryRule_mem (c : Carry) : boundaryRule c ∈ rules := by
  cases c <;> decide

structure Sweep where
  carry : Carry
  output : Bits
  trace : List Rule

/-- Input and output digits are most significant first. Rules are listed in application order. -/
def sweep : Bits → Carry → Sweep
  | [], c => ⟨c, [], []⟩
  | b :: w, c =>
    let s := sweep w c
    let out := push b s.carry
    ⟨out.1, out.2 :: s.output, s.trace ++ [internalRule b s.carry]⟩

theorem sweep_append (u v : Bits) (c : Carry) :
    sweep (u ++ v) c =
      let right := sweep v c
      let left := sweep u right.carry
      ⟨left.carry, left.output ++ right.output, right.trace ++ left.trace⟩ := by
  induction u with
  | nil => simp [sweep]
  | cons b u ih => simp [sweep, ih, List.append_assoc]

/-- Two zero bits reset every carry. Output bits are listed most significant first. -/
theorem twoZeroReset (c : Carry) :
    sweep [false, false] c =
      ⟨.zero, [c.val / 2 == 1, c.val % 2 == 1],
        [internalRule false c, internalRule false (push false c).1]⟩ := by
  cases c <;> rfl

def seeds : List Nat := [0, 1, 2, 3, 5]

def seedSweep (s : Nat) : Sweep := sweep (encode (3 ^ s)) .zero

theorem seedInternalCoverage (b : Bool) (c : Carry) :
    ∃ s ∈ seeds, internalRule b c ∈ (seedSweep s).trace := by
  cases b <;> cases c
  · exact ⟨2, by decide, by simp [seedSweep, encode, sweep, internalRule, push, Carry.sym, bit]⟩
  · exact ⟨2, by decide, by simp [seedSweep, encode, sweep, internalRule, push, Carry.sym, bit]⟩
  · exact ⟨3, by decide, by simp [seedSweep, encode, sweep, internalRule, push, Carry.sym, bit]⟩
  · exact ⟨1, by decide, by simp [seedSweep, encode, sweep, internalRule, push, Carry.sym, bit]⟩
  · exact ⟨3, by decide, by simp [seedSweep, encode, sweep, internalRule, push, Carry.sym, bit]⟩
  · exact ⟨5, by decide, by simp [seedSweep, encode, sweep, internalRule, push, Carry.sym, bit]⟩

theorem seedBoundaryCoverage (c : Carry) :
    ∃ s ∈ seeds, (seedSweep s).carry = c := by
  cases c
  · exact ⟨0, by decide, by simp [seedSweep, encode, sweep]⟩
  · exact ⟨1, by decide, by simp [seedSweep, encode, sweep, push]⟩
  · exact ⟨3, by decide, by simp [seedSweep, encode, sweep, push]⟩

/-- Each constructor records one actual contextual application of a rule. -/
inductive Traced : List Rule → Word → Word → Prop where
  | nil (w : Word) : Traced [] w w
  | snoc {rs : List Rule} {x : Word} (left right : Word) {lhs rhs : Word}
      (previous : Traced rs x (left ++ lhs ++ right)) (rule : (lhs, rhs) ∈ rules) :
      Traced (rs ++ [(lhs, rhs)]) x (left ++ rhs ++ right)

theorem Traced.inContext {rs : List Rule} {x y : Word} (p : Traced rs x y)
    (u v : Word) : Traced rs (u ++ x ++ v) (u ++ y ++ v) := by
  induction p with
  | nil => exact Traced.nil _
  | snoc left right _ rule ih =>
    simpa only [List.append_assoc] using
      Traced.snoc (u ++ left) (right ++ v) (by simpa only [List.append_assoc] using ih) rule

theorem Traced.trans {rs qs : List Rule} {x y z : Word}
    (first : Traced rs x y) (second : Traced qs y z) : Traced (rs ++ qs) x z := by
  induction second with
  | nil => simpa only [List.append_nil] using first
  | snoc left right _ rule ih =>
    simpa only [List.append_assoc] using Traced.snoc left right (ih first) rule

theorem Traced.path {rs : List Rule} {x y : Word} (h : Traced rs x y) : Path x y := by
  induction h with
  | nil => exact Path.refl _
  | snoc left right _ rule ih => exact ih.tail (Step.context left right rule)

theorem Traced.marked {rs : List Rule} {r : Rule} {x y : Word}
    (h : Traced rs x y) (hr : r ∈ rs) : MarkedStep r x y := by
  induction h with
  | nil => simp at hr
  | snoc left right previous rule ih =>
    rcases List.mem_append.mp hr with earlier | last
    · exact (ih earlier).append (Path.single (Step.context left right rule))
    · have hlast := List.mem_singleton.mp last
      subst r
      exact (MarkedStep.single rule left right).prepend previous.path

theorem sweep_traced (w : Bits) (c : Carry) :
    Traced (sweep w c).trace (w.map bit ++ [c.sym])
      ((sweep w c).carry.sym :: (sweep w c).output.map bit) := by
  induction w with
  | nil => exact Traced.nil _
  | cons b w ih =>
    simp only [sweep, List.map_cons]
    simpa [internalRule, List.append_assoc] using
      Traced.snoc [] ((sweep w c).output.map bit)
        (by simpa using ih.inContext [bit b] []) (internalRule_mem b (sweep w c).carry)

theorem sweep_value (w : Bits) (c : Carry) (p : Nat) :
    3 * valueFrom p w + c.val =
      valueFrom (3 * p + (sweep w c).carry.val) (sweep w c).output := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih =>
    simp only [valueFrom, sweep]
    rw [ih]
    have h (carry : Carry) :
        3 * (2 * p + b.toNat) + carry.val =
          2 * (3 * p + (push b carry).1.val) + (push b carry).2.toNat := by
      cases b <;> cases carry <;> simp [push, Carry.val] <;> omega
    exact congrArg (fun q => valueFrom q (sweep w c).output) (h (sweep w c).carry)

/-- A binary prefix of a positive high part followed by two zeroes and exactly k low bits. -/
theorem encode_twoZeros (high k lo : Nat) (hh : 0 < high) (hl : lo < 2 ^ k) :
    encode (2 ^ (k + 2) * high + lo) =
      encode high ++ [false, false] ++ suffixBits k lo := by
  have hhigh : value (encode high ++ [false, false]) = 4 * high := by
    rw [value, valueFrom_append]
    change valueFrom (value (encode high)) [false, false] = 4 * high
    rw [value_encode high hh]
    simp [valueFrom]
    omega
  have hnum : value (encode high ++ [false, false] ++ suffixBits k lo) =
      2 ^ (k + 2) * high + lo := by
    rw [value, valueFrom_append, valueFrom_affine, suffixBits_length, suffixBits_value k lo hl]
    change 2 ^ k * value (encode high ++ [false, false]) + lo = _
    rw [hhigh, Nat.pow_add, Nat.mul_assoc]
  rw [← hnum, encode_value]

/-- A zero reset immediately to the right of a seed preserves its entire sweep and final carry. -/
theorem seedSweep_afterReset (s : Nat) (low : Bits) (initial : Carry) :
    let full := sweep (encode (3 ^ s) ++ [false, false] ++ low) initial
    full.carry = (seedSweep s).carry ∧
      ∀ rule ∈ (seedSweep s).trace, rule ∈ full.trace := by
  dsimp only
  rw [List.append_assoc]
  simp only [sweep_append, twoZeroReset]
  exact ⟨rfl, fun _ h => List.mem_append_right _ h⟩

/-- The rule trace of a complete accelerated odd step. -/
def oddTrace (w : Bits) : List Rule :=
  let run := sweep w .two
  [([t, R], [d2, R])] ++ run.trace ++ [boundaryRule run.carry]

theorem oddTrace_traced (w : Bits) :
    Traced (oddTrace w) (closed (w ++ [true]))
      (closed (encode (3 * value w + 2))) := by
  let run := sweep w .two
  have hnum : value (run.carry.head ++ run.output) = 3 * value w + 2 := by
    have hhead : valueFrom 1 run.carry.head = 3 + run.carry.val := by
      cases run.carry <;> rfl
    rw [value, valueFrom_append, hhead]
    exact (sweep_value w .two 1).symm
  have right : Traced [([t, R], [d2, R])]
      (closed (w ++ [true])) (binaryPrefix w ++ [d2, R]) := by
    have step := Traced.snoc (binaryPrefix w) [] (Traced.nil _)
      (right_rule true)
    simpa [closed, rightOutput, binaryPrefix, bit, List.append_assoc] using step
  have body : Traced run.trace (binaryPrefix w ++ [d2, R])
      ([L, run.carry.sym] ++ run.output.map bit ++ [R]) := by
    simpa [binaryPrefix, Carry.sym, List.append_assoc] using
      (sweep_traced w .two).inContext [L] [R]
  have complete := Traced.snoc [] (run.output.map bit ++ [R])
    (by simpa only [List.nil_append, List.append_assoc] using right.trans body)
    (boundaryRule_mem run.carry)
  rw [← hnum, encode_value]
  simpa [oddTrace, boundaryRule, closed, binaryPrefix, List.map_append, List.append_assoc]
    using complete

/-- Arithmetic odd steps with an isolated power-of-three prefix inherit the seed coverage. -/
theorem oddTrace_isolatedPower (s k lo : Nat) (hl : lo < 2 ^ k) :
    let highLow := 2 ^ (k + 2) * 3 ^ s + lo
    let w := encode highLow
    Traced (oddTrace w) (closed (encode (2 * highLow + 1)))
      (closed (encode ((3 * (2 * highLow + 1) + 1) / 2))) ∧
    boundaryRule (seedSweep s).carry ∈ oddTrace w ∧
    ∀ rule ∈ (seedSweep s).trace, rule ∈ oddTrace w := by
  dsimp only
  let highLow := 2 ^ (k + 2) * 3 ^ s + lo
  let w := encode highLow
  have hpos : 0 < highLow :=
    Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
      (Nat.le_add_right _ _)
  have hsource : encode (2 * highLow + 1) = w ++ [true] := by
    change encode (2 ^ 1 * highLow + 1) = encode highLow ++ [true]
    rw [encode_append_suffix highLow 1 1 hpos (by decide)]
    rfl
  have htarget : (3 * (2 * highLow + 1) + 1) / 2 = 3 * value w + 2 := by
    change (3 * (2 * highLow + 1) + 1) / 2 = 3 * value (encode highLow) + 2
    rw [value_encode highLow hpos]
    omega
  have hw : w = encode (3 ^ s) ++ [false, false] ++ suffixBits k lo :=
    encode_twoZeros (3 ^ s) k lo (Nat.pow_pos (by decide)) hl
  have hc : (sweep w .two).carry = (seedSweep s).carry := by
    rw [hw]
    exact (seedSweep_afterReset s (suffixBits k lo) .two).1
  refine ⟨?_, ?_, ?_⟩
  · rw [hsource, htarget]
    exact oddTrace_traced w
  · change boundaryRule (seedSweep s).carry ∈ oddTrace w
    rw [oddTrace, hc]
    simp
  · intro rule hr
    change rule ∈ oddTrace w
    have htrace : rule ∈ (sweep w .two).trace := by
      rw [hw]
      exact (seedSweep_afterReset s (suffixBits k lo) .two).2 rule hr
    exact List.mem_append_left _ (List.mem_append_right _ htrace)

/-- Each seeded internal or left-boundary rule has a marked occurrence in the odd step. -/
theorem isolatedPower_marked (s k lo : Nat) (hl : lo < 2 ^ k) (rule : Rule)
    (hr : rule = boundaryRule (seedSweep s).carry ∨ rule ∈ (seedSweep s).trace) :
    let highLow := 2 ^ (k + 2) * 3 ^ s + lo
    MarkedStep rule (closed (encode (2 * highLow + 1)))
      (closed (encode ((3 * (2 * highLow + 1) + 1) / 2))) := by
  obtain ⟨step, boundary, internal⟩ := oddTrace_isolatedPower s k lo hl
  apply step.marked
  rcases hr with rfl | hr
  · exact boundary
  · exact internal rule hr

end PowerCliqueCoverage
