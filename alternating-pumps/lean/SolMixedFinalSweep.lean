import PowerCliqueCoverage

namespace SolMixedFinalSweep

open PowerCliqueWQO PowerCliqueWQO.Sym PowerCliqueCoverage

private theorem trailing_value_lt (w : Bits) : valueFrom 0 w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    simp only [valueFrom, Nat.mul_zero, Nat.zero_add, List.length_cons]
    rw [valueFrom_affine, Nat.pow_succ]
    cases b <;> simp [Bool.toNat] <;> omega

private theorem sweep_length (w : Bits) (c : Carry) :
    (sweep w c).output.length = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [sweep, List.length_cons, ih]

private theorem bounded_quotient {M a b : Nat} (hM : 0 < M) (hb : b < M) :
    (M * a + b) / M = a := by
  rw [Nat.add_comm (M * a), Nat.add_mul_div_left b a hM, Nat.div_eq_of_lt hb, Nat.zero_add]

private theorem carry_val_le (c : Carry) : c.val ≤ 2 := by cases c <;> decide

private theorem carry_eq {c d : Carry} (h : c.val = d.val) : c = d := by
  cases c <;> cases d <;> simp [Carry.val] at h <;> rfl

/-- When the odd shortcut endpoint has the given split, stop the carry sweep just
    before processing the positive high block. The right delimiter is preserved. -/
theorem odd_partial_sweep (H q : Nat) (c : Carry) (bs : Bits)
    (hH : 0 < H)
    (eq : 2 ^ bs.length * (3 * H + c.val) + valueFrom 0 bs = 3 * q + 2) :
    Path (closed (encode (2 * q + 1)))
      (binaryPrefix (encode H) ++ [c.sym] ++ bs.map bit ++ [.R]) := by
  let M := 2 ^ bs.length
  let high := q / M
  let low := q % M
  let w := suffixBits bs.length low
  let s := sweep w .two
  have hM : 0 < M := Nat.two_pow_pos _
  have hlo : low < M := Nat.mod_lt _ hM
  have hq : M * high + low = q := Nat.div_add_mod _ _
  have hwl : w.length = bs.length := suffixBits_length _ _
  have hsl : s.output.length = bs.length := (sweep_length w .two).trans hwl
  have hqin : valueFrom high w = q := by
    rw [valueFrom_affine, hwl, show valueFrom 0 w = low from suffixBits_value _ _ hlo]
    exact hq
  have hsweep := sweep_value w .two high
  rw [hqin] at hsweep
  change 3 * q + 2 = valueFrom (3 * high + s.carry.val) s.output at hsweep
  rw [valueFrom_affine, hsl] at hsweep
  have both : M * (3 * high + s.carry.val) + valueFrom 0 s.output =
      M * (3 * H + c.val) + valueFrom 0 bs := hsweep.symm.trans eq.symm
  have houtBound : valueFrom 0 s.output < M := by
    simpa only [hsl] using trailing_value_lt s.output
  have hpacked : 3 * high + s.carry.val = 3 * H + c.val := calc
    _ = (M * (3 * high + s.carry.val) + valueFrom 0 s.output) / M :=
      (bounded_quotient hM houtBound).symm
    _ = (M * (3 * H + c.val) + valueFrom 0 bs) / M := congrArg (· / M) both
    _ = _ := bounded_quotient hM (trailing_value_lt bs)
  have hhigh : high = H := by
    have := carry_val_le s.carry
    have := carry_val_le c
    omega
  have hcarry : s.carry = c := carry_eq (by omega)
  have hval : valueFrom 0 s.output = valueFrom 0 bs := by
    rw [hpacked] at both
    exact Nat.add_left_cancel both
  have hout : s.output = bs := by
    have hvalue : value s.output = value bs := by
      unfold value
      rw [valueFrom_affine 1 s.output, valueFrom_affine 1 bs, hsl, hval]
    rw [← encode_value s.output, ← encode_value bs, hvalue]

  have hHighPos : 0 < high := hhigh.symm ▸ hH
  have hQpos : 0 < q := by
    rw [← hq]
    exact Nat.lt_of_lt_of_le (Nat.mul_pos hM hHighPos) (Nat.le_add_right _ _)
  have hQenc : encode q = encode high ++ w := calc
    _ = encode (M * high + low) := congrArg encode hq.symm
    _ = _ := encode_append_suffix _ _ _ hHighPos hlo
  have hEnc : encode (2 * q + 1) = (encode H ++ w) ++ [true] := by
    change encode (2 ^ 1 * q + 1) = _
    rw [encode_append_suffix q 1 1 hQpos (by decide), hQenc, hhigh] <;> rfl

  have hrule : ([t, R], [d2, R]) ∈ rules := by decide
  have first : Path (closed (encode (2 * q + 1)))
      ((binaryPrefix (encode H) ++ w.map bit) ++ [d2, R]) := by
    rw [hEnc]
    simpa [closed, binaryPrefix, List.append_assoc, bit] using
      (Path.single (Step.context (binaryPrefix (encode H) ++ w.map bit) [] hrule))
  have rest : Path ((binaryPrefix (encode H) ++ w.map bit) ++ [d2, R])
      (binaryPrefix (encode H) ++ [c.sym] ++ bs.map bit ++ [.R]) := by
    have raw := (sweep_traced w .two).path.inContext (binaryPrefix (encode H)) [.R]
    change Path (binaryPrefix (encode H) ++ (w.map bit ++ [d2]) ++ [.R])
      (binaryPrefix (encode H) ++ (s.carry.sym :: s.output.map bit) ++ [.R]) at raw
    rw [hcarry, hout] at raw
    simpa [List.append_assoc] using raw
  exact first.trans rest

#print axioms odd_partial_sweep

end SolMixedFinalSweep
