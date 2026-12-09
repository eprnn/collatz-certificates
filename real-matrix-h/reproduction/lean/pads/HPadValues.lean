module
public import HPadFloor

/-! Exact values and concatenation recurrence for the ternary suffix. -/
public section
namespace CollatzH.Pad

private theorem num_lt_scaled {q j : ℕ} (hq : 3 ≤ q) (hj : 1 ≤ j) :
    num q < k0 q * 3^(j * ternWidth q) := by
  have ht : 3 ^ tau q = 3 * 9 ^ q := by
    rw [tau, Nat.pow_add, Nat.pow_mul, Nat.mul_comm]
  have hbase : 3 ≤ 3 ^ tau q :=
    Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ tau q by simp [tau])
  have hd := denom_add_pow hq
  have hwidth : 2 * tau q ≤ j * ternWidth q := calc
    2 * tau q ≤ period q * tau q := Nat.mul_le_mul_right _ (period_ge_two hq)
    _ = ternWidth q := rfl
    _ ≤ j * ternWidth q := Nat.le_mul_of_pos_left _ hj
  calc
    num q ≤ 2 * 3 ^ tau q := by
      rw [num_eq hq, Nat.two_mul]
      apply Nat.add_le_add (hd ▸ Nat.le_add_right ..)
      rw [ht]
      exact Nat.le_mul_of_pos_left _ (by decide)
    _ < 3 ^ tau q * 3 ^ tau q := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    _ = 3 ^ (2 * tau q) := by rw [Nat.two_mul, pow_add]
    _ ≤ 3 ^ (j * ternWidth q) := Nat.pow_le_pow_right (by decide) hwidth
    _ ≤ k0 q * 3 ^ (j * ternWidth q) := Nat.le_mul_of_pos_left _ (k0_pos hq)

theorem c_exact {q j : ℕ} (hq : 3 ≤ q) (hj : 1 ≤ j) :
    denom q * cVal q j + num q = k0 q * 3^(j * ternWidth q) := by
  have hm : 3^(j * ternWidth q) ≡ 1 [MOD denom q] := by
    rw [Nat.mul_comm, pow_mul]
    simpa using (tern_mod hq).pow j
  have hs : num q ≡ k0 q * 3^(j * ternWidth q) [MOD denom q] :=
    (Nat.mod_modEq (num q) (denom q)).symm.trans (by simpa [k0] using hm.symm.mul_left (k0 q))
  have hle := (num_lt_scaled hq hj).le
  rw [cVal, Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' hle).1 hs), Nat.sub_add_cancel hle]

theorem c_pos {q j : ℕ} (hq : 3 ≤ q) (hj : 1 ≤ j) : 0 < cVal q j := by
  have he := c_exact hq hj
  have hs := num_lt_scaled hq hj
  by_contra! h
  rw [Nat.le_zero.mp h, Nat.mul_zero, Nat.zero_add] at he
  omega

theorem c_lt {q j : ℕ} (hq : 3 ≤ q) (hj : 1 ≤ j) : cVal q j < 3^(j * ternWidth q) := by
  apply Nat.lt_of_mul_lt_mul_left (a := denom q)
  calc
    denom q * cVal q j ≤ denom q * cVal q j + num q := Nat.le_add_right ..
    _ = k0 q * 3^(j * ternWidth q) := c_exact hq hj
    _ < denom q * 3^(j * ternWidth q) :=
      Nat.mul_lt_mul_of_pos_right (k0_lt hq) (Nat.pow_pos (by decide))

theorem c_succ {q j : ℕ} (hq : 3 ≤ q) (hj : 1 ≤ j) :
    cVal q (j+1) = pVal q * 3^(j * ternWidth q) + cVal q j := by
  apply Nat.eq_of_mul_eq_mul_left (lt_trans (k0_pos hq) (k0_lt hq))
  apply Nat.add_right_cancel (m := num q)
  calc
    denom q * cVal q (j+1) + num q = k0 q * 3^((j+1) * ternWidth q) :=
      c_exact hq (by omega)
    _ = (k0 q * 3^ternWidth q) * 3^(j * ternWidth q) := by
      rw [Nat.add_mul, Nat.one_mul, pow_add]
      ac_rfl
    _ = (denom q * pVal q + k0 q) * 3^(j * ternWidth q) := by rw [p_exact hq]
    _ = denom q * (pVal q * 3^(j * ternWidth q)) + (k0 q * 3^(j * ternWidth q)) := by
      rw [Nat.add_mul, Nat.mul_assoc]
    _ = denom q * (pVal q * 3^(j * ternWidth q)) + (denom q * cVal q j + num q) := by
      rw [c_exact hq hj]
    _ = denom q * (pVal q * 3^(j * ternWidth q) + cVal q j) + num q := by
      rw [Nat.mul_add, Nat.add_assoc]

end CollatzH.Pad
