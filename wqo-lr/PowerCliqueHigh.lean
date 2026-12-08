namespace PowerCliqueHigh

/-- The state after at most five accelerated odd steps has two zero bits
between its power-of-three prefix and the rest of the payload.
The affine identity describes the state before its next odd step. -/
theorem isolatedForm (i a s B X : Nat) (hi : 10 ≤ i) (hs : s ≤ 5)
    (ha : s ≤ a) (hB : B < 2 ^ a) (hodd : X % 2 = 1)
    (hstate : 2 ^ s * (X + 1) = 3 ^ s * (2 ^ a * 2 ^ i + B + 1)) :
    ∃ k lo : Nat, lo < 2 ^ k ∧ X = 2 * (2 ^ (k + 2) * 3 ^ s + lo) + 1 := by
  let k := a + i - (s + 3)
  let high := 2 * (2 ^ (k + 2) * 3 ^ s)
  have hk : k = a + i - (s + 3) := rfl
  have hhighExp : s + (1 + (k + 2)) = a + i := by omega
  have hwidthExp : s + (1 + k) = a + (i - 2) := by omega
  have hhigh : 2 ^ s * high = 3 ^ s * (2 ^ a * 2 ^ i) := by
    calc
      _ = 2 ^ (s + (1 + (k + 2))) * 3 ^ s := by
        rw [Nat.pow_add 2 s, Nat.pow_add 2 1]
        change 2 ^ s * (2 * (2 ^ (k + 2) * 3 ^ s)) =
          (2 ^ s * (2 * 2 ^ (k + 2))) * 3 ^ s
        ac_rfl
      _ = _ := by rw [hhighExp, Nat.pow_add, Nat.mul_comm (3 ^ s)]
  have hwidth : 2 ^ s * (2 * 2 ^ k) = 2 ^ a * 2 ^ (i - 2) := by
    calc
      _ = 2 ^ (s + (1 + k)) := by simp only [Nat.pow_add]
      _ = _ := by rw [hwidthExp, Nat.pow_add]
  have hstate' : 2 ^ s * (X + 1) = 2 ^ s * high + 3 ^ s * (B + 1) := by
    rw [hhigh, ← Nat.mul_add, ← Nat.add_assoc]
    exact hstate
  have hp2 : 0 < 2 ^ s := Nat.pow_pos (by decide)
  have hp3 : 0 < 3 ^ s := Nat.pow_pos (by decide)
  have hpositive : 0 < 3 ^ s * (B + 1) := Nat.mul_pos hp3 (by omega)
  have hgt : high < X + 1 := Nat.lt_of_mul_lt_mul_left (a := 2 ^ s) (by omega)
  have hsmall : 3 ^ s ≤ 2 ^ (i - 2) :=
    calc
      _ ≤ 3 ^ 5 := Nat.pow_le_pow_right (by decide) hs
      _ ≤ 2 ^ 8 := by decide
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have htail : 3 ^ s * (B + 1) ≤ 2 ^ s * (2 * 2 ^ k) := by
    rw [hwidth]
    calc
      _ ≤ 3 ^ s * 2 ^ a := Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ a * 3 ^ s := Nat.mul_comm _ _
      _ ≤ _ := Nat.mul_le_mul_left _ hsmall
  have hu : X + 1 ≤ high + 2 * 2 ^ k := by
    apply Nat.le_of_mul_le_mul_left _ hp2
    rw [hstate', Nat.mul_add (2 ^ s) high]
    exact Nat.add_le_add_left htail _
  have hmod : high % 2 = 0 := Nat.mul_mod_right 2 _
  have hdigit : X = high + 2 * ((X - high) / 2) + 1 := by omega
  refine ⟨k, (X - high) / 2, ?_, ?_⟩
  · omega
  · rw [Nat.mul_add]
    exact hdigit

end PowerCliqueHigh
