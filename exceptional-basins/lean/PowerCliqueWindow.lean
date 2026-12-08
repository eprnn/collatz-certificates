namespace PowerCliqueWindow

/-- Translate a one-sided ratio bound into the two gaps needed by the lift. -/
theorem approximationWindow (i v r : Nat) (hv : 2 ≤ v)
    (hAP : 3 ^ r < 2 ^ (r + 2 * v))
    (hclose : 2 ^ (i + 2) * 2 ^ (r + 2 * v) < (2 ^ (i + 2) + 1) * 3 ^ r) :
    6 ≤ r ∧ 2 ^ (r + v) < 3 ^ r ∧
      0 < 2 ^ (r + v) * 2 ^ (i + v) - 3 ^ r * 2 ^ i ∧
      2 ^ (r + v) * 2 ^ (i + v) - 3 ^ r * 2 ^ i < 3 ^ r - 2 ^ (r + v) := by
  let A := 3 ^ r
  let P := 2 ^ (r + 2 * v)
  let Q := 2 ^ (r + v)
  let M := 2 ^ (i + 2)
  let d := P - A
  let e := d * 2 ^ i
  change A < P at hAP
  change M * P < (M + 1) * A at hclose
  have hd : A + d = P := by
    exact Nat.add_comm _ _ |>.trans (Nat.sub_add_cancel (Nat.le_of_lt hAP))
  have hdpos : 0 < d := Nat.sub_pos_of_lt hAP
  have hscaled := hclose
  rw [← hd, Nat.mul_add, Nat.add_mul, Nat.one_mul] at hscaled
  have hgap : M * d < A := by omega
  have hM : M = 4 * 2 ^ i := by
    dsimp only [M]
    rw [Nat.pow_add, Nat.mul_comm]
  have heSmall : 4 * e < A := by
    rw [hM, Nat.mul_assoc, Nat.mul_comm (2 ^ i) d] at hgap
    exact hgap
  have h4M : 4 ≤ M := by
    rw [hM]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have hdSmall : 4 * d < A :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right d h4M) hgap
  have hPSmall : 4 * P < 5 * A := by
    rw [← hd]
    omega
  have hPQ : P = 2 ^ v * Q := by
    dsimp only [P, Q]
    rw [← Nat.pow_add]
    congr 1
    omega
  have h4v : 4 ≤ 2 ^ v := Nat.pow_le_pow_right (by decide : 0 < 2) hv
  have hQBound : 16 * Q < 5 * A := by
    have hQ : 4 * Q ≤ P := by
      rw [hPQ]
      exact Nat.mul_le_mul_right _ h4v
    have h := Nat.mul_le_mul_left 4 hQ
    rw [← Nat.mul_assoc] at h
    exact Nat.lt_of_le_of_lt h hPSmall
  have hQLt : Q < A := by omega
  have h16 : 16 ≤ 2 ^ (2 * v) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ 2 * v by omega)
  have hPLarge : 16 * 2 ^ r ≤ P := by
    dsimp only [P]
    rw [Nat.pow_add, Nat.mul_comm (2 ^ r)]
    exact Nat.mul_le_mul_right _ h16
  have hr : 6 ≤ r := by
    have h := Nat.mul_le_mul_left 4 hPLarge
    rw [← Nat.mul_assoc] at h
    have hpower : 64 * 2 ^ r < 5 * 3 ^ r := Nat.lt_of_le_of_lt h hPSmall
    by_cases hlow : 6 ≤ r
    · exact hlow
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hpower
  have he : Q * 2 ^ (i + v) - A * 2 ^ i = e := by
    change Q * 2 ^ (i + v) - A * 2 ^ i = (P - A) * 2 ^ i
    rw [Nat.sub_mul, hPQ, Nat.pow_add]
    congr 1
    ac_rfl
  change 6 ≤ r ∧ Q < A ∧
    0 < Q * 2 ^ (i + v) - A * 2 ^ i ∧ Q * 2 ^ (i + v) - A * 2 ^ i < A - Q
  rw [he]
  exact ⟨hr, hQLt, Nat.mul_pos hdpos (Nat.pow_pos (by decide)), by omega⟩

end PowerCliqueWindow
