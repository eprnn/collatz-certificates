import HPadSpec
import HPadSpelling
import HPadValues

/-! Fixed widths make the value recurrence an equality of ternary words,
including any leading zeros. -/
namespace CollatzH.Pad

theorem h11_spelling {q j : ℕ} (hq : 3 ≤ q) (hj : 1 ≤ j) : SpellingClaim q j := by
  have offsetS {i : ℕ} (hi : 1 ≤ i) : offsetTrits (S q i) = cVal q i :=
    offsetTrits_tritsOf _ _ (c_lt hq hi)
  have offsetP : offsetTrits (P q) = pVal q := offsetTrits_tritsOf _ _ (p_lt hq)
  refine ⟨k0_pos hq, k0_lt hq, c_pos hq hj, c_lt hq hj, c_exact hq hj,
    tritsOf_length .., offsetS hj, ?_, ?_, ?_⟩
  · apply offsetTrits_injective_of_length
    · simp [S, P, Nat.succ_mul, Nat.add_comm]
    · rw [offsetS (by omega), offsetTrits_append, offsetP, offsetS hj]
      simpa only [S, tritsOf_length] using c_succ hq hj
  · unfold P
    rw [p_floor hq]
  · unfold B
    rw [b_floor hq]

#print axioms h11_spelling

end CollatzH.Pad
