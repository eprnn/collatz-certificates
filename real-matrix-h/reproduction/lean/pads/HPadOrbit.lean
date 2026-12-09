import HPadRuns
import HPadTransfer
import HPadValues

namespace CollatzH.Pad

/-- The guarded run starts and ends at the values of the specified words.
The head is unnecessary: the guard is determined by the suffix alone. -/
theorem runs_on_pads {q j : ℕ} (hq : 3 ≤ q) (hj : 1 ≤ j) (k : ℕ) :
    Runs (repeatWord (k * period q) (cycleHistory q))
      (3^(S q j).length * offsetBits (repeatWord k (B q)) + offsetTrits (S q j))
      (offsetTrits (S q (j+k))) := by
  have hjk : 1 ≤ j+k := by omega
  have hs : offsetTrits (S q j) = cVal q j := offsetTrits_tritsOf _ _ (c_lt hq hj)
  have he : offsetTrits (S q (j+k)) = cVal q (j+k) := offsetTrits_tritsOf _ _ (c_lt hq hjk)
  have hlen : (S q j).length = j*ternWidth q := tritsOf_length .. 
  rw [hs, he, hlen]
  have htarget := c_exact (j := j+k) hq hjk
  rw [Nat.add_mul, Nat.add_comm (j*ternWidth q), pow_add] at htarget
  obtain ⟨hsame, hmore⟩ :=
    transfer_identities (repeat_B_exact hq k) (c_exact hq hj) htarget
  apply runs_cycles (u := 3^(j*ternWidth q) * k0 q) hq
  · simpa only [binWidth, Nat.mul_assoc] using hsame
  · simpa only [ternWidth, Nat.mul_assoc] using hmore

end CollatzH.Pad
