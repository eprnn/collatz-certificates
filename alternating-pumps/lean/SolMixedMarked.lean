import SolMixedPrefix
import SolMixedSourceSweep
import SolMixedFinalSweep
import SolTPumpCoverage

namespace SolMixedMarked
open PowerCliqueWQO PowerCliqueWQO.Sym PowerCliqueCoverage
open PowerCliqueLift (Parity Follows step)
open SolMixedPrefix SolMixedSourceSweep SolMixedFinalSweep

private theorem evenAffine (v x y : Nat) (run : Follows (List.replicate v .even) x y) :
    x = 2 ^ v * y := by
  induction v generalizing x with
  | zero =>
    obtain ⟨eq, _⟩ := run
    simpa using eq
  | succ v ih =>
    obtain ⟨_, even, run⟩ := run
    have hs : step x = x / 2 := by simp [step, even]
    have he : x = 2 * step x := by rw [hs]; omega
    rw [he, ih (step x) run, Nat.pow_succ, Nat.mul_left_comm, Nat.mul_assoc]

private theorem trailingZeros (v : Nat) : valueFrom 0 (List.replicate v false) = 0 := by
  induction v with
  | zero => rfl
  | succ v ih => exact ih

private theorem headPayload (b : Bool) (n : Nat) :
    3 * value (head b n) + (carry b).val = 2 ^ (2*n+offset b+1) - 1 := by
  have := head_value b n
  omega

/-- An arithmetic all-one lift can begin and end at alternating mixed words.
The last odd sweep stops at the single ternary digit, before removing its zero tail. -/
theorem allrules (b : Bool) (n T : Nat) (hn : 10 ≤ n) (hT : 0 < T) :
    ∃ h a B : Nat, 0 < h ∧ B < 2 ^ a ∧ ∀ rule ∈ rules,
      MarkedStep rule (word b n (suffixBits a B)) (word b (n + h*T) (suffixBits a B)) := by
  let i := 2*n + offset b
  let d := 20*T
  have hi : 10 ≤ i := by dsimp [i]; omega
  have hd : 0 < d := by dsimp [d]; omega
  obtain ⟨h, r, hh, hr, hq, hp, hs⟩ := SolTPumpSlopes.slopeGapsAbove i d hi hd
  let v := h*d
  let j := n + (10*h)*T
  have hv : 0 < v := Nat.mul_pos hh hd
  have hbigv : 20 ≤ v := by
    have hm : d ≤ h*d := by
      simpa using Nat.mul_le_mul_right d (show 1 ≤ h by omega)
    change 20*T ≤ h*d at hm
    change 20 ≤ h*d
    omega
  have hrv : 6 ≤ r - 1 := by
    by_cases hlt : r ≤ 6
    · have hsmall : 3 ^ r ≤ 3 ^ 6 := Nat.pow_le_pow_right (by decide) hlt
      have hlarge : 2 ^ 20 ≤ 2 ^ (r+v) := Nat.pow_le_pow_right (by decide) (by omega)
      have hbad : 3 ^ 6 < 2 ^ 20 := by decide
      change 2 ^ (r+v) < 3 ^ r at hq
      omega
    · omega
  have hj : 2*j + offset b = i+v := by
    have hvEq : 2 * ((10*h)*T) = h*d := by
      change 2 * ((10*h)*T) = h*(20*T)
      change 2 * ((10*h)*T) = h*((2*10)*T)
      ac_rfl
    change 2*(n+(10*h)*T)+offset b = 2*n+offset b+h*d
    rw [Nat.mul_add, hvEq]
    omega
  obtain ⟨a, B, ha, hb, run⟩ := SolTPumpLift.tOrbitFromGaps i v r hi hr hv hq hp hs
  have bound : B < 2 ^ a := by omega
  let low := suffixBits a B
  let x := 2 ^ a * (2 ^ (i + 1) - 1) + B
  let y := 2 ^ a * (2 ^ (i + v + 1) - 1) + B
  have lowLength : low.length = a := suffixBits_length _ _
  have lowValue : valueFrom 0 low = B := suffixBits_value _ _ bound
  have beforeRun : Follows
      (List.replicate (r-1) .odd ++ .odd :: List.replicate v .even) x y := by
    have hlen : r-1+1 = r := by omega
    have hsplit : List.replicate r Parity.odd =
        List.replicate (r-1) Parity.odd ++ [Parity.odd] := by
      rw [← show List.replicate 1 Parity.odd = [Parity.odd] by rfl,
        List.replicate_append_replicate, hlen]
    rw [hsplit, List.append_assoc] at run
    exact run
  obtain ⟨z, first, next⟩ := SolTPumpCoverage.follows_split _ _ beforeRun
  obtain ⟨_, odd, last⟩ := next
  have res := evenAffine v (step z) y last
  have hz : z = 2*(z/2)+1 := by omega
  have hsZ : step z = 3*(z/2)+2 := by simp [step, odd]; omega
  let zeros := List.replicate v false
  let tail := low ++ zeros
  have htailLength : tail.length = a+v := by simp [tail, zeros, lowLength]
  have htailValue : valueFrom 0 tail = 2 ^ v * B := by
    change valueFrom 0 (low ++ zeros) = _
    rw [valueFrom_append, lowValue, valueFrom_affine]
    simp [zeros, trailingZeros]
  have hSource : Path (word b n low) (closed (encode x)) := by
    have p := sourceSweep (value (head b n)) (carry b) low (value_positive _)
    rw [encode_value, lowLength, lowValue, headPayload] at p
    exact p
  have finalNumber :
      2 ^ tail.length * (3 * value (head b j) + (carry b).val) + valueFrom 0 tail =
        3*(z/2)+2 := by
    rw [htailLength, htailValue, headPayload, hj, ← hsZ, res, Nat.pow_add]
    dsimp [y]
    rw [Nat.mul_add]
    ac_rfl
  let core := binaryPrefix (head b j) ++ [(carry b).sym] ++ low.map bit
  have hLast : Path (closed (encode z)) (core ++ List.replicate v f ++ [R]) := by
    have p := odd_partial_sweep (value (head b j)) (z/2) (carry b) tail
      (value_positive _) finalNumber
    rw [encode_value, ← hz] at p
    simpa only [tail, zeros, List.map_append, List.map_replicate, bit, core, List.append_assoc] using p
  have donePath : Path (core ++ List.replicate v f ++ [R]) (word b j low) := by
    exact deleteZeros core v
  refine ⟨10*h, a, B, by omega, bound, ?_⟩
  intro rule mem
  by_cases hit : rule = ([f, R], [R])
  · subst rule
    have path := hSource.trans ((SolTPumpCoverage.toGuarded first).path.trans hLast)
    exact (deleteZeros_marked core v hv).prepend path
  · have marked := SolTPumpCoverage.marked_without_even i a B (r-1) z hi hrv
      (by omega) hb first rule mem hit
    exact ((marked.prepend hSource).append hLast).append donePath

#print axioms allrules

end SolMixedMarked
