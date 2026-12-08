import PowerCliqueAmplify
import PowerCliqueCoverage
import PowerCliqueHigh
import PowerCliqueLift
import PowerCliquePeriod

namespace SolTPumpCoverage

open PowerCliqueWQO PowerCliqueWQO.Sym PowerCliqueCoverage
open PowerCliqueLift (Parity Follows step)

private def parityBit : Parity → Bool
  | .odd => true
  | .even => false

theorem toGuarded {ps : List Parity} {x y : Nat} (run : Follows ps x y) :
    GuardedRun (ps.map parityBit) x y := by
  induction ps generalizing x with
  | nil =>
    obtain ⟨rfl, _⟩ := run
    exact .nil _
  | cons p ps ih =>
    cases p with
    | odd =>
      obtain ⟨large, parity, tail⟩ := run
      have eq : step x = shortcut true x := by simp [step, shortcut, parity]
      exact .cons large parity (eq ▸ ih tail)
    | even =>
      obtain ⟨large, parity, tail⟩ := run
      have eq : step x = shortcut false x := by simp [step, shortcut, parity]
      exact .cons large parity (eq ▸ ih tail)

theorem follows_split (ps qs : List Parity) {x y : Nat}
    (run : Follows (ps ++ qs) x y) :
    ∃ z, Follows ps x z ∧ Follows qs z y := by
  induction ps generalizing x with
  | nil =>
    have large : 1 < x := by cases qs with
      | nil => exact run.2
      | cons q qs => cases q <;> exact run.1
    exact ⟨x, ⟨rfl, large⟩, run⟩
  | cons p ps ih =>
    cases p <;>
      obtain ⟨large, parity, tail⟩ := run <;>
      obtain ⟨z, first, last⟩ := ih tail <;>
      exact ⟨z, ⟨large, parity, first⟩, last⟩

private theorem oddPrefixAffine (s x z : Nat)
    (run : Follows (List.replicate s .odd) x z) :
    2 ^ s * (z + 1) = 3 ^ s * (x + 1) := by
  induction s generalizing x with
  | zero =>
    obtain ⟨rfl, _⟩ := run
    rfl
  | succ s ih =>
    obtain ⟨_, parity, tail⟩ := run
    have one : 2 * (step x + 1) = 3 * (x + 1) := by
      simp [step, parity]
      omega
    calc
      2 ^ (s + 1) * (z + 1) = 2 * (2 ^ s * (z + 1)) := by
        rw [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_assoc]
      _ = 2 * (3 ^ s * (step x + 1)) := by rw [ih _ tail]
      _ = 3 ^ (s + 1) * (x + 1) := by
        rw [Nat.mul_left_comm, one, Nat.pow_succ, Nat.mul_assoc]

/-- Two one bits preceding the arbitrary low suffix isolate the high sweep. -/
private theorem isolatedOnes (i a s B X : Nat) (hi : 10 ≤ i) (hs : s ≤ 5)
    (ha : s ≤ a) (hB : B + 1 < 2 ^ a) (hodd : X % 2 = 1)
    (hstate : 2 ^ s * (X + 1) = 3 ^ s * (2 ^ a * (2 ^ (i + 1) - 1) + B + 1)) :
    ∃ k lo : Nat, lo < 2 ^ k ∧
      X = 2 * (2 ^ (k + 2) * (3 ^ s - 1) + 3 * 2 ^ k + lo) + 1 := by
  let k := a + i - (s + 2)
  let high := 2 * (2 ^ (k + 2) * 3 ^ s)
  let C := 2 ^ a - (B + 1)
  have hp3 : 0 < 3 ^ s := Nat.pow_pos (by decide)
  have hhighExp : s + (1 + (k + 2)) = a + (i + 1) := by dsimp [k]; omega
  have hwidthExp : s + (1 + k) = a + (i - 1) := by dsimp [k]; omega
  have hhigh : 2 ^ s * high = 3 ^ s * (2 ^ a * 2 ^ (i + 1)) := by
    calc
      _ = 2 ^ (s + (1 + (k + 2))) * 3 ^ s := by
        rw [Nat.pow_add 2 s, Nat.pow_add 2 1]
        change 2 ^ s * (2 * (2 ^ (k + 2) * 3 ^ s)) =
          (2 ^ s * (2 * 2 ^ (k + 2))) * 3 ^ s
        ac_rfl
      _ = _ := by rw [hhighExp, Nat.pow_add, Nat.mul_comm (3 ^ s)]
  have hwidth : 2 ^ s * (2 * 2 ^ k) = 2 ^ a * 2 ^ (i - 1) := by
    calc
      _ = 2 ^ (s + (1 + k)) := by simp only [Nat.pow_add]
      _ = _ := by rw [hwidthExp, Nat.pow_add]
  have hC : 0 < C := by dsimp [C]; omega
  have hCl : C ≤ 2 ^ a := Nat.sub_le _ _
  have hx : 2 ^ a * (2 ^ (i + 1) - 1) + B + 1 + C = 2 ^ a * 2 ^ (i + 1) := by
    have hexp : 0 < 2 ^ (i + 1) := Nat.pow_pos (by decide)
    have hadd := congrArg (2 ^ a * ·) (Nat.sub_add_cancel (show 1 ≤ 2 ^ (i+1) by omega))
    simp only [Nat.mul_add, Nat.mul_one] at hadd
    dsimp [C]
    omega
  have hstate' : 2 ^ s * (X + 1) + 3 ^ s * C = 2 ^ s * high := by
    rw [hstate, hhigh, ← Nat.mul_add, hx]
  have hsmall : 3 ^ s < 2 ^ (i - 1) :=
    calc
      _ ≤ 3 ^ 5 := Nat.pow_le_pow_right (by decide) hs
      _ < 2 ^ 9 := by decide
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have htail : 3 ^ s * C < 2 ^ s * (2 * 2 ^ k) := by
    rw [hwidth]
    calc
      _ ≤ 3 ^ s * 2 ^ a := Nat.mul_le_mul_left _ hCl
      _ = 2 ^ a * 3 ^ s := Nat.mul_comm _ _
      _ < _ := Nat.mul_lt_mul_of_pos_left hsmall (Nat.pow_pos (by decide))
  have hl : high < X + 1 + 2 * 2 ^ k := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ s)
    rw [Nat.mul_add]
    omega
  have hgt : X + 1 < high := Nat.lt_of_mul_lt_mul_left (a := 2 ^ s)
    (by have := Nat.mul_pos hp3 hC; omega)
  let lowStart := 2 ^ (k + 2) * (3 ^ s - 1) + 3 * 2 ^ k
  have hlow : high = 2 * (lowStart + 2 ^ k) := by
    dsimp [high, lowStart]
    congr 1
    have heq := congrArg (2 ^ (k + 2) * ·) (Nat.sub_add_cancel (show 1 ≤ 3 ^ s by omega))
    simp only [Nat.mul_add, Nat.mul_one] at heq
    have hpow : 2 ^ (k + 2) = 4 * 2 ^ k := by
      rw [Nat.pow_add, Nat.mul_comm]
    omega
  let lo := X / 2 - lowStart
  have hdiv : X = 2 * (X / 2) + 1 := by omega
  have hlo : X / 2 = lowStart + lo := by dsimp [lo]; omega
  refine ⟨k, lo, by omega, ?_⟩
  rw [hlo] at hdiv
  exact hdiv

private def onesSeed (s : Nat) : Sweep := sweep (encode (3 ^ s - 1)) .two
private def seedTimes : List Nat := [1, 2, 5]

private theorem seedInternal (b : Bool) (c : Carry) :
    ∃ s ∈ seedTimes, internalRule b c ∈ (onesSeed s).trace := by
  cases b <;> cases c
  · exact ⟨2, by decide, by simp [onesSeed, encode, sweep, internalRule, push, Carry.sym, bit]⟩
  · exact ⟨2, by decide, by simp [onesSeed, encode, sweep, internalRule, push, Carry.sym, bit]⟩
  · exact ⟨1, by decide, by simp [onesSeed, encode, sweep, internalRule, push, Carry.sym, bit]⟩
  · exact ⟨5, by decide, by simp [onesSeed, encode, sweep, internalRule, push, Carry.sym, bit]⟩
  · exact ⟨5, by decide, by simp [onesSeed, encode, sweep, internalRule, push, Carry.sym, bit]⟩
  · exact ⟨5, by decide, by simp [onesSeed, encode, sweep, internalRule, push, Carry.sym, bit]⟩

private theorem seedBoundary (c : Carry) :
    ∃ s ∈ seedTimes, (onesSeed s).carry = c := by
  cases c
  · exact ⟨2, by decide, by simp [onesSeed, encode, sweep, push]⟩
  · exact ⟨1, by decide, by simp [onesSeed, encode, sweep, push]⟩
  · exact ⟨5, by decide, by simp [onesSeed, encode, sweep, push]⟩

private theorem onesReset (c : Carry) : (sweep [true, true] c).carry = .two := by
  cases c <;> rfl

private theorem isolatedOnesMarked (s k lo : Nat) (hs : 0 < s) (hlo : lo < 2 ^ k)
    (rule : Rule) (visit : rule = boundaryRule (onesSeed s).carry ∨
      rule ∈ (onesSeed s).trace) :
    let highLow := 2 ^ (k + 2) * (3 ^ s - 1) + 3 * 2 ^ k + lo
    MarkedStep rule (closed (encode (2 * highLow + 1)))
      (closed (encode ((3 * (2 * highLow + 1) + 1) / 2))) := by
  dsimp only
  let high := 3 ^ s - 1
  let highLow := 2 ^ (k + 2) * high + 3 * 2 ^ k + lo
  let w := encode highLow
  have hhigh : 0 < high := by
    have h : 3 ^ 1 ≤ 3 ^ s := Nat.pow_le_pow_right (by decide) hs
    dsimp [high]
    omega
  have hpos : 0 < highLow := by
    exact Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos (by decide)) hhigh)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hsource : encode (2 * highLow + 1) = w ++ [true] := by
    change encode (2 ^ 1 * highLow + 1) = encode highLow ++ [true]
    rw [encode_append_suffix highLow 1 1 hpos (by decide)]
    rfl
  have hpeak : highLow = 2 ^ k * (2 ^ 2 * high + 3) + lo := by
    dsimp [highLow]
    rw [Nat.pow_add]
    change (2 ^ k * 4) * high + 3 * 2 ^ k + lo = 2 ^ k * (4 * high + 3) + lo
    rw [Nat.mul_add]
    ac_rfl
  have hmid : encode (2 ^ 2 * high + 3) = encode high ++ [true, true] := by
    rw [encode_append_suffix high 2 3 hhigh (by decide)]
    rfl
  have hw : w = encode high ++ [true, true] ++ suffixBits k lo := by
    dsimp only [w]
    rw [hpeak, encode_append_suffix _ _ _ (by omega) hlo, hmid]
  have htarget : (3 * (2 * highLow + 1) + 1) / 2 = 3 * value w + 2 := by
    change (3 * (2 * highLow + 1) + 1) / 2 = 3 * value (encode highLow) + 2
    rw [value_encode highLow hpos]
    omega
  have hmatch : (sweep w .two).carry = (onesSeed s).carry ∧
      ∀ r ∈ (onesSeed s).trace, r ∈ (sweep w .two).trace := by
    rw [hw, List.append_assoc]
    simp only [sweep_append, onesReset, onesSeed]
    exact ⟨rfl, fun _ h => List.mem_append_right _ h⟩
  change MarkedStep rule (closed (encode (2 * highLow + 1)))
    (closed (encode ((3 * (2 * highLow + 1) + 1) / 2)))
  rw [hsource, htarget]
  apply (oddTrace_traced w).marked
  rcases visit with rfl | hit
  · rw [oddTrace, hmatch.1]
    simp
  · exact List.mem_append_left _ (List.mem_append_right _ (hmatch.2 _ hit))

private theorem marked_at_seed (i a B r v s y : Nat)
    (hi : 10 ≤ i) (hs : s ≤ 5) (hsp : 0 < s) (hr : 6 ≤ r) (ha : r < a)
    (bound : B + 1 < 2 ^ a)
    (run : Follows (List.replicate r .odd ++ List.replicate v .even) (2 ^ a * (2 ^ (i + 1) - 1) + B) y)
    (rule : Rule) (visit : rule = boundaryRule (onesSeed s).carry ∨ rule ∈ (onesSeed s).trace) :
    MarkedStep rule (closed (encode (2 ^ a * (2 ^ (i + 1) - 1) + B))) (closed (encode y)) := by
  let rest := List.replicate (r - s - 1) Parity.odd ++ List.replicate v Parity.even
  have splitRun : Follows (List.replicate s Parity.odd ++ Parity.odd :: rest)
      (2 ^ a * (2 ^ (i + 1) - 1) + B) y := by
    have length : r = s + (r - s - 1 + 1) := by omega
    rw [length, ← List.replicate_append_replicate,
      List.replicate_succ, List.append_assoc] at run
    exact run
  obtain ⟨z, first, after⟩ := follows_split _ _ splitRun
  obtain ⟨_, odd, last⟩ := after
  have affine := oddPrefixAffine s (2 ^ a * (2 ^ (i + 1) - 1) + B) z first
  obtain ⟨k, lo, loBound, isolated⟩ :=
    isolatedOnes i a s B z hi hs (by omega) bound odd affine
  have mark := isolatedOnesMarked s k lo hsp loBound rule visit
  have next : step z = (3 * z + 1) / 2 := by simp [step, odd]
  have middle : MarkedStep rule (closed (encode z)) (closed (encode (step z))) := by
    rw [next, isolated]
    exact mark
  exact (middle.prepend (toGuarded first).path).append (toGuarded last).path

private theorem seed_bounds {s : Nat} (h : s ∈ seedTimes) : 0 < s ∧ s ≤ 5 := by
  simp [seedTimes] at h
  omega

private theorem marked_at_target (i a B r v y : Nat)
    (hi : 10 ≤ i) (hr : 6 ≤ r) (hv : 0 < v) (ha : r < a) (bound : B + 1 < 2 ^ a)
    (run : Follows (List.replicate r .odd ++ List.replicate v .even) (2 ^ a * (2 ^ (i + 1) - 1) + B) y)
    (rule : Rule) (ruleMem : rule ∈ rules) :
    MarkedStep rule (closed (encode (2 ^ a * (2 ^ (i + 1) - 1) + B))) (closed (encode y)) := by
  have evenHit : MarkedStep ([f, R], [R]) (closed (encode (2 ^ a * (2 ^ (i + 1) - 1) + B))) (closed (encode y)) := by
    apply Marked.toMarkedStep (b := false)
    apply (toGuarded run).marked
    exact List.mem_map.mpr ⟨.even,
      List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩), rfl⟩
  have oddHit : MarkedStep ([t, R], [d2, R]) (closed (encode (2 ^ a * (2 ^ (i + 1) - 1) + B))) (closed (encode y)) := by
    apply Marked.toMarkedStep (b := true)
    apply (toGuarded run).marked
    exact List.mem_map.mpr ⟨.odd,
      List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩), rfl⟩
  have internal (b : Bool) (c : Carry) :
      MarkedStep (internalRule b c) (closed (encode (2 ^ a * (2 ^ (i + 1) - 1) + B))) (closed (encode y)) := by
    obtain ⟨s, seed, hit⟩ := seedInternal b c
    exact marked_at_seed i a B r v s y hi (seed_bounds seed).2 (seed_bounds seed).1 hr ha bound run _ (.inr hit)
  have boundary (c : Carry) :
      MarkedStep (boundaryRule c) (closed (encode (2 ^ a * (2 ^ (i + 1) - 1) + B))) (closed (encode y)) := by
    obtain ⟨s, seed, hit⟩ := seedBoundary c
    apply marked_at_seed i a B r v s y hi (seed_bounds seed).2 (seed_bounds seed).1 hr ha bound run
    exact .inl (congrArg boundaryRule hit.symm)
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at ruleMem
  rcases ruleMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact evenHit
  · exact oddHit
  · exact internal false .zero
  · exact internal false .one
  · exact internal false .two
  · exact internal true .zero
  · exact internal true .one
  · exact internal true .two
  · exact boundary .zero
  · exact boundary .one
  · exact boundary .two

/-- The first six odd sweeps already mark the ten rules other than fR. -/
theorem marked_without_even (i a B r y : Nat)
    (hi : 10 ≤ i) (hr : 6 ≤ r) (ha : r < a) (bound : B + 1 < 2 ^ a)
    (run : Follows (List.replicate r .odd) (2 ^ a * (2 ^ (i + 1) - 1) + B) y)
    (rule : Rule) (ruleMem : rule ∈ rules)
    (hne : rule ≠ ([f, R], [R])) :
    MarkedStep rule (closed (encode (2 ^ a * (2 ^ (i + 1) - 1) + B))) (closed (encode y)) := by
  have oddHit : MarkedStep ([t, R], [d2, R]) (closed (encode (2 ^ a * (2 ^ (i + 1) - 1) + B))) (closed (encode y)) := by
    apply Marked.toMarkedStep (b := true)
    apply (toGuarded run).marked
    exact List.mem_map.mpr ⟨.odd,
      List.mem_replicate.mpr ⟨by omega, rfl⟩, rfl⟩
  have internal (b : Bool) (c : Carry) :
      MarkedStep (internalRule b c) (closed (encode (2 ^ a * (2 ^ (i + 1) - 1) + B))) (closed (encode y)) := by
    obtain ⟨s, seed, hit⟩ := seedInternal b c
    exact marked_at_seed i a B r 0 s y hi (seed_bounds seed).2 (seed_bounds seed).1 hr ha bound (by simpa using run) _ (.inr hit)
  have boundary (c : Carry) :
      MarkedStep (boundaryRule c) (closed (encode (2 ^ a * (2 ^ (i + 1) - 1) + B))) (closed (encode y)) := by
    obtain ⟨s, seed, hit⟩ := seedBoundary c
    apply marked_at_seed i a B r 0 s y hi (seed_bounds seed).2 (seed_bounds seed).1 hr ha bound (by simpa using run)
    exact .inl (congrArg boundaryRule hit.symm)
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at ruleMem
  rcases ruleMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hne rfl)
  · exact oddHit
  · exact internal false .zero
  · exact internal false .one
  · exact internal false .two
  · exact internal true .zero
  · exact internal true .one
  · exact internal true .two
  · exact boundary .zero
  · exact boundary .one
  · exact boundary .two

/-- All eleven rules occur as marked steps on the all-one-prefix lift. -/
theorem marked_ones_block (i a B r v : Nat) (hi : 10 ≤ i) (hr : 6 ≤ r)
    (ha : r < a) (hv : 0 < v) (bound : B + 1 < 2 ^ a)
    (run : Follows (List.replicate r .odd ++ List.replicate v .even)
      (2 ^ a * (2 ^ (i + 1) - 1) + B) (2 ^ a * (2 ^ (i + v + 1) - 1) + B)) :
    ∀ rule ∈ rules,
      MarkedStep rule (closed (encode (2 ^ a * (2 ^ (i + 1) - 1) + B)))
        (closed (encode (2 ^ a * (2 ^ (i + v + 1) - 1) + B))) :=
  marked_at_target i a B r v _ hi hr hv ha bound run

#print axioms marked_ones_block

end SolTPumpCoverage
