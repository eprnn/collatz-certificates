import PowerCliqueInfinite
import PowerCliqueSlopes

namespace PowerCliqueTrace

open PowerCliqueWQO PowerCliqueWQO.Sym PowerCliqueCoverage
open PowerCliqueLift (Parity Follows step)

private def rightPair : Parity → Rule
  | .even => ([f, R], [R])
  | .odd => ([t, R], [d2, R])

private def stepTrace : Parity → Nat → List Rule
  | .even, _ => [rightPair .even]
  | .odd, x => oddTrace (encode (x / 2))

/-- The canonical rewrite trace is determined by the parity word and initial
integer. Odd steps use the right boundary, carry sweep, and left boundary. -/
def canonicalTrace : List Parity → Nat → List Rule
  | [], _ => []
  | p :: ps, x => stepTrace p x ++ canonicalTrace ps (step x)

private theorem encode_parity (b : Bool) (x : Nat) (large : 1 < x)
    (parity : x % 2 = b.toNat) :
    encode x = encode (x / 2) ++ [b] := by
  have large' : 2 ≤ x := large
  rw [encode, ite_eq_left large', parity]
  cases b <;> rfl

private theorem traced_step (p : Parity) (x : Nat) (large : 1 < x)
    (parity : x % 2 = (if p = .even then 0 else 1)) :
    Traced (stepTrace p x) (closed (encode x)) (closed (encode (step x))) := by
  let w := encode (x / 2)
  cases p with
  | even =>
    have even : x % 2 = 0 := by simpa using parity
    have source := encode_parity false x large even
    have target : step x = x / 2 := by simp [step, even]
    have traced := Traced.snoc (binaryPrefix w) [] (Traced.nil _) (right_rule false)
    rw [source, target]
    simpa [stepTrace, rightPair, w, closed, binaryPrefix, bit, rightOutput, List.append_assoc]
      using traced
  | odd =>
    have odd : x % 2 = 1 := by simpa using parity
    have source := encode_parity true x large odd
    have target : step x = 3 * value w + 2 := by
      have valueW : value w = x / 2 := value_encode _ (by omega)
      rw [valueW]
      simp [step, odd]
      omega
    rw [source, target]
    exact oddTrace_traced w

theorem canonicalTrace_traced {ps : List Parity} {x y : Nat} (run : Follows ps x y) :
    Traced (canonicalTrace ps x) (closed (encode x)) (closed (encode y)) := by
  induction ps generalizing x with
  | nil =>
    obtain ⟨rfl, _⟩ := run
    exact Traced.nil _
  | cons p ps ih =>
    cases p <;>
      obtain ⟨large, parity, tail⟩ := run <;>
      exact (traced_step _ _ large (by simpa using parity)).trans (ih tail)

private theorem trace_split (ps qs : List Parity) {x y : Nat}
    (run : Follows (ps ++ qs) x y) :
    ∃ z, Follows ps x z ∧ Follows qs z y ∧
      canonicalTrace (ps ++ qs) x = canonicalTrace ps x ++ canonicalTrace qs z := by
  induction ps generalizing x with
  | nil =>
    have large : 1 < x := by cases qs with
      | nil => exact run.2
      | cons q qs => cases q <;> exact run.1
    exact ⟨x, ⟨rfl, large⟩, run, rfl⟩
  | cons p ps ih =>
    cases p <;>
      obtain ⟨large, parity, tail⟩ := run <;>
      obtain ⟨z, first, last, eq⟩ := ih tail <;>
      exact ⟨z, ⟨large, parity, first⟩, last, by
        simp only [List.cons_append, canonicalTrace, eq, List.append_assoc]⟩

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

private theorem seed_occurs (i a B r v s y : Nat)
    (hi : 10 ≤ i) (hs : s ≤ 5) (hr : 6 ≤ r) (ha : r ≤ a) (bound : B < 2 ^ a)
    (run : Follows (List.replicate r .odd ++ List.replicate v .even) (2 ^ a * 2 ^ i + B) y)
    (rule : Rule) (visit : rule = boundaryRule (seedSweep s).carry ∨ rule ∈ (seedSweep s).trace) :
    rule ∈ canonicalTrace (List.replicate r .odd ++ List.replicate v .even) (2 ^ a * 2 ^ i + B) := by
  let rest := List.replicate (r - s - 1) Parity.odd ++ List.replicate v Parity.even
  have split : List.replicate r .odd ++ List.replicate v .even =
      List.replicate s Parity.odd ++ Parity.odd :: rest := by
    have length : r = s + (r - s - 1 + 1) := by omega
    rw [length, ← List.replicate_append_replicate, List.replicate_succ, List.append_assoc]
    rfl
  rw [split] at run ⊢
  obtain ⟨z, first, after, traceEq⟩ := trace_split _ _ run
  obtain ⟨_, odd, _⟩ := after
  have affine := oddPrefixAffine s (2 ^ a * 2 ^ i + B) z first
  obtain ⟨k, lo, loBound, isolated⟩ :=
    PowerCliqueHigh.isolatedForm i a s B z hi hs (by omega) bound odd affine
  obtain ⟨_, boundary, internal⟩ := oddTrace_isolatedPower s k lo loBound
  have half : z / 2 = 2 ^ (k + 2) * 3 ^ s + lo := by omega
  rw [traceEq]
  apply List.mem_append_right
  change rule ∈ oddTrace (encode (z / 2)) ++ canonicalTrace rest (step z)
  rw [half]
  apply List.mem_append_left
  rcases visit with rfl | hit
  · exact boundary
  · exact internal rule hit

private theorem seed_le_five {s : Nat} (h : s ∈ seeds) : s ≤ 5 := by
  simp [seeds] at h
  omega

private theorem right_occurs (p : Parity) (ps : List Parity) (x : Nat) (mem : p ∈ ps) :
    rightPair p ∈ canonicalTrace ps x := by
  induction ps generalizing x with
  | nil => simp at mem
  | cons head ps ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · apply List.mem_append_left
      cases p <;> simp [stepTrace, rightPair, oddTrace]
    · exact List.mem_append_right _ (ih _ tail)

/-- Every rule occurs in the same canonical rewrite trace of the guarded block. -/
theorem one_trace_of_block (i a B r v y : Nat)
    (hi : 10 ≤ i) (hr : 6 ≤ r) (hv : 0 < v) (ha : r ≤ a) (bound : B < 2 ^ a)
    (run : Follows (List.replicate r .odd ++ List.replicate v .even) (2 ^ a * 2 ^ i + B) y) :
    let rs := canonicalTrace (List.replicate r .odd ++ List.replicate v .even) (2 ^ a * 2 ^ i + B)
    Traced rs (closed (encode (2 ^ a * 2 ^ i + B))) (closed (encode y)) ∧
      ∀ rule ∈ rules, rule ∈ rs := by
  dsimp only
  refine ⟨canonicalTrace_traced run, ?_⟩
  let ps := List.replicate r Parity.odd ++ List.replicate v Parity.even
  have internal (b : Bool) (c : Carry) : internalRule b c ∈ canonicalTrace ps (2 ^ a * 2 ^ i + B) := by
    obtain ⟨s, seed, hit⟩ := seedInternalCoverage b c
    exact seed_occurs i a B r v s y hi (seed_le_five seed) hr ha bound run _ (.inr hit)
  have boundary (c : Carry) : boundaryRule c ∈ canonicalTrace ps (2 ^ a * 2 ^ i + B) := by
    obtain ⟨s, seed, hit⟩ := seedBoundaryCoverage c
    exact seed_occurs i a B r v s y hi (seed_le_five seed) hr ha bound run _
      (.inl (congrArg boundaryRule hit.symm))
  intro rule mem
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply right_occurs .even
    exact List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩)
  · apply right_occurs .odd
    exact List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩)
  · exact internal false .zero
  · exact internal false .one
  · exact internal false .two
  · exact internal true .zero
  · exact internal true .one
  · exact internal true .two
  · exact boundary .zero
  · exact boundary .one
  · exact boundary .two

/-- A strictly increasing sequence of powers of two links every forward pair
by a guarded orbit and one canonical rewrite trace containing all eleven rules. -/
theorem infinite_linked_powers_one_trace :
    ∃ e : Nat → Nat, (∀ u v, u < v → e u < e v) ∧ ∀ u v, u < v →
      ∃ r a B, 6 ≤ r ∧ r < a ∧ B < 2 ^ a ∧
        let ps := List.replicate r Parity.odd ++ List.replicate (e v - e u) Parity.even
        let x := 2 ^ a * 2 ^ (e u) + B
        let y := 2 ^ a * 2 ^ (e v) + B
        let rs := canonicalTrace ps x
        Follows ps x y ∧ Traced rs (closed (encode x)) (closed (encode y)) ∧
          ∀ rule ∈ rules, rule ∈ rs := by
  obtain ⟨e, increasing, linked⟩ :=
    PowerCliqueInfinite.infinite_linked_powers PowerCliqueSlopes.slopeGaps
  have eLarge (n : Nat) : n ≤ e n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.lt_of_le_of_lt ih (increasing n (n + 1) (by omega))
  refine ⟨fun n => e (n + 10), fun u v uv => increasing _ _ (by omega), ?_⟩
  intro u v uv
  obtain ⟨r, a, B, hr, aLarge, bound, run, _⟩ := linked (u + 10) (v + 10) (by omega)
  have fromLarge : 10 ≤ e (u + 10) := Nat.le_trans (by omega) (eLarge (u + 10))
  have delta : 0 < e (v + 10) - e (u + 10) :=
    Nat.sub_pos_of_lt (increasing _ _ (by omega))
  exact ⟨r, a, B, hr, aLarge, bound, run,
    one_trace_of_block _ _ _ _ _ _ fromLarge hr delta (by omega) bound run⟩

end PowerCliqueTrace
