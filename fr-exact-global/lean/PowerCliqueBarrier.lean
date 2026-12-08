import PowerCliqueAmplify
import PowerCliqueCoverage
import PowerCliqueHigh
import PowerCliqueLift
import PowerCliquePeriod

namespace PowerCliqueBarrier

open PowerCliqueWQO PowerCliqueWQO.Sym PowerCliqueCoverage
open PowerCliqueLift (Parity Follows step)

private def parityBit : Parity → Bool
  | .odd => true
  | .even => false

private theorem toGuarded {ps : List Parity} {x y : Nat} (run : Follows ps x y) :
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

private theorem follows_split (ps qs : List Parity) {x y : Nat}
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

private theorem marked_at_seed (i a B r v s y : Nat)
    (hi : 10 ≤ i) (hs : s ≤ 5) (hr : 6 ≤ r) (ha : r ≤ a) (bound : B < 2 ^ a)
    (run : Follows (List.replicate r .odd ++ List.replicate v .even) (2 ^ a * 2 ^ i + B) y)
    (rule : Rule) (visit : rule = boundaryRule (seedSweep s).carry ∨ rule ∈ (seedSweep s).trace) :
    MarkedStep rule (closed (encode (2 ^ a * 2 ^ i + B))) (closed (encode y)) := by
  let rest := List.replicate (r - s - 1) Parity.odd ++ List.replicate v Parity.even
  have splitRun : Follows (List.replicate s Parity.odd ++ Parity.odd :: rest)
      (2 ^ a * 2 ^ i + B) y := by
    have length : r = s + (r - s - 1 + 1) := by omega
    rw [length, ← List.replicate_append_replicate,
      List.replicate_succ, List.append_assoc] at run
    exact run
  obtain ⟨z, first, after⟩ := follows_split _ _ splitRun
  obtain ⟨_, odd, last⟩ := after
  have affine := oddPrefixAffine s (2 ^ a * 2 ^ i + B) z first
  obtain ⟨k, lo, loBound, isolated⟩ :=
    PowerCliqueHigh.isolatedForm i a s B z hi hs (by omega) bound odd affine
  have mark := isolatedPower_marked s k lo loBound rule visit
  have next : step z = (3 * z + 1) / 2 := by simp [step, odd]
  have middle : MarkedStep rule (closed (encode z)) (closed (encode (step z))) := by
    rw [next, isolated]
    exact mark
  exact (middle.prepend (toGuarded first).path).append (toGuarded last).path

private theorem seed_le_five {s : Nat} (h : s ∈ seeds) : s ≤ 5 := by
  simp [seeds] at h
  omega

/-- Each of the eleven rule types occurs in the canonically rewritten orbit
provided by a sufficiently wide odd-then-even lift. -/
theorem marked_of_block (i a B r v y : Nat)
    (hi : 10 ≤ i) (hr : 6 ≤ r) (hv : 0 < v) (ha : r ≤ a) (bound : B < 2 ^ a)
    (run : Follows (List.replicate r .odd ++ List.replicate v .even) (2 ^ a * 2 ^ i + B) y)
    (rule : Rule) (ruleMem : rule ∈ rules) :
    MarkedStep rule (closed (encode (2 ^ a * 2 ^ i + B))) (closed (encode y)) := by
  have evenHit : MarkedStep ([f, R], [R]) (closed (encode (2 ^ a * 2 ^ i + B))) (closed (encode y)) := by
    apply Marked.toMarkedStep (b := false)
    apply (toGuarded run).marked
    exact List.mem_map.mpr ⟨.even,
      List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩), rfl⟩
  have oddHit : MarkedStep ([t, R], [d2, R]) (closed (encode (2 ^ a * 2 ^ i + B))) (closed (encode y)) := by
    apply Marked.toMarkedStep (b := true)
    apply (toGuarded run).marked
    exact List.mem_map.mpr ⟨.odd,
      List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩), rfl⟩
  have internal (b : Bool) (c : Carry) :
      MarkedStep (internalRule b c) (closed (encode (2 ^ a * 2 ^ i + B))) (closed (encode y)) := by
    obtain ⟨s, seed, hit⟩ := seedInternalCoverage b c
    exact marked_at_seed i a B r v s y hi (seed_le_five seed) hr ha bound run _ (.inr hit)
  have boundary (c : Carry) :
      MarkedStep (boundaryRule c) (closed (encode (2 ^ a * 2 ^ i + B))) (closed (encode y)) := by
    obtain ⟨s, seed, hit⟩ := seedBoundaryCoverage c
    apply marked_at_seed i a B r v s y hi (seed_le_five seed) hr ha bound run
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

/-- Arithmetic input from the slope selection argument. Here v is a positive
multiple of d and e is the positive deficit of the multiplicative slope. -/
def SlopeGaps : Prop :=
  ∀ i d : Nat, 10 ≤ i → 0 < d → ∃ h r : Nat, 0 < h ∧ 6 ≤ r ∧
    let v := h * d
    let e := 2 ^ (r + v) * 2 ^ (i + v) - 3 ^ r * 2 ^ i
    2 ^ (r + v) < 3 ^ r ∧ 0 < e ∧ e < 3 ^ r - 2 ^ (r + v)

/-- Every slope gap yields a pair-dependent common suffix with a marked
occurrence of any chosen Collatz T rule. The same suffix works for all rules. -/
theorem all_rule_hits (gaps : SlopeGaps) (i d : Nat) (hi : 10 ≤ i) (hd : 0 < d) :
    ∃ h a B : Nat, 0 < h ∧ B < 2 ^ a ∧ ∀ rule ∈ rules,
      MarkedStep rule (closed (encode (2 ^ a * 2 ^ i + B)))
        (closed (encode (2 ^ a * 2 ^ (i + h*d) + B))) := by
  obtain ⟨h, r, hpos, hr, gap, epos, elt⟩ := gaps i d hi hd
  let v := h * d
  obtain ⟨p, ppos, period⟩ := PowerCliquePeriod.existsLiftPeriod r v gap
  obtain ⟨a, aLarge, lifted⟩ :=
    PowerCliqueLift.powerOrbitFromPeriod i v r p r gap epos elt ppos period
  dsimp only at lifted
  obtain ⟨bound, run⟩ := lifted
  refine ⟨h, a, _, hpos, bound, ?_⟩
  intro rule ruleMem
  exact marked_of_block i a _ r v _ hi hr (Nat.mul_pos hpos hd) (by omega)
    bound run rule ruleMem

universe u

/-- Direct LR rule removal for any of the eleven rules fails if the arithmetic
slope gaps exist. The WQO comparison determines the initial exponent and stride. -/
theorem no_strict_rule {α : Type u} [Nonempty α]
    (gaps : SlopeGaps) (W : WQO α) (I : Sym → α → α) (lt : α → α → Prop)
    (compatible : ∀ {a b}, lt a b → ¬ W.le b a)
    (mono : WeakMono W I) (strictMono : StrictMono lt I) (weak : WeakRules W I)
    (rule : Rule) (ruleMem : rule ∈ rules)
    (strict : ∀ p, lt (eval I rule.2 p) (eval I rule.1 p)) : False := by
  apply PowerCliqueAmplify.no_marked_multiples W I lt compatible mono strictMono weak rule strict
  intro i d hi hd
  obtain ⟨h, a, B, positive, bound, marked⟩ := all_rule_hits gaps i d hi hd
  exact ⟨h, a, B, positive, bound, marked rule ruleMem⟩

end PowerCliqueBarrier
