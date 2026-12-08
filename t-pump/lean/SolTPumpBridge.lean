import RLPumpBridge
import SolTPumpSlopes
import SolTPumpLift
import SolTPumpCoverage

/- The final marked-path argument follows Astra's published RLPumpBridge.
   This module uses all-ones prefixes and iterates of t. -/

namespace SolTPumpBridge

open PowerCliqueWQO RLPumpBridge
universe u

private theorem value_ones (i : Nat) :
    value (List.replicate i true) = 2 ^ (i + 1) - 1 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [List.replicate_succ', value_snoc, ih, Nat.pow_succ 2 (i+1)]
    change 2 * (2 ^ (i + 1) - 1) + 1 = 2 ^ (i + 1) * 2 - 1
    have := Nat.two_pow_pos (i + 1)
    omega

/-- Deleting the leading one of a Mersenne number leaves exactly i ones. -/
theorem encode_ones (i : Nat) : encode (2 ^ (i + 1) - 1) = List.replicate i true := by
  rw [← value_ones, encode_value]

theorem eval_ones {X : Type u} (I : Sym → X → X) (i : Nat) (q : X) :
    evalRL I ((encode (2 ^ (i + 1) - 1)).map bit) q = iter (I .t) i q := by
  rw [encode_ones]
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (I .t) ih

theorem close_ones {X : Type u} (I : Sym → X → X) (i a B : Nat)
    (bound : B < 2 ^ a) (p : X) :
    evalRL I (closed (encode (2 ^ a * (2 ^ (i + 1) - 1) + B))) p =
      I .L (iter (I .t) i (evalRL I ((suffixBits a B).map bit ++ [.R]) p)) := by
  have positive : 0 < 2 ^ (i + 1) - 1 := by
    rw [← value_ones]
    exact value_positive _
  rw [encode_append_suffix _ _ _ positive bound, closed_append, evalRL_append]
  simp only [binaryPrefix, evalRL, eval_ones]

/-- A fixed comparison of t-iterates on all suffix states suffices. -/
theorem no_uniform_rule {X : Type u} [Nonempty X] (le lt : X → X → Prop) (I : Sym → X → X)
    (refl : ∀ a, le a a) (trans : ∀ {a b c}, le a b → le b c → le a c)
    (compatible : ∀ {a b}, lt a b → ¬ le b a)
    (mono : Preserves le I) (strictMono : Preserves lt I) (weak : WeakRulesRL le I)
    (K T : Nat) (hT : 0 < T)
    (pump : ∀ x, le (iter (I .t) K x) (iter (I .t) (K + T) x)) :
    ∀ rule ∈ rules, ¬ ∀ p, lt (evalRL I rule.2 p) (evalRL I rule.1 p) := by
  intro rule hrule strict
  obtain ⟨p⟩ := ‹Nonempty X›
  let i := K + 10
  have hi : 10 ≤ i := by dsimp [i]; omega
  have shift : ∀ n x, le (iter (I .t) (K + n) x) (iter (I .t) (K + n + T) x) := by
    intro n x
    induction n with
    | zero => simpa using pump x
    | succ n ih =>
      have e : K + (n + 1) + T = (K + n + T) + 1 := by omega
      rw [e]
      exact mono .t _ _ ih
  have multiples : ∀ h x, le (iter (I .t) i x) (iter (I .t) (i + h * T) x) := by
    intro h x
    induction h with
    | zero => simpa using refl (iter (I .t) i x)
    | succ h ih =>
      apply trans ih
      have step := shift (10 + h * T) x
      simpa only [i, Nat.succ_mul, Nat.add_assoc] using step

  obtain ⟨h, r, hh, hr, hq, hpos, hsmall⟩ := SolTPumpSlopes.slopeGapsAbove i T hi hT
  let v := h * T
  have hv : 0 < v := Nat.mul_pos hh hT
  obtain ⟨a, B, ha, hb, run⟩ := SolTPumpLift.tOrbitFromGaps i v r hi hr hv hq hpos hsmall
  have marked := SolTPumpCoverage.marked_ones_block i a B r v hi hr ha hv hb run rule hrule
  obtain ⟨_, left, right, before, after⟩ := marked
  have bound : B < 2 ^ a := by omega
  let q := evalRL I ((suffixBits a B).map bit ++ [.R]) p
  have comparison := mono .L _ _ (multiples h q)
  have compareWords : le
      (evalRL I (closed (encode (2 ^ a * (2 ^ (i + 1) - 1) + B))) p)
      (evalRL I (closed (encode (2 ^ a * (2 ^ (i + v + 1) - 1) + B))) p) := by
    simpa only [close_ones I _ _ _ bound p, v] using comparison
  have reverse := trans (path_weak refl trans mono weak before p)
                    (trans compareWords (path_weak refl trans mono weak after p))
  apply compatible (eval_preserves strictMono left (strict (evalRL I right p)))
  simpa only [evalRL_append] using reverse

#print axioms encode_ones
#print axioms close_ones
#print axioms no_uniform_rule

end SolTPumpBridge
