import PowerCliqueAmplify
import PowerCliqueLift
import PowerCliquePeriod
import PowerCliqueSlopes

namespace PowerCliqueWeakTop

open PowerCliqueWQO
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

private theorem parityHits (i d : Nat) (hi : 10 ≤ i) (hd : 0 < d) (b : Bool) :
    ∃ h a B : Nat, B < 2 ^ a ∧
      Marked b (closed (encode (2 ^ a * 2 ^ i + B)))
        (closed (encode (2 ^ a * 2 ^ (i + h * d) + B))) := by
  obtain ⟨h, r, hpos, hr, gap, epos, elt⟩ := PowerCliqueSlopes.slopeGaps i d hi hd
  let v := h * d
  have hv : 0 < v := Nat.mul_pos hpos hd
  obtain ⟨p, ppos, period⟩ := PowerCliquePeriod.existsLiftPeriod r v gap
  obtain ⟨a, _, lifted⟩ :=
    PowerCliqueLift.powerOrbitFromPeriod i v r p r gap epos elt ppos period
  dsimp only at lifted
  obtain ⟨bound, run⟩ := lifted
  refine ⟨h, a, _, bound, (toGuarded run).marked ?_⟩
  apply List.mem_map.mpr
  cases b with
  | false =>
    exact ⟨.even, List.mem_append_right _
      (List.mem_replicate.mpr ⟨Nat.ne_of_gt hv, rfl⟩), rfl⟩
  | true =>
    exact ⟨.odd, List.mem_append_left _
      (List.mem_replicate.mpr ⟨by omega, rfl⟩), rfl⟩

universe u

/-- At every initial state, each terminal rule has a reversible comparison
at some state reached by reading a prefix of the form `L` followed by binary
digits. The prefix occurs in a guarded run with the chosen terminal rule. -/
theorem exists_right_comparison_at {α : Type u} (W : WQO α) (I : Sym → α → α)
    (mono : WeakMono W I) (weak : WeakRules W I) (p : α) (b : Bool) :
    ∃ u : Bits,
      W.le (eval I [bit b, Sym.R] (eval I (binaryPrefix u) p))
        (eval I (rightOutput b) (eval I (binaryPrefix u) p)) := by
  obtain ⟨i, d, hi, hd, good⟩ := PowerCliqueAmplify.prefix_multiples W I mono p 10
  obtain ⟨h, a, B, bound, u, before, after⟩ := parityHits i d hi hd b
  let suffix := (suffixBits a B).map bit ++ [Sym.R]
  have comparison := eval_mono mono suffix (good h)
  have extend (n : Nat) :
      eval I (closed (encode (2 ^ a * 2 ^ n + B))) p =
        eval I suffix (PowerCliqueAmplify.prefixAt I p n) := by
    rw [encode_append_suffix _ _ _ (Nat.two_pow_pos n) bound, closed_append, eval_append]
    rfl
  rw [← extend _, ← extend _] at comparison
  have reverse := W.trans (path_weak mono weak before p)
                    (W.trans comparison (path_weak mono weak after p))
  exact ⟨u, by simpa only [eval_append] using reverse⟩

/-- Uniform strictness fails on the reachable binary-prefix states from any
fixed initial state. -/
theorem no_uniform_right_drop_at {α : Type u} (W : WQO α) (I : Sym → α → α)
    (mono : WeakMono W I) (weak : WeakRules W I) (p : α) (b : Bool) :
    ¬ ∀ u, DropsAt W I b p u := by
  intro drops
  obtain ⟨u, comparison⟩ := exists_right_comparison_at W I mono weak p b
  exact drops u comparison

/-- Neither right-boundary rule is uniformly strict on all reachable binary
prefixes, assuming weak symbol monotonicity and weak orientation of all rules. -/
theorem no_uniform_right_drop {α : Type u} [Nonempty α]
    (W : WQO α) (I : Sym → α → α) (mono : WeakMono W I)
    (weak : WeakRules W I) (b : Bool) : ¬ ∀ p u, DropsAt W I b p u := by
  intro drops
  obtain ⟨p⟩ := ‹Nonempty α›
  exact no_uniform_right_drop_at W I mono weak p b (drops p)

end PowerCliqueWeakTop
