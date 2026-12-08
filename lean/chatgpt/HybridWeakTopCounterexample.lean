/-
  A counterexample to the BROAD claim that no core rule of the hybrid W''
  system can be strictly oriented by a weakly monotone natural affine algebra
  for LEFT top rewriting.

  This does not refute a barrier for extended monotone interpretations, or a
  barrier confined to the correctly positioned boundary rules.  The maps for
  i, 0, L, and R below are constant, so they are not strictly monotone.

  No imports, Mathlib, custom axioms, or proof holes.
-/

namespace HybridWeakTopCounterexample

inductive Sym where
  | f | i | d0 | L | R
  deriving DecidableEq, Repr

open Sym

/-- YAH's six-rule hybrid W'' system: f R -> 0 R, plus five structural rules. -/
def rules : List (List Sym × List Sym) :=
  [ ([f, R], [d0, R]),
    ([f, i, i], [i, f]),
    ([i, d0], [d0, i, i, i]),
    ([f, d0], [d0, f]),
    ([L, i], [L, f]),
    ([L, d0], [L, f, i]) ]

/-- The five-rule core obtained by omitting L i -> L f. -/
def coreRules : List (List Sym × List Sym) :=
  [ ([f, R], [d0, R]),
    ([f, i, i], [i, f]),
    ([i, d0], [d0, i, i, i]),
    ([f, d0], [d0, f]),
    ([L, d0], [L, f, i]) ]

/-- Right-to-left evaluation: [a b](x) = I a (I b x). -/
def evalRL (J : Sym → Nat → Nat) : List Sym → Nat → Nat
  | [], x => x
  | s :: ss, x => J s (evalRL J ss x)

def WeakMono (g : Nat → Nat) : Prop :=
  ∀ a b, a ≤ b → g a ≤ g b

/-- f(x) = x+1; every other symbol is the constant-zero function. -/
def coefficients : Sym → Nat × Nat
  | f => (1, 1)
  | _ => (0, 0)

def I (s : Sym) (x : Nat) : Nat :=
  (coefficients s).1 * x + (coefficients s).2

theorem all_maps_affine :
    ∀ s, ∃ a b : Nat, ∀ x, I s x = a * x + b := by
  intro s
  exact ⟨(coefficients s).1, (coefficients s).2, fun _ => rfl⟩

theorem all_maps_weakly_monotone : ∀ s, WeakMono (I s) := by
  intro s a b hab
  cases s <;> simp [I, coefficients] <;> omega

theorem core_subset : ∀ r ∈ coreRules, r ∈ rules := by decide

theorem all_six_rules_weakly_oriented :
    ∀ r ∈ rules, ∀ x, evalRL I r.2 x ≤ evalRL I r.1 x := by
  intro r hr x
  simp [rules] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [evalRL, I, coefficients]

theorem all_five_core_rules_weakly_oriented :
    ∀ r ∈ coreRules, ∀ x, evalRL I r.2 x ≤ evalRL I r.1 x :=
  fun r hr x => all_six_rules_weakly_oriented r (core_subset r hr) x

theorem strict_f0 : ∀ x, evalRL I [d0, f] x < evalRL I [f, d0] x := by
  intro x
  simp [evalRL, I, coefficients]

theorem strict_fii : ∀ x, evalRL I [i, f] x < evalRL I [f, i, i] x := by
  intro x
  simp [evalRL, I, coefficients]

theorem strict_fR : ∀ x, evalRL I [d0, R] x < evalRL I [f, R] x := by
  intro x
  simp [evalRL, I, coefficients]

/-- Strictness survives an arbitrary suffix: this is LEFT top rewriting. -/
theorem strict_f0_at_left_top (suffix : List Sym) (x : Nat) :
    evalRL I ([d0, f] ++ suffix) x < evalRL I ([f, d0] ++ suffix) x := by
  simp [evalRL, I, coefficients]

theorem strict_fii_at_left_top (suffix : List Sym) (x : Nat) :
    evalRL I ([i, f] ++ suffix) x < evalRL I ([f, i, i] ++ suffix) x := by
  simp [evalRL, I, coefficients]

/--
  A fully explicit weakly monotone natural affine counterexample.  It weakly
  orients all six rules globally and strictly orients both internal core rules
  f 0 -> 0 f and f i i -> i f uniformly, including arbitrary right suffixes.
-/
theorem weak_left_top_counterexample :
    (∀ s, ∃ a b : Nat, ∀ x, I s x = a * x + b) ∧
    (∀ s, WeakMono (I s)) ∧
    (∀ r ∈ rules, ∀ x, evalRL I r.2 x ≤ evalRL I r.1 x) ∧
    (∀ suffix x,
      evalRL I ([d0, f] ++ suffix) x < evalRL I ([f, d0] ++ suffix) x) ∧
    (∀ suffix x,
      evalRL I ([i, f] ++ suffix) x < evalRL I ([f, i, i] ++ suffix) x) :=
  ⟨all_maps_affine, all_maps_weakly_monotone, all_six_rules_weakly_oriented,
    strict_f0_at_left_top, strict_fii_at_left_top⟩

end HybridWeakTopCounterexample
