import SolMixedMarked

namespace SolMixedComparison

open PowerCliqueWQO RLPumpBridge SolMixedPrefix
universe u

/-- A fixed comparison of iterates of either mixed block excludes uniform
strictness of each original rule in a globally weak orientation. -/
theorem no_uniform_rule {X : Type u} [Nonempty X] (le lt : X → X → Prop) (I : Sym → X → X)
    (refl : ∀ a, le a a) (trans : ∀ {a b c}, le a b → le b c → le a c)
    (compatible : ∀ {a b}, lt a b → ¬ le b a)
    (mono : Preserves le I) (strictMono : Preserves lt I) (weak : WeakRulesRL le I)
    (b : Bool) (K T : Nat) (hT : 0 < T)
    (pump : ∀ x, le (iter (blockMap I b) K x) (iter (blockMap I b) (K + T) x)) :
    ∀ rule ∈ rules, ¬ ∀ p, lt (evalRL I rule.2 p) (evalRL I rule.1 p) := by
  intro rule hrule strict
  obtain ⟨p⟩ := ‹Nonempty X›
  let F := blockMap I b
  have monoF : ∀ {x y}, le x y → le (F x) (F y) :=
    fun h => eval_preserves mono ((pair b).map bit) h
  let i := K + 10
  have hi : 10 ≤ i := by dsimp [i]; omega
  have shift : ∀ n x, le (iter F (K + n) x) (iter F (K + n + T) x) := by
    intro n x
    induction n with
    | zero => simpa using pump x
    | succ n ih =>
      have e : K + (n + 1) + T = (K + n + T) + 1 := by omega
      rw [e]
      exact monoF ih
  have multiples : ∀ h x, le (iter F i x) (iter F (i + h * T) x) := by
    intro h x
    induction h with
    | zero => simpa using refl (iter F i x)
    | succ h ih =>
      apply trans ih
      have step := shift (10 + h * T) x
      simpa only [i, Nat.succ_mul, Nat.add_assoc] using step
  obtain ⟨h, a, B, _, _, marked⟩ := SolMixedMarked.allrules b i T hi hT
  obtain ⟨_, left, right, before, after⟩ := marked rule hrule
  let low := suffixBits a B
  let q := evalRL I ((carry b).sym :: (low.map bit ++ [.R])) p
  have leadComparison := eval_preserves mono ((lead b).map bit) (multiples h q)
  have comparison := mono .L _ _ leadComparison
  have compareWords : le (evalRL I (word b i low) p) (evalRL I (word b (i + h * T) low) p) := by
    simpa only [word_eval] using comparison
  have reverse := trans (path_weak refl trans mono weak before p)
    (trans compareWords (path_weak refl trans mono weak after p))
  apply compatible (eval_preserves strictMono left (strict (evalRL I right p)))
  simpa only [evalRL_append] using reverse

#print axioms no_uniform_rule

end SolMixedComparison
