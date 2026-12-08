import Mathlib.Order.WellQuasiOrder
import RLPumpBridge

namespace SolRLFiniteTails

open PowerCliqueWQO PowerCliqueWQO.Sym
open RLPumpBridge (evalRL evalRL_append Preserves iter iter_add WeakRulesRL)

universe u

/-- The arithmetic hypothesis can have a different prefix, suffix and gap
    for every requested lower bound, stride, and marked rule. -/
def FiniteTailLinks {m : Nat} (tails : Fin m → Word) : Prop :=
  ∀ start stride, 0 < stride → ∀ r ∈ rules,
    ∃ (i h : Nat) (k : Fin m) (pre : Word), start ≤ i ∧ 0 < h ∧
      MarkedStep r (pre ++ (List.replicate i f ++ tails k))
        (pre ++ (List.replicate (i + h * stride) f ++ tails k))

variable {X : Type u} {W : WQO X} {I : Sym → X → X}

private theorem eval_iter (n : Nat) (x : X) : evalRL I (List.replicate n f) x = iter (I f) n x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, evalRL, iter, ih]

private theorem iterate_mono (mono : Preserves W.le I) (n : Nat) {a b : X} (h : W.le a b) :
    W.le (iter (I f) n a) (iter (I f) n b) := by
  induction n with
  | zero => exact h
  | succ n ih => exact mono f _ _ ih

private theorem forward_stride (mono : Preserves W.le I) {q : X} {a s : Nat}
    (base : W.le (iter (I f) a q) (iter (I f) (a + s) q)) :
    ∀ i, a ≤ i → ∀ h, W.le (iter (I f) i q) (iter (I f) (i + h * s) q) := by
  have move (i : Nat) (ai : a ≤ i) : W.le (iter (I f) i q) (iter (I f) (i + s) q) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ai
    have order : a + n + s = a + s + n := by omega
    rw [order, iter_add _ a n, iter_add _ (a + s) n]
    exact iterate_mono mono n base
  intro i ai h
  induction h with
  | zero => simpa only [Nat.zero_mul, Nat.add_zero] using W.refl (iter (I f) i q)
  | succ h ih =>
    have step := move (i + h * s) (Nat.le_trans ai (Nat.le_add_right _ _))
    exact W.trans ih (by simpa only [Nat.succ_mul, Nat.add_assoc] using step)

private theorem simultaneous_pair [Nonempty X] {m : Nat} (W : WQO X) (seq : Nat → Fin m → X) :
    ∃ a b, a < b ∧ ∀ k, W.le (seq a k) (seq b k) := by
  let _ : IsPreorder X W.le :=
    { refl := W.refl, trans := fun _ _ _ ab bc => W.trans ab bc }
  exact WellQuasiOrdered.pi (r := fun _ : Fin m => W.le) (fun _ => W.goodPair) seq

/-- A finite collection of tails suffices for the unrestricted WQO barrier
    provided it admits growth beyond every lower exponent and along every stride. -/
theorem no_uniform_rule_RL_of_finite_tail_links [Nonempty X]
    (W : WQO X) (I : Sym → X → X) (lt : X → X → Prop)
    (compatible : ∀ {a b}, lt a b → ¬ W.le b a)
    (mono : Preserves W.le I) (strictMono : Preserves lt I) (weak : WeakRulesRL W.le I)
    {m : Nat} (tails : Fin m → Word) (links : FiniteTailLinks tails) :
    ∀ r ∈ rules, ¬ ∀ p, lt (evalRL I r.2 p) (evalRL I r.1 p) := by
  intro r hr strict
  obtain ⟨p⟩ := ‹Nonempty X›
  let q := fun k => evalRL I (tails k) p
  let seq := fun n k => iter (I f) n (q k)
  obtain ⟨a, b, ab, comparisons⟩ := simultaneous_pair W seq
  let stride := b - a
  have pos : 0 < stride := Nat.sub_pos_of_lt ab
  have aPlusStride : a + stride = b := by omega
  obtain ⟨i, h, k, pre, ai, _, _, left, right, before, after⟩ := links a stride pos r hr
  have base : W.le (iter (I f) a (q k)) (iter (I f) (a + stride) (q k)) := by
    rw [aPlusStride]
    exact comparisons k
  have pumped := forward_stride mono base i ai h
  have wordOrder := RLPumpBridge.eval_preserves mono pre pumped
  have cmp : W.le (evalRL I (pre ++ (List.replicate i f ++ tails k)) p)
      (evalRL I (pre ++ (List.replicate (i + h * stride) f ++ tails k)) p) := by
    simp only [evalRL_append, eval_iter, q] at wordOrder ⊢
    exact wordOrder
  have reverse := W.trans (RLPumpBridge.path_weak W.refl W.trans mono weak before p)
    (W.trans cmp (RLPumpBridge.path_weak W.refl W.trans mono weak after p))
  apply compatible (RLPumpBridge.eval_preserves strictMono left (strict (evalRL I right p)))
  simpa only [evalRL_append] using reverse

#print axioms no_uniform_rule_RL_of_finite_tail_links

end SolRLFiniteTails
