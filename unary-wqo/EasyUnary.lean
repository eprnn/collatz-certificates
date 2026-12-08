import UnaryBarrier

/-! Yolcu, Aaronson and Heule, Example 3.3, four-rule system W. -/
namespace EasyUnary

open MatrixBarriers ZantemaZ ZSym UnaryBarrier

def turn : Rule ZSym := ([u1, h, b], [u1, t, b])

def rules : SRS ZSym := [rZ_h11, turn, rZ_1t, rZ_bt]

/-- A context rewrite with its exact list of rule labels. -/
inductive Trace : List (Rule ZSym) → List ZSym → List ZSym → Prop where
  | nil (u) : Trace [] u u
  | cons {r rs u v w} : Step rules r u v → Trace rs v w → Trace (r :: rs) u w

private theorem Trace.append {rs ss u v w} (a : Trace rs u v) (b : Trace ss v w) :
    Trace (rs ++ ss) u w := by
  induction a with
  | nil => exact b
  | cons s _ ih => exact .cons s (ih b)

private theorem Trace.rew {rs u v} (a : Trace rs u v) : Rew rules u v := by
  induction a with
  | nil => exact .refl _
  | cons s _ ih => exact .step s ih

private theorem Trace.marked {r rs u v} (a : Trace rs u v) (mem : r ∈ rs) :
    RewWith rules r u v := by
  induction a with
  | nil => simp at mem
  | cons step tail ih =>
    rcases List.mem_cons.mp mem with rfl | inTail
    · exact ⟨_, _, .refl _, step, tail.rew⟩
    · obtain ⟨x, y, pre, mark, post⟩ := ih inTail
      exact ⟨x, y, .step step pre, mark, post⟩

/- The two sweeps adapt the inductions in ZantemaZ.z_push_h and ZantemaZ.z_push_t
   from CollatzLandZBarriers to record every step label. -/
private theorem sweepH (m : Nat) (p q : List ZSym) :
    Trace (List.replicate m rZ_h11)
      (p ++ [h] ++ List.replicate (2 * m) u1 ++ q)
      (p ++ List.replicate m u1 ++ [h] ++ q) := by
  induction m generalizing p with
  | zero => simp; exact .nil _
  | succ m ih =>
    rw [List.replicate_succ (n := m) (a := rZ_h11)]
    apply Trace.cons (v := (p ++ [u1]) ++ [h] ++ List.replicate (2 * m) u1 ++ q)
    · refine ⟨by simp [rules], p, List.replicate (2 * m) u1 ++ q, ?_, ?_⟩
      · rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
        simp [List.replicate_succ, rZ_h11, List.append_assoc]
      · simp [rZ_h11, List.append_assoc]
    · simpa only [List.replicate_succ, List.append_assoc, List.cons_append, List.nil_append]
        using ih (p ++ [u1])

private theorem sweepT (m : Nat) (p q : List ZSym) :
    Trace (List.replicate m rZ_1t)
      (p ++ List.replicate m u1 ++ [t] ++ q)
      (p ++ [t] ++ List.replicate (3 * m) u1 ++ q) := by
  induction m generalizing q with
  | zero => simp; exact .nil _
  | succ m ih =>
    rw [List.replicate_succ (n := m) (a := rZ_1t)]
    apply Trace.cons (v := p ++ List.replicate m u1 ++ [t] ++ ([u1,u1,u1] ++ q))
    · refine ⟨by simp [rules], p ++ List.replicate m u1, q, ?_, ?_⟩
      · rw [List.replicate_succ']
        simp [rZ_1t, List.append_assoc]
      · simp [rZ_1t, List.append_assoc]
    · rw [show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by omega]
      simpa only [List.replicate_succ', List.append_assoc, List.cons_append, List.nil_append]
        using ih ([u1,u1,u1] ++ q)

/-- In this single derivation the rule counts are exactly m, 1, m, 1 in order. -/
theorem literalPath (m : Nat) (hm : 1 ≤ m) :
    Trace (List.replicate m rZ_h11 ++ [turn] ++ List.replicate m rZ_1t ++ [rZ_bt])
      (wrapped [b,h] [b] u1 (2 * m)) (wrapped [b,h] [b] u1 (3 * m)) := by
  have turnStep : Step rules turn
      ([b] ++ List.replicate m u1 ++ [h] ++ [b])
      ([b] ++ List.replicate m u1 ++ [t] ++ [b]) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    refine ⟨by simp [rules], [b] ++ List.replicate k u1, [], ?_, ?_⟩ <;>
      simp [List.replicate_succ', turn, List.append_assoc]
  have reset : Step rules rZ_bt
      ([b] ++ [t] ++ List.replicate (3 * m) u1 ++ [b])
      (wrapped [b,h] [b] u1 (3 * m)) :=
    ⟨by simp [rules], [], List.replicate (3 * m) u1 ++ [b], rfl, rfl⟩
  exact (((sweepH m [b] [b]).append (.cons turnStep (.nil _))).append
    (sweepT m [b] [b])).append (.cons reset (.nil _))

theorem allMarked (m : Nat) (hm : 1 ≤ m) (r : Rule ZSym) (hr : r ∈ rules) :
    RewWith rules r (wrapped [b,h] [b] u1 (2 * m)) (wrapped [b,h] [b] u1 (3 * m)) := by
  apply (literalPath m hm).marked
  have hpos : m ≠ 0 := by omega
  simpa [rules, hpos, or_assoc] using hr

theorem noStrictRule {X : Type} [Nonempty X] (d : Direction) (W : OrderData X)
    (good : Good W) (I : ZSym → X → X) (M : Model d rules W I)
    (r : Rule ZSym) (hr : r ∈ rules) : ¬ ∀ x, W.lt (eval d I r.2 x) (eval d I r.1 x) := by
  apply no_unary M good [b,h] [b] u1 r
  intro i t ht
  let m := t * (i + 1)
  have bound : i + 1 ≤ m := Nat.le_mul_of_pos_left _ ht
  refine ⟨2 * m, i + 1, by omega, ?_⟩
  rw [show 2 * m + t * (i + 1) = 3 * m by change 2 * m + m = 3 * m; omega]
  exact allMarked m (by omega) r hr

#print axioms literalPath
#print axioms allMarked
#print axioms noStrictRule
end EasyUnary
