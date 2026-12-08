import RLPumpResult

namespace RLPumpControls
open RLPumpBridge

def le2 (p q : Nat × Nat) : Prop := p.1 ≤ q.1 ∧ p.2 ≤ q.2
def lt2 (p q : Nat × Nat) : Prop := p.1 < q.1 ∧ p.2 ≤ q.2

def reduceAux (p : Nat × Nat) : Nat × Nat := (p.1+p.2+1, p.2-1)

theorem reduces_monotonically :
    (∀ p q, le2 p q → le2 (reduceAux p) (reduceAux q)) ∧
    (∀ p q, lt2 p q → lt2 (reduceAux p) (reduceAux q)) := by
  constructor <;> intro p q h <;> simp only [le2,lt2,reduceAux] at * <;> omega

theorem auxiliary_after (k : Nat) (p : Nat × Nat) :
    (iter reduceAux k p).2 = p.2-k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (iter reduceAux k p).2-1 = p.2-(k+1)
    rw [ih]
    omega

/-- This nonlinear monotone map escapes the iterate criterion on the very
same HW carrier. Its definition does not supply a Collatz interpretation. -/
theorem no_uniform_pump :
    ∀ K T : Nat, 0<T → ∃ p, ¬ le2 (iter reduceAux K p) (iter reduceAux (K+T) p) := by
  intro K T hp
  refine ⟨(0,K+T),?_⟩
  intro h
  have fail := h.2
  rw [auxiliary_after,auxiliary_after] at fail
  dsimp only at fail
  omega

/-- A natural-polynomial map can need a period exceeding one. -/
theorem swap_needs_period :
    ∀ K : Nat, ∃ p : Nat × Nat, ¬ le2 (iter Prod.swap K p) (iter Prod.swap (K+1) p) := by
  intro K
  have swapPair : ∀ n : Nat, (iter Prod.swap n (0,1) = ((0,1) : Nat × Nat) ∨
                                iter Prod.swap n (0,1) = ((1,0) : Nat × Nat)) := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      change Prod.swap (iter Prod.swap n (0,1)) = _ ∨ Prod.swap (iter Prod.swap n (0,1)) = _
      rcases ih with h|h <;> rw [h] <;> decide
  refine ⟨(0,1),?_⟩
  change ¬ le2 (iter Prod.swap K (0,1)) (Prod.swap (iter Prod.swap K (0,1)))
  rcases swapPair K with h|h <;> rw [h] <;> unfold le2 <;> decide

end RLPumpControls
