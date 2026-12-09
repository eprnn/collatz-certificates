namespace MacroSuffixTransport

inductive Letter where
  | B
  | P

abbrev Word := List Letter

open Letter

/-- A rewrite sequence counted by base moves and swaps, in that order. -/
inductive Steps : Word → Word → Nat → Nat → Prop where
  | base (pre : Word) : Steps (pre ++ [B]) (pre ++ [P]) 1 0
  | swap (pre suffix : Word) :
      Steps (pre ++ B :: P :: suffix) (pre ++ P :: B :: suffix) 0 1
  | trans {u v w : Word} {b₁ s₁ b₂ s₂ : Nat} :
      Steps u v b₁ s₁ → Steps v w b₂ s₂ → Steps u w (b₁ + b₂) (s₁ + s₂)

private theorem append_singleton (xs : Word) (a : Letter) (ys : Word) :
    (xs ++ [a]) ++ ys = xs ++ a :: ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

/-- Replacing the leading B of a suffix uses one base move and one swap per
    letter in the rest of that suffix. -/
theorem transport (pre tail : Word) :
    Steps (pre ++ B :: tail) (pre ++ P :: tail) 1 tail.length := by
  induction tail generalizing pre with
  | nil =>
      exact Steps.base pre
  | cons letter tail ih =>
      cases letter with
      | B =>
          have first := ih (pre ++ [B])
          rw [append_singleton, append_singleton] at first
          exact Steps.trans first (Steps.swap pre tail)
      | P =>
          have last := ih (pre ++ [P])
          rw [append_singleton, append_singleton] at last
          have joined := Steps.trans (Steps.swap pre tail) last
          rw [Nat.add_comm 1 tail.length] at joined
          exact joined

#print axioms transport

end MacroSuffixTransport
