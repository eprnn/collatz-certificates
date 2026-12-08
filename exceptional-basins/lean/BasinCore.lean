import GapExact

namespace GapBasin
open Gap

/-- A finite sequence of successful canonical odd sweeps reaching one
(the empty payload). Each successful sweep omits the indicated rule. -/
inductive Stops (r : Nat) : Word → Prop where
  | one : Stops r []
  | step {w v} : next r w = some v → Stops r v → Stops r w

/-- A disjoint start state suppresses acceptance of the empty word. -/
def nonemptyOnly (D : DFA Nat) : DFA Nat where
  start := 0
  final
    | 0 => false
    | n+1 => D.final n
  edge
    | 0, b => D.edge D.start b + 1
    | n+1, b => D.edge n b + 1

private theorem fromOld (D : DFA Nat) (w : Word) (q : Nat) :
    (nonemptyOnly D).run (q+1) w = D.run q w := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih => exact ih _

private theorem onCons (D : DFA Nat) (b : Bool) (w : Word) :
    (nonemptyOnly D).accepts (b::w) = D.accepts (b::w) := fromOld D w _

def Models (D : DFA Nat) (r : Nat) := ∀ w, D.accepts w = true ↔ Stops r w

theorem certified (D : DFA Nat) (r : Nat) (hr : r < 9)
    (start : D.accepts [] = true) (cert : Array Row)
    (pass : check D (nonemptyOnly D) r cert = true) : Models D r := by
  have unfoldStep (b : Bool) (w : Word) :
      D.accepts (b::w) = ((next r (b::w)).map D.accepts).getD false := by
    rw [← onCons, check_sound _ _ _ _ pass, prev_correct]
  have progress (k : Nat) (w : Word) (hw : D.accepts w = true) :
      Stops r w ∨ avoids r k w = true := by
    induction k generalizing w with
    | zero => exact Or.inr rfl
    | succ k ih =>
      cases w with
      | nil => exact Or.inl .one
      | cons b w =>
        rw [unfoldStep] at hw
        cases h : next r (b::w) with
        | none => simp [h] at hw
        | some v =>
          simp only [h, Option.map_some, Option.getD_some] at hw
          rcases ih v hw with reach | more
          · exact Or.inl (.step h reach)
          · exact Or.inr (by simpa only [avoids, h, Option.map_some, Option.getD_some] using more)
  intro w
  constructor
  · intro yes
    rcases progress (bound r+1) w yes with reach | no
    · exact reach
    · rw [upper r hr] at no; contradiction
  · intro st
    induction st with
    | one => exact start
    | @step w v h _ ih =>
      cases w with
      | nil => contradiction
      | cons b w => simp only [unfoldStep, h, Option.map_some, Option.getD_some, ih]

end GapBasin
