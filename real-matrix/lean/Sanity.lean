import Base
import Mathlib.Data.Matrix.Block

/-! Non-vacuity checks for the definitions of `Base`. -/

theorem CollatzT.eval_one_const (w : CollatzT.Word) :
    CollatzT.eval (fun _ => (1 : Matrix Unit Unit ℝ)) w = 1 := by
  induction w with
  | nil => rfl
  | cons s w ih => simp [CollatzT.eval, ih]

-- (a) the all-ones one-dimensional model weakly orients `rules`
example : CollatzT.WeakModel (fun _ => (1 : Matrix Unit Unit ℝ)) CollatzT.rules :=
  ⟨fun _ _ _ => by simp, fun p _ i j => by simp [CollatzT.eval_one_const]⟩

-- (b) the same for the reversed system
example : CollatzT.WeakModel (fun _ => (1 : Matrix Unit Unit ℝ)) CollatzT.rulesRev :=
  ⟨fun _ _ _ => by simp, fun p _ i j => by simp [CollatzT.eval_one_const]⟩

-- (c) a framed word
example : CollatzT.Framed [CollatzT.Letter.L, CollatzT.Letter.f, CollatzT.Letter.R] :=
  ⟨[CollatzT.Letter.f], by simp, rfl⟩

-- (d) both systems have eleven rules
example : CollatzT.rules.length = 11 := by decide
example : CollatzT.rulesRev.length = 11 := by decide
