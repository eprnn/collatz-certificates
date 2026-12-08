import PowerCliqueResult

namespace PowerCliqueHW

open PowerCliqueWQO

/-- Componentwise weak comparison of finite vectors. -/
def weakLE {d : Nat} (a b : Fin d → Nat) : Prop :=
  ∀ c, a c ≤ b c

/-- Strict comparison in the first coordinate, with weak comparison in every
remaining coordinate. -/
def firstLT {d : Nat} (a b : Fin (d + 1) → Nat) : Prop :=
  a 0 < b 0 ∧ ∀ c : Fin d, a c.succ ≤ b c.succ

private theorem exists_minimum {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨bound, hbound⟩ := h
  induction bound using Nat.strongRecOn with
  | ind bound ih =>
    by_cases hsmall : ∃ m, m < bound ∧ P m
    · obtain ⟨m, hm, hPm⟩ := hsmall
      exact ih m hm hPm
    · refine ⟨bound, hbound, fun m hm => ?_⟩
      by_cases hmb : m < bound
      · exact False.elim (hsmall ⟨m, hmb, hm⟩)
      · omega

private theorem tailMinimum (f : Nat → Nat) (start : Nat) :
    ∃ i, start ≤ i ∧ ∀ j, start ≤ j → f i ≤ f j := by
  obtain ⟨value, ⟨i, hi, rfl⟩, minimal⟩ :=
    exists_minimum (P := fun value => ∃ j, start ≤ j ∧ f j = value)
      ⟨f start, start, Nat.le_refl _, rfl⟩
  exact ⟨i, hi, fun j hj => minimal (f j) ⟨j, hj, rfl⟩⟩

private noncomputable def tailIndex (f : Nat → Nat) (start : Nat) : Nat :=
  Classical.choose (tailMinimum f start)

private theorem tailIndex_spec (f : Nat → Nat) (start : Nat) :
    start ≤ tailIndex f start ∧ ∀ j, start ≤ j → f (tailIndex f start) ≤ f j :=
  Classical.choose_spec (tailMinimum f start)

private noncomputable def tailStart (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => tailIndex f (tailStart f n) + 1

private theorem leAlong (f : Nat → Nat) (step : ∀ n, f n ≤ f (n + 1))
    {i j : Nat} (h : i ≤ j) : f i ≤ f j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (step _)

private theorem natSubseq (f : Nat → Nat) :
    ∃ index : Nat → Nat, (∀ i j, i < j → index i < index j) ∧
      ∀ i j, i ≤ j → f (index i) ≤ f (index j) := by
  let index := fun n => tailIndex f (tailStart f n)
  have above (n : Nat) : tailStart f n ≤ index n := (tailIndex_spec _ _).1
  have increasing (n : Nat) : index n < index (n + 1) := above (n + 1)
  have increasingValues (n : Nat) : f (index n) ≤ f (index (n + 1)) :=
    (tailIndex_spec f (tailStart f n)).2 _ (Nat.le_trans (above n)
      (Nat.le_of_lt (increasing n)))
  refine ⟨index, ?_, fun _ _ h => leAlong _ increasingValues h⟩
  intro i j h
  exact Nat.lt_of_lt_of_le (increasing i)
    (leAlong index (fun n => Nat.le_of_lt (increasing n)) h)

/-- Every sequence of finite natural vectors has an infinite componentwise
nondecreasing subsequence. -/
theorem dicksonSubseq (d : Nat) (seq : Nat → Fin d → Nat) :
    ∃ index : Nat → Nat, (∀ i j, i < j → index i < index j) ∧
      ∀ i j, i ≤ j → weakLE (seq (index i)) (seq (index j)) := by
  induction d with
  | zero =>
    exact ⟨id, fun _ _ h => h, fun _ _ _ c => Fin.elim0 c⟩
  | succ d ih =>
    obtain ⟨headIndex, headStrict, headWeak⟩ := natSubseq (fun i => seq i 0)
    obtain ⟨tailIndex, tailStrict, tailWeak⟩ := ih (fun i c => seq (headIndex i) c.succ)
    refine ⟨fun i => headIndex (tailIndex i),
      fun i j h => headStrict _ _ (tailStrict i j h), ?_⟩
    intro i j h c
    have htail : tailIndex i ≤ tailIndex j := by
      rcases Nat.eq_or_lt_of_le h with rfl | hij
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (tailStrict i j hij)
    exact Fin.cases (headWeak _ _ htail) (fun c => tailWeak i j h c) c

def vectorWQO (d : Nat) : WQO (Fin d → Nat) where
  le := weakLE
  refl := fun _ _ => Nat.le_refl _
  trans := fun ab bc c => Nat.le_trans (ab c) (bc c)
  goodPair := by
    intro seq
    obtain ⟨index, strict, weak⟩ := dicksonSubseq d seq
    exact ⟨index 0, index 1, strict 0 1 (by decide), weak 0 1 (by decide)⟩

/-- The direct left-to-right obstruction for finite-dimensional Hofbauer–Waldmann
interpretations. Each symbol may depend on all coordinates of its input. -/
theorem no_uniform_rule_HW_LR (d : Nat)
    (I : Sym → (Fin (d + 1) → Nat) → (Fin (d + 1) → Nat))
    (mono : ∀ s {a b}, weakLE a b → weakLE (I s a) (I s b))
    (strictMono : ∀ s {a b}, firstLT a b → firstLT (I s a) (I s b))
    (weak : ∀ rule ∈ rules, ∀ p, weakLE (eval I rule.2 p) (eval I rule.1 p)) :
    ∀ rule ∈ rules, ¬ ∀ p, firstLT (eval I rule.2 p) (eval I rule.1 p) := by
  apply PowerCliqueResult.no_uniform_rule_LR (vectorWQO (d + 1)) I firstLT _ mono strictMono weak
  intro a b hab hba
  exact Nat.not_lt_of_ge (hba 0) hab.1

end PowerCliqueHW
