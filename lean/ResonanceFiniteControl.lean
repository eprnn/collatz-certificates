/-! Finite-state obstruction for increasing numerical checkpoints. -/
namespace ResonanceFiniteControl

private def compress (hole x : Nat) : Nat := if x < hole then x else x - 1

private theorem compressBound {q : Nat} (hole x : Fin (q+1)) (hne : x ≠ hole) :
    compress hole.val x.val < q := by
  have different : x.val ≠ hole.val := fun h => hne (Fin.ext h)
  have hx := x.isLt
  have hh := hole.isLt
  unfold compress
  split <;> omega

private theorem compressInjective {hole x y : Nat} (hx : x ≠ hole) (hy : y ≠ hole)
    (eq : compress hole x = compress hole y) : x = y := by
  unfold compress at eq
  split at eq <;> split at eq <;> omega

/-- Ordered pigeonhole principle, proved in Init by removing the last tag. -/
theorem repeatTag (q : Nat) (tag : Fin (q+1) → Fin q) :
    ∃ i j, i < j ∧ tag i = tag j := by
  induction q with
  | zero => exact Fin.elim0 (tag ⟨0, by decide⟩)
  | succ q ih =>
    let last := Fin.last (q+1)
    by_cases duplicate : ∃ i : Fin (q+1), tag i.castSucc = tag last
    · obtain ⟨i, eq⟩ := duplicate
      exact ⟨i.castSucc, last, i.isLt, eq⟩
    · have avoid (i : Fin (q+1)) : tag i.castSucc ≠ tag last := fun eq => duplicate ⟨i, eq⟩
      let smaller : Fin (q+1) → Fin q := fun i =>
        ⟨compress (tag last).val (tag i.castSucc).val, compressBound _ _ (avoid i)⟩
      obtain ⟨i, j, ordered, eq⟩ := ih smaller
      have diff (k : Fin (q+1)) : (tag k.castSucc).val ≠ (tag last).val :=
        fun h => avoid k (Fin.ext h)
      exact ⟨i.castSucc, j.castSucc, ordered,
        Fin.ext (compressInjective (diff i) (diff j) (congrArg Fin.val eq))⟩

abbrev Weak {α : Type u} (lt : α → α → Prop) (a b : α) : Prop := a = b ∨ lt a b

/-- q+1 rising checkpoints contradict strict descent if only q tags can
influence the comparison of scores at a fixed numerical threshold. -/
theorem checkpointObstruction {α : Type u} {q : Nat} (lt : α → α → Prop)
    (irrefl : ∀ a, ¬lt a a) (trans : ∀ {a b c}, lt a b → lt b c → lt a c)
    (number : Fin (q+1) → Nat) (tag : Fin (q+1) → Fin q) (score : Fin (q+1) → α)
    (rises : ∀ i j, i < j → number i < number j)
    (sameTagMono : ∀ i j, tag i = tag j → number i ≤ number j → Weak lt (score i) (score j))
    (drops : ∀ i j, i < j → lt (score j) (score i)) : False := by
  obtain ⟨i, j, ij, same⟩ := repeatTag q tag
  have gap := drops i j ij
  rcases sameTagMono i j same (Nat.le_of_lt (rises i j ij)) with eq | ascends
  · rw [eq] at gap
    exact irrefl _ gap
  · exact irrefl _ (trans ascends gap)

private theorem chain {α : Type u} (r : α → α → Prop)
    (trans : ∀ {a b c}, r a b → r b c → r a c) (sequence : Nat → α) (q : Nat)
    (edge : ∀ i, i < q → r (sequence i) (sequence (i+1))) (i j : Nat)
    (ordered : i < j) (last : j ≤ q) : r (sequence i) (sequence j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have step := edge j (by omega)
    by_cases eq : i = j
    · subst i
      exact step
    · exact trans (ih (by omega) (by omega)) step

/-- Adjacent numerical increases and score drops suffice. The tag is indexed
by time, so it may encode any finite memory or time residue. -/
theorem adjacentObstruction {α : Type u} {q : Nat} (lt : α → α → Prop)
    (irrefl : ∀ a, ¬lt a a) (trans : ∀ {a b c}, lt a b → lt b c → lt a c)
    (number : Nat → Nat) (tag : Nat → Fin q) (score : Nat → Fin q → α)
    (sameTagMono : ∀ t m n, m ≤ n → Weak lt (score m t) (score n t))
    (rises : ∀ i, i < q → number i < number (i+1))
    (drops : ∀ i, i < q → lt (score (number (i+1)) (tag (i+1))) (score (number i) (tag i))) : False := by
  apply checkpointObstruction lt irrefl trans (fun i => number i.val) (fun i => tag i.val)
    (fun i => score (number i.val) (tag i.val))
  · intro i j ij
    exact chain Nat.lt Nat.lt_trans number q rises i.val j.val ij (Nat.le_of_lt_succ j.isLt)
  · intro i j same le
    rw [same]
    exact sameTagMono _ _ _ le
  · intro i j ij
    exact chain (fun a b => lt b a) (fun h k => trans k h)
      (fun i => score (number i) (tag i)) q drops i.val j.val ij (Nat.le_of_lt_succ j.isLt)

/-- Natural-number version with the usual nondecreasing score condition. -/
theorem natObstruction {q : Nat} (number : Nat → Nat) (tag : Nat → Fin q) (score : Nat → Fin q → Nat)
    (sameTagMono : ∀ t m n, m ≤ n → score m t ≤ score n t)
    (rises : ∀ i, i < q → number i < number (i+1))
    (drops : ∀ i, i < q → score (number (i+1)) (tag (i+1)) < score (number i) (tag i)) : False := by
  apply adjacentObstruction Nat.lt Nat.lt_irrefl Nat.lt_trans number tag score _ rises drops
  intro t m n le
  rcases Nat.le_iff_lt_or_eq.mp (sameTagMono t m n le) with less | eq
  · exact Or.inr less
  · exact Or.inl eq

private theorem weakTrans {α : Type u} {lt : α → α → Prop}
    (trans : ∀ {a b c}, lt a b → lt b c → lt a c) {a b c : α}
    (first : Weak lt a b) (second : Weak lt b c) : Weak lt a c := by
  rcases first with rfl | first
  · exact second
  rcases second with rfl | second
  · exact Or.inr first
  · exact Or.inr (trans first second)

private theorem traceBetween {α : Type u} {lt : α → α → Prop}
    (trans : ∀ {a b c}, lt a b → lt b c → lt a c) (trace : Nat → α)
    (nonincrease : ∀ i, Weak lt (trace (i+1)) (trace i)) {i j : Nat}
    (ordered : i ≤ j) : Weak lt (trace j) (trace i) := by
  rcases Nat.le_iff_lt_or_eq.mp ordered with less | rfl
  · exact chain (fun a b => Weak lt b a) (fun first second => weakTrans (lt := lt) trans second first)
      trace j (fun t _ => nonincrease t) i j less (Nat.le_refl j)
  · exact Or.inl rfl

/-- A strict interior step forces a strict drop between period endpoints. -/
theorem periodDrop {α : Type u} {lt : α → α → Prop}
    (trans : ∀ {a b c}, lt a b → lt b c → lt a c) (trace : Nat → α)
    (nonincrease : ∀ i, Weak lt (trace (i+1)) (trace i)) {start hit finish : Nat}
    (before : start ≤ hit) (after : hit < finish) (strictStep : lt (trace (hit+1)) (trace hit)) :
    lt (trace finish) (trace start) := by
  have suffix := traceBetween (lt := lt) trans trace nonincrease (show hit+1 ≤ finish by omega)
  have prefixScore := traceBetween (lt := lt) trans trace nonincrease before
  have downToHit : lt (trace finish) (trace hit) := by
    rcases suffix with same | lower
    · rw [same]
      exact strictStep
    · exact trans lower strictStep
  rcases prefixScore with same | lower
  · rwa [same] at downToHit
  · exact trans downToHit lower

/-- The interior-step formulation. `time` can sample arbitrary period lengths.
Only the q+1 checkpoint values need agree with the fixed score profile. -/
theorem periodicObstruction {α : Type u} {q : Nat} (lt : α → α → Prop)
    (irrefl : ∀ a, ¬lt a a) (trans : ∀ {a b c}, lt a b → lt b c → lt a c)
    (number : Nat → Nat) (tag : Nat → Fin q) (score : Nat → Fin q → α)
    (sameTagMono : ∀ t m n, m ≤ n → Weak lt (score m t) (score n t))
    (rises : ∀ i, i < q → number i < number (i+1))
    (time : Nat → Nat) (trace : Nat → α)
    (atCheckpoint : ∀ i, i ≤ q → trace (time i) = score (number i) (tag i))
    (nonincrease : ∀ i, Weak lt (trace (i+1)) (trace i))
    (hits : ∀ i, i < q → ∃ j, time i ≤ j ∧ j < time (i+1) ∧ lt (trace (j+1)) (trace j)) : False := by
  apply adjacentObstruction lt irrefl trans number tag score sameTagMono rises
  intro i hi
  obtain ⟨j, before, after, strictStep⟩ := hits i hi
  have h := periodDrop (lt := lt) trans trace nonincrease before after strictStep
  rw [atCheckpoint i (by omega), atCheckpoint (i+1) (by omega)] at h
  exact h

end ResonanceFiniteControl
