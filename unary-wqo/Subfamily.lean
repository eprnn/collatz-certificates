/- Infinite subfamilies and good pairs. Lean 4.36.0, using the implicit Init import. -/
namespace UnarySubfamily

/-- The good-pair form of the sequence condition in a well-quasi-order. -/
def GoodPairs {α : Type u} (R : α → α → Prop) : Prop :=
  ∀ x : Nat → α, ∃ i j, i < j ∧ R (x i) (x j)

/-- A graph hits every infinite subfamily if every order-preserving enumeration
    of an infinite set contains two vertices joined in their increasing order. -/
def HitsEverySubfamily (G : Nat → Nat → Prop) : Prop :=
  ∀ f : Nat → Nat, (∀ ⦃i j⦄, i < j → f i < f j) → ∃ i j, i < j ∧ G (f i) (f j)

private theorem chain {α : Type u} {R : α → α → Prop} (x : Nat → α)
    (trans : ∀ ⦃a b c⦄, R a b → R b c → R a c) (step : ∀ n, R (x n) (x (n+1))) :
    ∀ ⦃i j⦄, i < j → R (x i) (x j) := by
  intro i j
  induction j with
  | zero => intro h; exact (Nat.not_lt_zero _ h).elim
  | succ j ih =>
    intro h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h' | rfl
    · exact trans (ih h') (step j)
    · exact step i

/-- Past some index, every term has comparable successors arbitrarily far
    along the sequence. Otherwise one may jump past all successors of each
    chosen exceptional term and produce a sequence with no good pair. -/
private theorem eventually_cofinal {α : Type u} {R : α → α → Prop}
    (good : GoodPairs R) (x : Nat → α) :
    ∃ k, ∀ i, k ≤ i → ∀ N, ∃ j, N ≤ j ∧ R (x i) (x j) := by
  classical
  apply Classical.byContradiction
  intro hn
  have bad : ∀ k, ∃ i, k ≤ i ∧ ∃ N, ∀ j, N ≤ j → ¬ R (x i) (x j) := by
    intro k
    apply Classical.byContradiction
    intro h
    apply hn
    refine ⟨k, ?_⟩
    intro i hi N
    apply Classical.byContradiction
    intro hj
    exact h ⟨i, hi, N, fun j hNj hij => hj ⟨j, hNj, hij⟩⟩
  let b (k : Nat) := Classical.choose (bad k)
  have hb (k : Nat) : k ≤ b k ∧ ∃ N, ∀ j, N ≤ j → ¬ R (x (b k)) (x j) :=
    Classical.choose_spec (bad k)
  let bound (k : Nat) := Classical.choose (hb k).2
  have hbound (k j : Nat) (h : bound k ≤ j) : ¬ R (x (b k)) (x j) :=
    Classical.choose_spec (hb k).2 j h
  let cut : Nat → Nat := Nat.rec 0 (fun _ k => max (k+1) (bound k))
  have cutStep (n : Nat) : cut n < cut (n+1) := Nat.le_max_left _ _
  have cutMono : ∀ ⦃i j⦄, i < j → cut i < cut j := chain cut (@Nat.lt_trans) cutStep
  obtain ⟨i, j, hij, hR⟩ := good (fun n => x (b (cut n)))
  have nextLe : cut (i+1) ≤ cut j := by
    rcases Nat.lt_or_eq_of_le hij with h | h
    · exact Nat.le_of_lt (cutMono h)
    · subst j
      exact Nat.le_refl _
  exact hbound (cut i) (b (cut j))
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans nextLe (hb (cut j)).1)) hR

/-- Every sequence in a transitive relation with the good-pair property has
    an infinite subsequence whose values are pairwise related forward. -/
theorem increasingSubsequence {α : Type u} {R : α → α → Prop}
    (trans : ∀ ⦃a b c⦄, R a b → R b c → R a c) (good : GoodPairs R) (x : Nat → α) :
    ∃ f : Nat → Nat, (∀ ⦃i j⦄, i < j → f i < f j) ∧
      (∀ ⦃i j⦄, i < j → R (x (f i)) (x (f j))) := by
  classical
  obtain ⟨k, hk⟩ := eventually_cofinal good x
  let S := {i : Nat // k ≤ i}
  have later (i : S) : ∃ j, i.val < j ∧ R (x i.val) (x j) := hk i.val i.property (i.val+1)
  let next (i : S) : S := ⟨Classical.choose (later i),
    Nat.le_trans i.property (Nat.le_of_lt (Classical.choose_spec (later i)).1)⟩
  let pick : Nat → S := Nat.rec ⟨k, Nat.le_refl k⟩ (fun _ i => next i)
  let f (n : Nat) := (pick n).val
  exact ⟨f, chain f (@Nat.lt_trans) (fun n => (Classical.choose_spec (later (pick n))).1),
    chain (fun n => x (f n)) trans (fun n => (Classical.choose_spec (later (pick n))).2)⟩

/-- If every infinite subfamily contains an edge, some edge of the graph is a
    good pair for the given sequence. -/
theorem goodEdge {α : Type u} {R : α → α → Prop} {G : Nat → Nat → Prop}
    (trans : ∀ ⦃a b c⦄, R a b → R b c → R a c) (good : GoodPairs R)
    (hit : HitsEverySubfamily G) (x : Nat → α) :
    ∃ i j, i < j ∧ G i j ∧ R (x i) (x j) := by
  obtain ⟨f, hidx, hval⟩ := increasingSubsequence trans good x
  obtain ⟨i, j, hij, hedge⟩ := hit f hidx
  exact ⟨f i, f j, hidx hij, hedge, hval hij⟩

/-- Edge-specific contexts may differ between edges. Applying a single monotone
    context to both endpoints of a good edge contradicts a strict reverse
    comparison. Words acting from either side give instances of `act`. -/
theorem noReverseContext {α : Type u} {β : Type v} {C : Type w}
    {R : α → α → Prop} {W T : β → β → Prop} {G : Nat → Nat → Prop}
    (trans : ∀ ⦃a b c⦄, R a b → R b c → R a c) (good : GoodPairs R)
    (hit : HitsEverySubfamily G) (x : Nat → α) (act : C → α → β)
    (mono : ∀ c ⦃a b⦄, R a b → W (act c a) (act c b))
    (apart : ∀ ⦃a b⦄, T b a → W a b → False)
    (reverse : ∀ i j, i < j → G i j → ∃ c, T (act c (x j)) (act c (x i))) : False := by
  obtain ⟨i, j, hij, hedge, hR⟩ := goodEdge trans good hit x
  obtain ⟨c, hT⟩ := reverse i j hij hedge
  exact apart hT (mono c hR)

end UnarySubfamily

#print axioms UnarySubfamily.increasingSubsequence
#print axioms UnarySubfamily.goodEdge
#print axioms UnarySubfamily.noReverseContext
