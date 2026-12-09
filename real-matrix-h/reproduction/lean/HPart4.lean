import HBase

/-!
# Top rules and essential dependency pairs (Corollary 1(4))

These proofs use Theorem A and the framed strictness reduction as explicit hypotheses.
The affine coefficients are nonnegative and compositions are in written order.
-/

namespace CollatzH
namespace Part4

open Letter Matrix BigOperators


/-- helper: a framed word whose infix ends in `R` has nothing to its right -/
theorem framed_right_aux {u v y : Word} (h : Framed (u ++ (y ++ [R]) ++ v)) : v = [] := by
  obtain ⟨m, hm, e⟩ := h
  have e' := congrArg List.reverse e
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.append_assoc] at e'
  generalize hv : v.reverse = r at e'
  cases r with
  | nil => simpa using hv
  | cons b v' =>
    exfalso
    simp only [List.cons_append, List.cons.injEq] at e'
    obtain ⟨rfl, e2⟩ := e'
    have hmem : R ∈ m.reverse ++ [L] := by
      rw [← e2]
      simp
    rcases List.mem_append.1 hmem with h1 | h1
    · exact (hm R (List.mem_reverse.1 h1)).2 rfl
    · simp at h1

theorem framed_left_rule {u v : Word} {p : Word × Word}
    (hp : p ∈ [(([L, d0] : Word), ([L, t] : Word)), ([L, d1], [L, f, f]), ([L, d2], [L, f, t])])
    (h : Framed (u ++ p.1 ++ v)) : u = [] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> exact framed_left_aux (by simp) h

theorem framed_right_rule {u v : Word} {p : Word × Word}
    (hp : p ∈ [(([f, f, R] : Word), ([d0, R] : Word)), ([t, t, t, R], [d2, d2, R])])
    (h : Framed (u ++ p.1 ++ v)) : v = [] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact framed_right_aux (y := [f, f]) h
  · exact framed_right_aux (y := [t, t, t]) h

abbrev Rule := Word × Word

def reverseRule (p : Rule) : Rule := (p.1.reverse, p.2.reverse)

def topRules : List Rule :=
  [([L, d0], [L, t]), ([L, d1], [L, f, f]), ([L, d2], [L, f, t])]

def dynamicRules : List Rule := [([f, f, R], [d0, R]), ([t, t, t, R], [d2, d2, R])]

def topRulesRev : List Rule := dynamicRules.map reverseRule

/-- The two dynamic rules and the six carries, with no `L`. -/
def usableRules : List Rule := rulesH.take 8

/-- The six reversed carries and the three reversed left rules, with no `R`. -/
def usableRulesRev : List Rule := (rulesH.drop 2).map reverseRule

private theorem rules_split : rulesH = usableRules ++ topRules := rfl

private theorem rulesHRev_split : (rev rulesH) = topRulesRev ++ usableRulesRev := rfl

section Affine

variable {N : Type} [Fintype N] [DecidableEq N]

structure AffineInterpretation (N : Type) where
  lin : Letter → Matrix N N ℝ
  con : Letter → N → ℝ

def AffineNonneg (I : AffineInterpretation N) : Prop :=
  (∀ s i j, 0 ≤ I.lin s i j) ∧ (∀ s i, 0 ≤ I.con s i)

def WeakAffineRule (I : AffineInterpretation N) (p : Rule) : Prop :=
  (∀ i j, eval I.lin p.2 i j ≤ eval I.lin p.1 i j) ∧
  (∀ i, affb I.lin I.con p.2 i ≤ affb I.lin I.con p.1 i)

def WeakAffine (I : AffineInterpretation N) (rs : List Rule) : Prop :=
  AffineNonneg I ∧ ∀ p ∈ rs, WeakAffineRule I p

private theorem lift_weak {I : AffineInterpretation N} {rs : List Rule}
    (hI : WeakAffine I rs) : WeakModel (lift I.lin I.con) rs := by
  constructor
  · intro s i j
    cases i <;> cases j <;> simp [lift, Matrix.fromBlocks, hI.1.1, hI.1.2]
  · intro p hp i j
    rw [eval_lift, eval_lift]
    cases i <;> cases j <;> simp [Matrix.fromBlocks, (hI.2 p hp).1, (hI.2 p hp).2]

private theorem lift_final_one (I : AffineInterpretation N) (w : Word) :
    eval (lift I.lin I.con) w (Sum.inr ()) (Sum.inr ()) = 1 := by
  rw [eval_lift]
  simp [Matrix.fromBlocks]

private theorem lift_const (I : AffineInterpretation N) (w : Word) (i : N) :
    eval (lift I.lin I.con) w (Sum.inl i) (Sum.inr ()) = affb I.lin I.con w i := by
  rw [eval_lift]
  rfl

end Affine

section Entry

variable {X : Type} [Fintype X] [DecidableEq X]

private def entryWeight (a b : X) (i j : X) : ℝ :=
  if i = a then (if j = b then 1 else 0) else 0

omit [Fintype X] in
private theorem entryWeight_nonneg (a b i j : X) : 0 ≤ entryWeight a b i j := by
  unfold entryWeight
  split_ifs <;> norm_num

private theorem phi_entry (M : Letter → Matrix X X ℝ) (a b : X) (w : Word) :
    Phi M (entryWeight a b) w = eval M w a b := by
  simp [Phi, entryWeight, ite_mul]

/-- A fixed entry gap survives a right context that keeps the selected diagonal equal to one. -/
private theorem entry_gap_append (M : Letter → Matrix X X ℝ) (a b : X) (l r v : Word)
    (δ : ℝ) (hnn : ∀ s i j, 0 ≤ M s i j)
    (hrow : ∀ j, eval M r a j ≤ eval M l a j) (hone : eval M v b b = 1)
    (hgap : δ ≤ eval M l a b - eval M r a b) :
    eval M (r ++ v) a b + δ ≤ eval M (l ++ v) a b := by
  have hsum : (eval M l a b - eval M r a b) * eval M v b b ≤
      ∑ j, (eval M l a j - eval M r a j) * eval M v j b :=
    Finset.single_le_sum
      (fun j _ => mul_nonneg (sub_nonneg.mpr (hrow j)) (eval_nonneg hnn v j b))
      (Finset.mem_univ b)
  simp only [hone, mul_one, sub_mul, Finset.sum_sub_distrib] at hsum
  simp only [eval_append, Matrix.mul_apply]
  linarith

end Entry

section Top

variable {N : Type} [Fintype N] [DecidableEq N]

/-- No left-end rule of `T` has a strict constant gap in the observed component. -/
theorem top_no_strict (hB : Barrier rulesH) (I : AffineInterpretation N)
    (hI : WeakAffine I rulesH) (i : N) (p : Rule) (hp : p ∈ topRules) :
    affb I.lin I.con p.1 i ≤ affb I.lin I.con p.2 i := by
  by_contra! hgap
  let M := lift I.lin I.con
  let δ := affb I.lin I.con p.1 i - affb I.lin I.con p.2 i
  have hM : WeakModel M rulesH := lift_weak hI
  have hp' : p ∈ rulesH := by
    rw [rules_split]
    exact List.mem_append_right _ hp
  apply no_strict_rule hB M (entryWeight (Sum.inl i) (Sum.inr ())) p δ
    hM (entryWeight_nonneg _ _) hp' (sub_pos.mpr hgap)
  intro u v hf
  have hu : u = [] := framed_left_rule hp hf
  subst u
  simp only [List.nil_append, phi_entry]
  apply entry_gap_append M (Sum.inl i) (Sum.inr ()) p.1 p.2 v δ hM.1
    (hM.2 p hp' (Sum.inl i)) (lift_final_one I v)
  simp [M, δ, lift_const]

/-- No reversed dynamic rule has a strict constant gap in written order on `T^rev`. -/
theorem top_rev_no_strict (hB : Barrier rulesH) (I : AffineInterpretation N)
    (hI : WeakAffine I (rev rulesH)) (i : N) (p : Rule) (hp : p ∈ topRulesRev) :
    affb I.lin I.con p.1 i ≤ affb I.lin I.con p.2 i := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  by_contra! hgap
  let M := lift I.lin I.con
  let MT := fun s => (M s)ᵀ
  let δ := affb I.lin I.con q.1.reverse i - affb I.lin I.con q.2.reverse i
  have hM : WeakModel M (rev rulesH) := lift_weak hI
  have hMT : WeakModel MT rulesH := weakModel_transpose hM
  have hq' : q ∈ rulesH := by
    change q ∈ dynamicRules ++ _
    exact List.mem_append_left _ hq
  have hqRev : reverseRule q ∈ (rev rulesH) :=
    List.mem_map.mpr ⟨q, hq', rfl⟩
  apply no_strict_rule hB MT (entryWeight (Sum.inr ()) (Sum.inl i)) q δ
    hMT (entryWeight_nonneg _ _) hq' (sub_pos.mpr hgap)
  intro u v hf
  have hv : v = [] := framed_right_rule hq hf
  subst v
  simp only [List.append_nil, phi_entry, MT, eval_transpose, Matrix.transpose_apply,
    List.reverse_append]
  apply entry_gap_append M (Sum.inl i) (Sum.inr ()) q.1.reverse q.2.reverse u.reverse δ
    hM.1 (hM.2 _ hqRev (Sum.inl i)) (lift_final_one I u.reverse)
  simp [M, δ, lift_const]

end Top

/-! ## Essential dependency pairs

A pair stores the shared marked head and the two unmarked suffixes. Ordinary
and marked interpretations are independent, including at the boundary letter.
-/

structure RootPair where
  head : Letter
  lhs : Word
  rhs : Word

/-- Erase the root mark, leaving both suffixes unchanged. -/
def RootPair.erase (p : RootPair) : Rule := (p.head :: p.lhs, p.head :: p.rhs)

def essentialPairs : List RootPair :=
  [⟨L, [d0], [t]⟩, ⟨L, [d1], [f, f]⟩, ⟨L, [d2], [f, t]⟩]

def essentialPairsRev : List RootPair := [⟨R, [f, f], [d0]⟩, ⟨R, [t, t, t], [d2, d2]⟩]

private theorem forward_erase : essentialPairs.map RootPair.erase = topRules := rfl

private theorem reverse_erase : essentialPairsRev.map RootPair.erase = topRulesRev := rfl

section DependencyPairs

variable {N : Type} [Fintype N] [DecidableEq N]

structure MarkedInterpretation (N : Type) where
  plain : AffineInterpretation N
  marked : AffineInterpretation N

def markedLin (J : MarkedInterpretation N) (h : Letter) (w : Word) : Matrix N N ℝ :=
  J.marked.lin h * eval J.plain.lin w

def markedCon (J : MarkedInterpretation N) (h : Letter) (w : Word) : N → ℝ :=
  J.marked.lin h *ᵥ affb J.plain.lin J.plain.con w + J.marked.con h

def WeakMarkedRow (J : MarkedInterpretation N) (i : N) (p : RootPair) : Prop :=
  (∀ j, markedLin J p.head p.rhs i j ≤ markedLin J p.head p.lhs i j) ∧
  markedCon J p.head p.rhs i ≤ markedCon J p.head p.lhs i

/-- Rename the mark at `h` and keep only its row `i`, leaving other letters alone. -/
def truncateHead (J : MarkedInterpretation N) (h : Letter) (i : N) : AffineInterpretation N where
  lin s k j := if s = h then (if k = i then J.marked.lin h i j else 0) else J.plain.lin s k j
  con s k := if s = h then (if k = i then J.marked.con h i else 0) else J.plain.con s k

omit [Fintype N] in
private theorem truncate_nonneg {J : MarkedInterpretation N} {h : Letter} {i : N}
    (hplain : AffineNonneg J.plain) (hmarked : AffineNonneg J.marked) :
    AffineNonneg (truncateHead J h i) := by
  constructor
  · intro s k j
    by_cases hs : s = h <;> by_cases hk : k = i <;>
      simp [truncateHead, hs, hk, hplain.1, hmarked.1]
  · intro s k
    by_cases hs : s = h <;> by_cases hk : k = i <;>
      simp [truncateHead, hs, hk, hplain.2, hmarked.2]

private theorem truncate_lin_free (J : MarkedInterpretation N) (h : Letter) (i : N)
    {w : Word} (hw : h ∉ w) : eval (truncateHead J h i).lin w = eval J.plain.lin w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    have hs : s ≠ h := fun e => hw (List.mem_cons.mpr (Or.inl e.symm))
    have hw' : h ∉ w := fun hm => hw (List.mem_cons_of_mem _ hm)
    have he : (truncateHead J h i).lin s = J.plain.lin s := by
      ext k j
      simp [truncateHead, hs]
    simp [eval, he, ih hw']

private theorem truncate_con_free (J : MarkedInterpretation N) (h : Letter) (i : N)
    {w : Word} (hw : h ∉ w) :
    affb (truncateHead J h i).lin (truncateHead J h i).con w = affb J.plain.lin J.plain.con w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    have hs : s ≠ h := fun e => hw (List.mem_cons.mpr (Or.inl e.symm))
    have hw' : h ∉ w := fun hm => hw (List.mem_cons_of_mem _ hm)
    have he : (truncateHead J h i).lin s = J.plain.lin s := by
      ext k j
      simp [truncateHead, hs]
    have hc : (truncateHead J h i).con s = J.plain.con s := by
      funext k
      simp [truncateHead, hs]
    simp [affb, he, hc, ih hw']

private theorem truncate_lin_root (J : MarkedInterpretation N) (h : Letter) (i k j : N)
    {w : Word} (hw : h ∉ w) :
    eval (truncateHead J h i).lin (h :: w) k j =
      if k = i then markedLin J h w i j else 0 := by
  simp only [eval, truncate_lin_free J h i hw, Matrix.mul_apply]
  by_cases hk : k = i <;> simp [truncateHead, markedLin, hk, Matrix.mul_apply]

private theorem truncate_con_root (J : MarkedInterpretation N) (h : Letter) (i k : N)
    {w : Word} (hw : h ∉ w) :
    affb (truncateHead J h i).lin (truncateHead J h i).con (h :: w) k =
      if k = i then markedCon J h w i else 0 := by
  simp only [affb, truncate_con_free J h i hw]
  by_cases hk : k = i <;>
    simp [Matrix.mulVec, dotProduct, truncateHead, markedCon, hk]

private theorem truncate_weak {J : MarkedInterpretation N} {h : Letter} {i : N}
    {rs us : List Rule} {ps : List RootPair}
    (hJ : WeakAffine J.plain us) (hmarked : AffineNonneg J.marked)
    (hpair : ∀ p ∈ ps, WeakMarkedRow J i p)
    (hfree : ∀ p ∈ us, h ∉ p.1 ∧ h ∉ p.2)
    (hshape : ∀ p ∈ ps, p.head = h ∧ h ∉ p.lhs ∧ h ∉ p.rhs)
    (hcover : ∀ p ∈ rs, p ∈ us ∨ p ∈ ps.map RootPair.erase) :
    WeakAffine (truncateHead J h i) rs := by
  refine ⟨truncate_nonneg hJ.1 hmarked, fun r hr => ?_⟩
  rcases hcover r hr with hu | hp
  · obtain ⟨hl, hr⟩ := hfree r hu
    exact ⟨by simpa only [truncate_lin_free J h i hl, truncate_lin_free J h i hr]
      using (hJ.2 r hu).1,
      by simpa only [truncate_con_free J h i hl, truncate_con_free J h i hr]
        using (hJ.2 r hu).2⟩
  · obtain ⟨p, hpmem, he⟩ := List.mem_map.mp hp
    subst r
    obtain ⟨hh, hl, hr⟩ := hshape p hpmem
    obtain ⟨ha, hb⟩ := hpair p hpmem
    rw [hh] at ha hb
    simp only [RootPair.erase, hh]
    constructor
    · intro k j
      rw [truncate_lin_root J h i k j hr, truncate_lin_root J h i k j hl]
      split_ifs <;> simp [ha]
    · intro k
      rw [truncate_con_root J h i k hr, truncate_con_root J h i k hl]
      split_ifs <;> simp [hb]

private theorem forward_free (p : Rule) (hp : p ∈ usableRules) : L ∉ p.1 ∧ L ∉ p.2 := by
  simp [usableRules, rulesH, rightH, carries, leftH, List.mem_cons] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem reverse_free (p : Rule) (hp : p ∈ usableRulesRev) : R ∉ p.1 ∧ R ∉ p.2 := by
  simp [usableRulesRev, rulesH, rightH, carries, leftH, reverseRule, List.mem_cons] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem forward_shape (p : RootPair) (hp : p ∈ essentialPairs) :
    p.head = L ∧ L ∉ p.lhs ∧ L ∉ p.rhs := by
  simp [essentialPairs, List.mem_cons] at hp
  rcases hp with rfl | rfl | rfl <;> decide

private theorem reverse_shape (p : RootPair) (hp : p ∈ essentialPairsRev) :
    p.head = R ∧ R ∉ p.lhs ∧ R ∉ p.rhs := by
  simp [essentialPairsRev, List.mem_cons] at hp
  rcases hp with rfl | rfl <;> decide

private theorem truncated_pair_bound {J : MarkedInterpretation N} {h : Letter} {i : N}
    {p : RootPair} (hh : p.head = h) (hl : h ∉ p.lhs) (hr : h ∉ p.rhs)
    (hb : affb (truncateHead J h i).lin (truncateHead J h i).con p.erase.1 i ≤
      affb (truncateHead J h i).lin (truncateHead J h i).con p.erase.2 i) :
    markedCon J p.head p.lhs i ≤ markedCon J p.head p.rhs i := by
  rw [hh]
  simpa [RootPair.erase, hh, truncate_con_root J h i i hl,
    truncate_con_root J h i i hr] using hb

/-- No pair of `P_B` is strict in the observed row under its exact usable rules. -/
theorem dp_no_strict (hB : Barrier rulesH) (J : MarkedInterpretation N)
    (hJ : WeakAffine J.plain usableRules) (hmarked : AffineNonneg J.marked) (i : N)
    (hpair : ∀ p ∈ essentialPairs, WeakMarkedRow J i p) (p : RootPair) (hp : p ∈ essentialPairs) :
    markedCon J p.head p.lhs i ≤ markedCon J p.head p.rhs i := by
  have hI : WeakAffine (truncateHead J L i) rulesH :=
    truncate_weak hJ hmarked hpair forward_free forward_shape (by
      intro r hr
      rw [forward_erase, ← List.mem_append, ← rules_split]
      exact hr)
  have hp' : p.erase ∈ topRules := forward_erase ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
  obtain ⟨hh, hl, hr⟩ := forward_shape p hp
  exact truncated_pair_bound hh hl hr (top_no_strict hB _ hI i _ hp')

/-- No pair of the reversed essential SCC is strict under its exact usable rules. -/
theorem dp_rev_no_strict (hB : Barrier rulesH) (J : MarkedInterpretation N)
    (hJ : WeakAffine J.plain usableRulesRev) (hmarked : AffineNonneg J.marked) (i : N)
    (hpair : ∀ p ∈ essentialPairsRev, WeakMarkedRow J i p)
    (p : RootPair) (hp : p ∈ essentialPairsRev) :
    markedCon J p.head p.lhs i ≤ markedCon J p.head p.rhs i := by
  have hI : WeakAffine (truncateHead J R i) (rev rulesH) :=
    truncate_weak hJ hmarked hpair reverse_free reverse_shape (by
      intro r hr
      rw [rulesHRev_split, List.mem_append, ← reverse_erase] at hr
      exact hr.symm)
  have hp' : p.erase ∈ topRulesRev := reverse_erase ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
  obtain ⟨hh, hl, hr⟩ := reverse_shape p hp
  exact truncated_pair_bound hh hl hr (top_rev_no_strict hB _ hI i _ hp')

end DependencyPairs

#print axioms top_no_strict
#print axioms top_rev_no_strict
#print axioms dp_no_strict
#print axioms dp_rev_no_strict

end Part4
end CollatzH
