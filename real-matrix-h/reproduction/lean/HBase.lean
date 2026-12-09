import HPadWords
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
/-!
# System H: definitions and the single named hypothesis

Framed words, weak models and nonnegative linear weights (`Framed`, `WeakModel`, `Phi`), the framed-word barrier
`Barrier rs` and its reversed form `BarrierRev rs`, the rule lists of H (`rulesH`) and of the ten used rules of
R_H (`rulesRHu`), and the single named hypothesis `HMainBarrier := Barrier rulesH`: the first paragraph of
Theorem A of the paper, which is NOT formalized here. Parts 1-3 of Corollary 1 are generic in the rule list `rs`
with the hypothesis `Barrier rs`; they are used with `rulesH` (the hypothesis), `rulesRHu` (theorem `barrier_RHu`
below, Corollary 2(1)) and the reversals of both (`barrierRev_of_barrier`).
-/

namespace CollatzH

open Matrix BigOperators

open Letter

/-- The two used left-end rules of R_H: `L1 -> Lt`, `L2 -> Ltf`. -/
def leftRHu : List (Word × Word) := [ ([L, d1], [L, t]), ([L, d2], [L, t, f]) ]

/-- The ten used rules of R_H (`rulesH`, the eleven rules of H, is in HPadWords). -/
def rulesRHu : List (Word × Word) := rightH ++ carries ++ leftRHu

/-- Reversal of a system: both sides of every rule reversed. -/
def rev (rs : List (Word × Word)) : List (Word × Word) := rs.map fun p => (p.1.reverse, p.2.reverse)

section
variable {N : Type} [Fintype N] [DecidableEq N]

/-- Written order: `M_{s₁ ⋯ s_k} = M_{s₁} ⋯ M_{s_k}`, `M_ε = 1`. (As in the first paper.) -/
def eval (M : Letter → Matrix N N ℝ) : Word → Matrix N N ℝ
  | [] => 1
  | s :: w => M s * eval M w

/-- Entrywise nonnegative matrices weakly orienting every rule of `rs`. NO diagonal condition. -/
def WeakModel (M : Letter → Matrix N N ℝ) (rs : List (Word × Word)) : Prop :=
  (∀ s i j, 0 ≤ M s i j) ∧ ∀ p ∈ rs, ∀ i j, eval M p.2 i j ≤ eval M p.1 i j

/-- `Φ(w) = Σ_{i,j} c_{ij} (M_w)_{ij}`. -/
def Phi (M : Letter → Matrix N N ℝ) (c : N → N → ℝ) (w : Word) : ℝ :=
  ∑ i, ∑ j, c i j * eval M w i j
end

/-- Framed words `L m R`, `m` over the five digit letters. -/
def Framed (w : Word) : Prop :=
  ∃ m : Word, (∀ s ∈ m, s ≠ L ∧ s ≠ R) ∧ w = L :: (m ++ [R])

/-- The framed-word barrier for a rule list `rs`: in every dimension, for every nonnegative weak model
of `rs` and every nonnegative linear weight, NO rule of `rs` drops the weight by a fixed `δ > 0` at every
occurrence of its left side inside every framed word. -/
def Barrier (rs : List (Word × Word)) : Prop :=
  ∀ (N : Type) [Fintype N] [DecidableEq N] (M : Letter → Matrix N N ℝ) (c : N → N → ℝ)
    (ρ : Word × Word) (δ : ℝ),
    WeakModel M rs → (∀ i j, 0 ≤ c i j) → ρ ∈ rs → 0 < δ →
    ¬ (∀ u v : Word, Framed (u ++ ρ.1 ++ v) →
          Phi M c (u ++ ρ.2 ++ v) + δ ≤ Phi M c (u ++ ρ.1 ++ v))

/-- THE ONE NAMED HYPOTHESIS. **Theorem A of the paper, first paragraph, word for word.**
(The "more strongly" paragraph of Theorem A is not needed by any corollary and is not stated here.) -/
def HMainBarrier : Prop := Barrier rulesH


/-! ## Helpers (adapted from the first paper's Base.lean) -/

section helpers
variable {N : Type} [Fintype N] [DecidableEq N]

theorem eval_append (M : Letter → Matrix N N ℝ) (u v : Word) :
    eval M (u ++ v) = eval M u * eval M v := by
  induction u with
  | nil => simp [eval]
  | cons s u ih => simp [eval, ih, Matrix.mul_assoc]

theorem eval_nonneg {M : Letter → Matrix N N ℝ} (h : ∀ s i j, 0 ≤ M s i j) (w : Word) (i j : N) :
    0 ≤ eval M w i j := by
  induction w generalizing i j with
  | nil =>
    simp only [eval, Matrix.one_apply]
    split_ifs <;> norm_num
  | cons s w ih =>
    simp only [eval, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (h s i k) (ih k j)

omit [DecidableEq N] in
theorem mul_le_left {P X Y : Matrix N N ℝ} (hP : ∀ i j, 0 ≤ P i j) (h : ∀ i j, X i j ≤ Y i j)
    (i j : N) : (P * X) i j ≤ (P * Y) i j := by
  simp only [Matrix.mul_apply]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k j) (hP i k)

omit [DecidableEq N] in
theorem mul_le_right {Q X Y : Matrix N N ℝ} (hQ : ∀ i j, 0 ≤ Q i j) (h : ∀ i j, X i j ≤ Y i j)
    (i j : N) : (X * Q) i j ≤ (Y * Q) i j := by
  simp only [Matrix.mul_apply]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (h i k) (hQ k j)

theorem eval_context_le {M : Letter → Matrix N N ℝ} {rs : List (Word × Word)} (h : WeakModel M rs)
    {p : Word × Word} (hp : p ∈ rs) (u v : Word) (i j : N) :
    eval M (u ++ p.2 ++ v) i j ≤ eval M (u ++ p.1 ++ v) i j := by
  have hnn : ∀ w i j, 0 ≤ eval M w i j := eval_nonneg h.1
  have e1 : ∀ q : Word, eval M (u ++ q ++ v) = eval M u * eval M q * eval M v := by
    intro q
    rw [eval_append, eval_append]
  rw [e1, e1]
  exact mul_le_right (hnn v) (mul_le_left (hnn u) (h.2 p hp)) i j

theorem phi_mono {M : Letter → Matrix N N ℝ} {c : N → N → ℝ} (hc : ∀ i j, 0 ≤ c i j) {x y : Word}
    (h : ∀ i j, eval M x i j ≤ eval M y i j) : Phi M c x ≤ Phi M c y := by
  unfold Phi
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h i j) (hc i j)

end helpers

/-! ## The lift `M'_L := M_L M_t` of a model of `R_H^u` to a model of `H` -/

/-- every `L` becomes `L t` -/
def ex : Word → Word := List.flatMap fun s => if s = L then [L, t] else [s]

theorem ex_append (u v : Word) : ex (u ++ v) = ex u ++ ex v := by
  simp [ex, List.flatMap_append]

theorem ex_cons_L (w : Word) : ex (L :: w) = L :: t :: ex w := by
  simp [ex]

theorem ex_noL {w : Word} (h : L ∉ w) : ex w = w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    have hs : s ≠ L := fun e => h (e ▸ List.mem_cons_self)
    have hw : L ∉ w := fun hm => h (List.mem_cons_of_mem _ hm)
    simp only [ex, List.flatMap_cons, hs, ite_false] at ih ⊢
    rw [ih hw]
    rfl

section lift
variable {N : Type} [Fintype N] [DecidableEq N]

/-- the lifted model -/
def liftL (M : Letter → Matrix N N ℝ) (s : Letter) : Matrix N N ℝ := if s = L then M L * M t else M s

theorem eval_liftL (M : Letter → Matrix N N ℝ) (w : Word) : eval (liftL M) w = eval M (ex w) := by
  induction w with
  | nil => simp [eval, ex]
  | cons s w ih =>
    by_cases hs : s = L
    · subst hs
      rw [ex_cons_L]
      simp only [eval, liftL, ite_true, ih, Matrix.mul_assoc]
    · have : ex (s :: w) = s :: ex w := by simp [ex, hs]
      rw [this]
      simp only [eval, liftL, hs, ite_false, ih]

theorem phi_liftL (M : Letter → Matrix N N ℝ) (c : N → N → ℝ) (w : Word) :
    Phi (liftL M) c w = Phi M c (ex w) := by
  simp [Phi, eval_liftL]

theorem framed_ex {w : Word} (h : Framed w) : Framed (ex w) := by
  obtain ⟨m, hm, rfl⟩ := h
  refine ⟨t :: m, ?_, ?_⟩
  · intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact ⟨by decide, by decide⟩
    · exact hm s hs
  · have hmL : L ∉ m := fun hL => (hm L hL).1 rfl
    rw [ex_cons_L, ex_append, ex_noL hmL]
    simp [ex]

end lift


/-! ## Framed-word facts -/

theorem framed_left_aux {u v x : Word} (hx : L ∈ x) (h : Framed (u ++ x ++ v)) : u = [] := by
  obtain ⟨m, hm, e⟩ := h
  cases u with
  | nil => rfl
  | cons a u' =>
    exfalso
    simp only [List.cons_append, List.cons.injEq] at e
    have hmem : L ∈ m ++ [R] := by
      rw [← e.2]
      simp [hx]
    rcases List.mem_append.1 hmem with h1 | h1
    · exact (hm L h1).1 rfl
    · simp at h1

/-- inside a framed word `L (a ++ w)` with `a` digits, `w` is digits followed by `R` -/
theorem framed_tail {a w : Word} (h : Framed (L :: (a ++ w))) (ha : ∀ s ∈ a, s ≠ L ∧ s ≠ R) :
    ∃ m2 : Word, (∀ s ∈ m2, s ≠ L ∧ s ≠ R) ∧ w = m2 ++ [R] := by
  obtain ⟨m, hm, e⟩ := h
  simp only [List.cons.injEq, true_and] at e
  rcases List.eq_nil_or_concat w with rfl | ⟨w', b, rfl⟩
  · exfalso
    have : R ∈ a := by rw [List.append_nil] at e; rw [e]; simp
    exact (ha R this).2 rfl
  · rw [List.concat_eq_append, ← List.append_assoc] at e
    rw [List.concat_eq_append]
    obtain ⟨e1, e2⟩ := List.append_inj' e rfl
    simp only [List.cons.injEq, and_true] at e2
    subst e2
    refine ⟨w', fun s hs => hm s (e1 ▸ List.mem_append_right a hs), rfl⟩

theorem framed_digits {a w m2 : Word} (ha : ∀ s ∈ a, s ≠ L ∧ s ≠ R) (hm2 : ∀ s ∈ m2, s ≠ L ∧ s ≠ R)
    (hw : w = m2 ++ [R]) : Framed (L :: (a ++ w)) := by
  refine ⟨a ++ m2, fun s hs => ?_, by simp [hw]⟩
  rcases List.mem_append.1 hs with h | h
  · exact ha s h
  · exact hm2 s h

section lift2
variable {N : Type} [Fintype N] [DecidableEq N]

omit [DecidableEq N] in
theorem liftL_nonneg {M : Letter → Matrix N N ℝ} (h : ∀ s i j, 0 ≤ M s i j) (s : Letter) (i j : N) :
    0 ≤ liftL M s i j := by
  unfold liftL
  split_ifs
  · simp only [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (h L i k) (h t k j)
  · exact h s i j

/-- a chain of two weak steps -/
theorem le_trans_entry {M : Letter → Matrix N N ℝ} {x y z : Word} (h1 : ∀ i j, eval M y i j ≤ eval M x i j)
    (h2 : ∀ i j, eval M z i j ≤ eval M y i j) (i j : N) : eval M z i j ≤ eval M x i j :=
  (h2 i j).trans (h1 i j)

theorem weak_liftL {M : Letter → Matrix N N ℝ} (hW : WeakModel M rulesRHu) : WeakModel (liftL M) rulesH := by
  refine ⟨liftL_nonneg hW.1, ?_⟩
  have step : ∀ (u v : Word) (p : Word × Word), p ∈ rulesRHu → ∀ i j,
      eval M (u ++ p.2 ++ v) i j ≤ eval M (u ++ p.1 ++ v) i j := fun u v p hp => eval_context_le hW hp u v
  intro p hp i j
  rw [eval_liftL, eval_liftL]
  simp only [rulesH, rightH, carries, leftH, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  -- shared right rules and carries: `ex` fixes them, and they are rules of R_H^u
  · simpa [ex] using hW.2 ([f, f, R], [d0, R]) (by simp [rulesRHu, rightH, carries, leftRHu]) i j
  · simpa [ex] using hW.2 ([t, t, t, R], [d2, d2, R]) (by simp [rulesRHu, rightH, carries, leftRHu]) i j
  · simpa [ex] using hW.2 ([f, d0], [d0, f]) (by simp [rulesRHu, rightH, carries, leftRHu]) i j
  · simpa [ex] using hW.2 ([f, d1], [d0, t]) (by simp [rulesRHu, rightH, carries, leftRHu]) i j
  · simpa [ex] using hW.2 ([f, d2], [d1, f]) (by simp [rulesRHu, rightH, carries, leftRHu]) i j
  · simpa [ex] using hW.2 ([t, d0], [d1, t]) (by simp [rulesRHu, rightH, carries, leftRHu]) i j
  · simpa [ex] using hW.2 ([t, d1], [d2, f]) (by simp [rulesRHu, rightH, carries, leftRHu]) i j
  · simpa [ex] using hW.2 ([t, d2], [d2, t]) (by simp [rulesRHu, rightH, carries, leftRHu]) i j
  -- L0 -> Lt : [L,t,d0] >= [L,d1,t] (carry t0->1t) >= [L,t,t] (rule L1->Lt)
  · have h1 := step [L] [] ([t, d0], [d1, t]) (by simp [rulesRHu, rightH, carries, leftRHu])
    have h2 := step [] [t] ([L, d1], [L, t]) (by simp [rulesRHu, rightH, carries, leftRHu])
    simp only [List.cons_append, List.nil_append, List.append_nil] at h1 h2
    simpa [ex] using le_trans_entry h1 h2 i j
  -- L1 -> Lff : [L,t,d1] >= [L,d2,f] (carry t1->2f) >= [L,t,f,f] (rule L2->Ltf)
  · have h1 := step [L] [] ([t, d1], [d2, f]) (by simp [rulesRHu, rightH, carries, leftRHu])
    have h2 := step [] [f] ([L, d2], [L, t, f]) (by simp [rulesRHu, rightH, carries, leftRHu])
    simp only [List.cons_append, List.nil_append, List.append_nil] at h1 h2
    simpa [ex] using le_trans_entry h1 h2 i j
  -- L2 -> Lft : [L,t,d2] >= [L,d2,t] (carry t2->2t) >= [L,t,f,t] (rule L2->Ltf)
  · have h1 := step [L] [] ([t, d2], [d2, t]) (by simp [rulesRHu, rightH, carries, leftRHu])
    have h2 := step [] [t] ([L, d2], [L, t, f]) (by simp [rulesRHu, rightH, carries, leftRHu])
    simp only [List.cons_append, List.nil_append, List.append_nil] at h1 h2
    simpa [ex] using le_trans_entry h1 h2 i j

end lift2


/-! ## Transposition (generic in the rule list) -/

section transp
variable {N : Type} [Fintype N] [DecidableEq N]

theorem eval_transpose (M : Letter → Matrix N N ℝ) (w : Word) :
    eval (fun s => (M s)ᵀ) w = (eval M w.reverse)ᵀ := by
  induction w with
  | nil => simp [eval]
  | cons s w ih =>
    simp [eval, ih, eval_append, Matrix.transpose_mul]

theorem weakModel_transpose {M : Letter → Matrix N N ℝ} {rs : List (Word × Word)} (h : WeakModel M (rev rs)) :
    WeakModel (fun s => (M s)ᵀ) rs := by
  refine ⟨fun s i j => h.1 s j i, fun p hp i j => ?_⟩
  have hq : (p.1.reverse, p.2.reverse) ∈ rev rs := List.mem_map.2 ⟨p, hp, rfl⟩
  have := h.2 _ hq j i
  simpa [eval_transpose] using this

theorem phi_transpose (M : Letter → Matrix N N ℝ) (c : N → N → ℝ) (w : Word) :
    Phi (fun s => (M s)ᵀ) (fun i j => c j i) w = Phi M c w.reverse := by
  unfold Phi
  rw [Finset.sum_comm]
  simp [eval_transpose]

end transp


/-! ## Entry point and affine lift (as in the first paper's Base) -/

section entry
variable {N : Type} [Fintype N] [DecidableEq N]

/-- the framed-word barrier as a one-line entry point (the first paper's `no_strict_rule`) -/
theorem no_strict_rule {rs : List (Word × Word)} (hB : Barrier rs) (M : Letter → Matrix N N ℝ)
    (c : N → N → ℝ) (ρ : Word × Word) (δ : ℝ) (hM : WeakModel M rs) (hc : ∀ i j, 0 ≤ c i j)
    (hρ : ρ ∈ rs) (hδ : 0 < δ)
    (hdrop : ∀ u v : Word, Framed (u ++ ρ.1 ++ v) →
      Phi M c (u ++ ρ.2 ++ v) + δ ≤ Phi M c (u ++ ρ.1 ++ v)) : False :=
  hB N M c ρ δ hM hc hρ hδ hdrop

/-- written-order affine composition `I_{s w} = I_s ∘ I_w`: `A_{sw} = A_s A_w`, `b_{sw} = A_s b_w + b_s` -/
def affA (A : Letter → Matrix N N ℝ) : Word → Matrix N N ℝ := eval A

def affb (A : Letter → Matrix N N ℝ) (b : Letter → N → ℝ) : Word → N → ℝ
  | [] => 0
  | s :: w => A s *ᵥ affb A b w + b s

/-- the homogeneous lift `H_s = [[A_s, b_s], [0, 1]]` on `N ⊕ Unit` -/
def lift (A : Letter → Matrix N N ℝ) (b : Letter → N → ℝ) (s : Letter) :
    Matrix (N ⊕ Unit) (N ⊕ Unit) ℝ :=
  Matrix.fromBlocks (A s) (fun i _ => b s i) 0 1

theorem eval_lift (A : Letter → Matrix N N ℝ) (b : Letter → N → ℝ) (w : Word) :
    eval (lift A b) w = Matrix.fromBlocks (eval A w) (fun i _ => affb A b w i) 0 1 := by
  induction w with
  | nil =>
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [eval, affb, Matrix.one_apply, Matrix.fromBlocks]
  | cons s w ih =>
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [eval, ih, lift, affb, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.fromBlocks]

end entry

/-! ## Corollary 2(1) and reversal -/

/-- **Corollary 2(1).** The barrier for the ten used rules of R_H follows from Theorem A (first paragraph).
Proof: given `M` with `WeakModel M rulesRHu`, put
`M' s := M s` for `s ≠ L` and `M' L := M L * M t`. Then `WeakModel M' rulesH`:
  `L0 -> Lt`  : M_L M_t M_0 ≥ M_L M_1 M_t (carry t0->1t) ≥ M_L M_t M_t (rule L1->Lt);
  `L1 -> Lff` : M_L M_t M_1 ≥ M_L M_2 M_f (carry t1->2f) ≥ M_L M_t M_f M_f (rule L2->Ltf);
  `L2 -> Lft` : M_L M_t M_2 ≥ M_L M_2 M_t (carry t2->2t) ≥ M_L M_t M_f M_t (rule L2->Ltf).
For a framed word `L m R`, `eval M' (L m R) = eval M (L t m R)`, and `L t m R` is framed. So:
  a rule of `rightH ++ carries` dropping `Φ` at every framed occurrence under `M` drops it under `M'`;
  `L1 -> Lt` dropping by δ under `M` makes H's `L0 -> Lt` drop by δ under `M'`
      (Φ(L t 0 m R) ≥ Φ(L 1 t m R) ≥ Φ(L t t m R) + δ);
  `L2 -> Ltf` dropping by δ under `M` makes H's `L1 -> Lff` drop by δ under `M'`
      (Φ(L t 1 m R) ≥ Φ(L 2 f m R) ≥ Φ(L t f f m R) + δ).
Each case contradicts `HMainBarrier`. -/
theorem barrier_RHu (hH : HMainBarrier) : Barrier rulesRHu := by
  intro N _ _ M c ρ δ hW hc hρ hδ hdrop
  have hW' := weak_liftL hW
  have memRHu : ∀ p : Word × Word, p ∈ carries → p ∈ rulesRHu := fun p hp => by
    simp only [rulesRHu, List.mem_append]; exact Or.inl (Or.inr hp)
  -- the eight shared rules: the drop transfers through `ex`
  have shared : ∀ p : Word × Word, p ∈ rulesH → ex p.1 = p.1 → ex p.2 = p.2 → p = ρ → False := by
    intro p hpH h1 h2 hpρ
    subst hpρ
    apply hH N (liftL M) c p δ hW' hc hpH hδ
    intro u v hfr
    have hfr' := framed_ex hfr
    rw [ex_append, ex_append, h1] at hfr'
    rw [phi_liftL, phi_liftL, ex_append, ex_append, ex_append, ex_append, h1, h2]
    exact hdrop (ex u) (ex v) hfr'
  have digits : ∀ (a : Word), (∀ s ∈ a, s = f ∨ s = t ∨ s = d0 ∨ s = d1 ∨ s = d2) → ∀ s ∈ a, s ≠ L ∧ s ≠ R := by
    intro a ha s hs
    rcases ha s hs with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  have noL : ∀ {v m2 : Word}, (∀ s ∈ m2, s ≠ L ∧ s ≠ R) → v = m2 ++ [R] → L ∉ v := by
    intro v m2 hm2 hv hL
    rw [hv] at hL
    rcases List.mem_append.1 hL with h | h
    · exact (hm2 L h).1 rfl
    · simp at h
  simp only [rulesRHu, rightH, carries, leftRHu, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hρ
  rcases hρ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact shared _ (by simp [rulesH, rightH, carries, leftH]) (by simp [ex]) (by simp [ex]) rfl
  · exact shared _ (by simp [rulesH, rightH, carries, leftH]) (by simp [ex]) (by simp [ex]) rfl
  · exact shared _ (by simp [rulesH, rightH, carries, leftH]) (by simp [ex]) (by simp [ex]) rfl
  · exact shared _ (by simp [rulesH, rightH, carries, leftH]) (by simp [ex]) (by simp [ex]) rfl
  · exact shared _ (by simp [rulesH, rightH, carries, leftH]) (by simp [ex]) (by simp [ex]) rfl
  · exact shared _ (by simp [rulesH, rightH, carries, leftH]) (by simp [ex]) (by simp [ex]) rfl
  · exact shared _ (by simp [rulesH, rightH, carries, leftH]) (by simp [ex]) (by simp [ex]) rfl
  · exact shared _ (by simp [rulesH, rightH, carries, leftH]) (by simp [ex]) (by simp [ex]) rfl
  -- L1 -> Lt drops: then H's L0 -> Lt drops under the lift
  · apply hH N (liftL M) c ([L, d0], [L, t]) δ hW' hc (by simp [rulesH, rightH, carries, leftH]) hδ
    intro u v hfr
    have hu : u = [] := framed_left_aux (x := [L, d0]) (by simp) hfr
    subst hu
    obtain ⟨m2, hm2, hv⟩ := framed_tail (a := [d0]) (w := v) (by simpa using hfr)
      (digits _ (by simp))
    have hvL := noL hm2 hv
    rw [phi_liftL, phi_liftL]
    simp only [List.nil_append, List.cons_append, ex_cons_L]
    have exv : ex (t :: v) = t :: v := ex_noL (by simp [hvL])
    have exv0 : ex (d0 :: v) = d0 :: v := ex_noL (by simp [hvL])
    rw [exv, exv0]
    calc Phi M c (L :: t :: t :: v) + δ ≤ Phi M c (L :: d1 :: t :: v) := by
          have := hdrop [] (t :: v) (by
            simpa using framed_digits (a := [d1, t]) (digits _ (by simp)) hm2 hv)
          simpa using this
      _ ≤ Phi M c (L :: t :: d0 :: v) := phi_mono hc fun i j => by
          have := eval_context_le hW (p := ([t, d0], [d1, t])) (memRHu _ (by simp [carries])) [L] v i j
          simpa using this
  -- L2 -> Ltf drops: then H's L1 -> Lff drops under the lift
  · apply hH N (liftL M) c ([L, d1], [L, f, f]) δ hW' hc (by simp [rulesH, rightH, carries, leftH]) hδ
    intro u v hfr
    have hu : u = [] := framed_left_aux (x := [L, d1]) (by simp) hfr
    subst hu
    obtain ⟨m2, hm2, hv⟩ := framed_tail (a := [d1]) (w := v) (by simpa using hfr)
      (digits _ (by simp))
    have hvL := noL hm2 hv
    rw [phi_liftL, phi_liftL]
    simp only [List.nil_append, List.cons_append, ex_cons_L]
    have exv : ex (f :: f :: v) = f :: f :: v := ex_noL (by simp [hvL])
    have exv1 : ex (d1 :: v) = d1 :: v := ex_noL (by simp [hvL])
    rw [exv, exv1]
    calc Phi M c (L :: t :: f :: f :: v) + δ ≤ Phi M c (L :: d2 :: f :: v) := by
          have := hdrop [] (f :: v) (by
            simpa using framed_digits (a := [d2, f]) (digits _ (by simp)) hm2 hv)
          simpa using this
      _ ≤ Phi M c (L :: t :: d1 :: v) := phi_mono hc fun i j => by
          have := eval_context_le hW (p := ([t, d1], [d2, f])) (memRHu _ (by simp [carries])) [L] v i j
          simpa using this

/-- Reversal (transpose the model; a word `R mʳ L`
reversed is framed). `FramedRev w := Framed w.reverse`. -/
def FramedRev (w : Word) : Prop := Framed w.reverse

def BarrierRev (rs : List (Word × Word)) : Prop :=
  ∀ (N : Type) [Fintype N] [DecidableEq N] (M : Letter → Matrix N N ℝ) (c : N → N → ℝ)
    (ρ : Word × Word) (δ : ℝ),
    WeakModel M (rev rs) → (∀ i j, 0 ≤ c i j) → ρ ∈ rev rs → 0 < δ →
    ¬ (∀ u v : Word, FramedRev (u ++ ρ.1 ++ v) →
          Phi M c (u ++ ρ.2 ++ v) + δ ≤ Phi M c (u ++ ρ.1 ++ v))

theorem barrierRev_of_barrier {rs : List (Word × Word)} (h : Barrier rs) : BarrierRev rs := by
  intro N _ _ M c ρ δ hW hc hρ hδ hdrop
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hρ
  apply h N (fun s => (M s)ᵀ) (fun i j => c j i) q δ (weakModel_transpose hW) (fun i j => hc j i) hq hδ
  intro u v hfr
  rw [phi_transpose, phi_transpose]
  have hfr' : FramedRev (v.reverse ++ q.1.reverse ++ u.reverse) := by
    unfold FramedRev
    simpa [List.reverse_append, List.append_assoc] using hfr
  simpa [List.reverse_append, List.append_assoc] using hdrop v.reverse u.reverse hfr'

/-!
## Where the rest is
Corollary 1(1)-(4) and Corollary 2(2): HPart1.lean-HPart4R.lean, generic in `rs` with `Barrier rs`;
Lemma 1.1: HBridge.lean; the roll-up `corollaryH (hH : HMainBarrier)`: HCorollary.lean; the seven explicit
models of Section 8 and Table 1: HModels.lean. Lemma 2.1(1)-(3): the separate pad development (`CollatzH.Pad.h11`).
-/

#print axioms CollatzH.barrier_RHu
#print axioms CollatzH.weak_liftL
#print axioms CollatzH.barrierRev_of_barrier

end CollatzH
