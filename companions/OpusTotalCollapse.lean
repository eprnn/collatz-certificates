/-
  Opus, 8 December 2026: an INDEPENDENT reproof.
  Pure Lean 4: no imports, no `sorry`, no axioms of our own.

  Setting: a total well-order (α, <) and an interpretation I : Sym → α → α in which every symbol is strictly
  monotone. Rule l → r is weakly oriented when [r](p) ≤ [l](p) for every p.
  THEOREM (both composition directions): if the five rules
      t R → d2 R,  f d1 → d0 t,  f d2 → d1 f,  L d0 → L t,  L d2 → L f t
  are weakly oriented, then every point of the boundary image (I L x in LR, I R x in RL) is a common fixed point
  of f, t, d0, d1, d2. Hence every word L w R with w over {f, t, d0, d1, d2} has the value of L R: no such
  interpretation separates ANY two words of that shape. Since strictly monotone operations on a total
  well-founded order are exactly the algebras of Ferreira and Zantema's "total termination", this says in
  particular that collatz-T is not totally terminating, in a strong (relative, weakly oriented) form.
  The only properties of the order used: totality, irreflexivity/transitivity, and well-foundedness through
  the fact that a strictly monotone map is inflationary (x ≤ g x).
-/

inductive Sym where
  | f | t | d0 | d1 | d2 | L | R
  deriving DecidableEq, Repr

open Sym

def collatzRules : List (List Sym × List Sym) :=
  [ ([f, R], [R]), ([t, R], [d2, R]),
    ([f, d0], [d0, f]), ([f, d1], [d0, t]), ([f, d2], [d1, f]),
    ([t, d0], [d1, t]), ([t, d1], [d2, f]), ([t, d2], [d2, t]),
    ([L, d0], [L, t]), ([L, d1], [L, f, f]), ([L, d2], [L, f, t]) ]

/-- LR: the leftmost symbol acts first. -/
def evalLR {α : Type} (I : Sym → α → α) : List Sym → α → α
  | [],      p => p
  | s :: ss, p => evalLR I ss (I s p)

/-- RL: the rightmost symbol acts first. -/
def evalRL {α : Type} (I : Sym → α → α) : List Sym → α → α
  | [],      p => p
  | s :: ss, p => I s (evalRL I ss p)

theorem evalLR_append {α : Type} (I : Sym → α → α) (a b : List Sym) (p : α) :
    evalLR I (a ++ b) p = evalLR I b (evalLR I a p) := by
  induction a generalizing p with
  | nil => rfl
  | cons s ss ih => exact ih (I s p)

theorem evalRL_append {α : Type} (I : Sym → α → α) (a b : List Sym) (p : α) :
    evalRL I (a ++ b) p = evalRL I a (evalRL I b p) := by
  induction a with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, evalRL, ih]

structure WO (α : Type) where
  lt      : α → α → Prop
  irrefl  : ∀ a, ¬ lt a a
  trans   : ∀ {a b c}, lt a b → lt b c → lt a c
  total   : ∀ a b, lt a b ∨ a = b ∨ lt b a
  wf      : WellFounded lt

namespace WO
variable {α : Type} (W : WO α)

def le (a b : α) : Prop := W.lt a b ∨ a = b
def SM (g : α → α) : Prop := ∀ a b, W.lt a b → W.lt (g a) (g b)

theorem le_trans {a b c : α} (h1 : W.le a b) (h2 : W.le b c) : W.le a c := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (W.trans h1 h2)
    · exact Or.inl h1
  · exact h2

theorem le_antisymm {a b : α} (h1 : W.le a b) (h2 : W.le b a) : a = b := by
  rcases h1 with h1 | h
  · rcases h2 with h2 | h'
    · exact False.elim (W.irrefl a (W.trans h1 h2))
    · exact h'.symm
  · exact h

theorem mono {g : α → α} (hg : W.SM g) {a b : α} (h : W.le a b) : W.le (g a) (g b) := by
  rcases h with h | rfl
  · exact Or.inl (hg a b h)
  · exact Or.inr rfl

theorem reflect {g : α → α} (hg : W.SM g) {a b : α} (h : W.le (g a) (g b)) : W.le a b := by
  rcases W.total a b with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1
  · exact False.elim (by
      rcases h with h | h
      · exact W.irrefl _ (W.trans h (hg b a h1))
      · exact W.irrefl (g b) (h ▸ hg b a h1))

theorem inj {g : α → α} (hg : W.SM g) {a b : α} (h : g a = g b) : a = b :=
  W.le_antisymm (W.reflect hg (Or.inr h)) (W.reflect hg (Or.inr h.symm))

/-- A strictly monotone map on a well-order is inflationary. -/
theorem infl {g : α → α} (hg : W.SM g) (x : α) : W.le x (g x) := by
  have key : ∀ y, ¬ W.lt (g y) y := fun y =>
    W.wf.induction (C := fun y => ¬ W.lt (g y) y) y
      (fun z ih hz => ih (g z) hz (hg _ _ hz))
  rcases W.total x (g x) with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (key x h)

end WO

def DigitLike (s : Sym) : Prop := s = f ∨ s = t ∨ s = d0 ∨ s = d1 ∨ s = d2

section
variable {α : Type} (W : WO α) (I : Sym → α → α) (hI : ∀ s, W.SM (I s))
include hI
set_option linter.unusedSectionVars false

/-- LR: the five rules force every point I L x to be fixed by f, t, d0, d1, d2. -/
theorem fixed_LR
    (h2  : ∀ p, W.le (evalLR I [d2, R] p) (evalLR I [t, R] p))
    (h4  : ∀ p, W.le (evalLR I [d0, t] p) (evalLR I [f, d1] p))
    (h5  : ∀ p, W.le (evalLR I [d1, f] p) (evalLR I [f, d2] p))
    (h9  : ∀ p, W.le (evalLR I [L, t] p) (evalLR I [L, d0] p))
    (h11 : ∀ p, W.le (evalLR I [L, f, t] p) (evalLR I [L, d2] p)) (x : α) :
    I f (I L x) = I L x ∧ I t (I L x) = I L x ∧ I d0 (I L x) = I L x ∧
    I d1 (I L x) = I L x ∧ I d2 (I L x) = I L x := by
  -- rule t R → d2 R, reflected through R: t ≥ d2 everywhere
  have htd2 : ∀ y, W.le (I d2 y) (I t y) := fun y => W.reflect (hI R) (h2 y)
  have r11 : W.le (I t (I f (I L x))) (I d2 (I L x)) := h11 x
  have r9  : W.le (I t (I L x)) (I d0 (I L x)) := h9 x
  generalize hu : I L x = u at r11 r9 ⊢
  have r5 : W.le (I f (I d1 u)) (I d2 (I f u)) := h5 u
  have r4 : W.le (I t (I d0 u)) (I d1 (I f u)) := h4 u
  have c1 : W.le (I t u) (I t (I f u)) := W.mono (hI t) (W.infl (hI f) u)
  have e1 : I t (I f u) = I t u := W.le_antisymm (W.le_trans r11 (htd2 u)) c1
  have hf : I f u = u := W.inj (hI t) e1
  have e2 : I t u = I d2 u := W.le_antisymm (W.le_trans c1 r11) (htd2 u)
  rw [hf] at r5 r4
  -- d0 u ≤ t (d0 u) ≤ d1 u ≤ f (d1 u) ≤ d2 u = t u ≤ d0 u
  have a1 : W.le (I d0 u) (I t (I d0 u)) := W.infl (hI t) _
  have a2 : W.le (I d1 u) (I f (I d1 u)) := W.infl (hI f) _
  have up : W.le (I t (I d0 u)) (I t u) := by
    have h := W.le_trans r4 (W.le_trans a2 r5); rw [← e2] at h; exact h
  have e3 : I t (I d0 u) = I d0 u := W.le_antisymm (W.le_trans up r9) a1
  have e4 : I t u = I d0 u := W.le_antisymm r9 (W.le_trans a1 up)
  have ht : I t u = u := W.inj (hI t) (by rw [← e4] at e3; exact e3)
  have hd0 : I d0 u = u := by rw [← e4]; exact ht
  have hd2 : I d2 u = u := by rw [← e2]; exact ht
  have hd1 : I d1 u = u := by
    have lo : W.le u (I d1 u) := by
      have h := W.le_trans a1 r4; rw [hd0] at h; exact h
    have hi : W.le (I d1 u) u := by
      have := W.le_trans a2 r5; rw [hd2] at this; exact this
    exact W.le_antisymm hi lo
  exact ⟨hf, ht, hd0, hd1, hd2⟩

/-- RL: the same five rules force every point I R x to be fixed by f, t, d0, d1, d2. -/
theorem fixed_RL
    (h2  : ∀ p, W.le (evalRL I [d2, R] p) (evalRL I [t, R] p))
    (h4  : ∀ p, W.le (evalRL I [d0, t] p) (evalRL I [f, d1] p))
    (h5  : ∀ p, W.le (evalRL I [d1, f] p) (evalRL I [f, d2] p))
    (h9  : ∀ p, W.le (evalRL I [L, t] p) (evalRL I [L, d0] p))
    (h11 : ∀ p, W.le (evalRL I [L, f, t] p) (evalRL I [L, d2] p)) (x : α) :
    I f (I R x) = I R x ∧ I t (I R x) = I R x ∧ I d0 (I R x) = I R x ∧
    I d1 (I R x) = I R x ∧ I d2 (I R x) = I R x := by
  have r2 : W.le (I d2 (I R x)) (I t (I R x)) := h2 x
  have g11 : ∀ y, W.le (I f (I t y)) (I d2 y) := fun y => W.reflect (hI L) (h11 y)
  have g9 : ∀ y, W.le (I t y) (I d0 y) := fun y => W.reflect (hI L) (h9 y)
  generalize hu : I R x = u at r2 ⊢
  have r5 : W.le (I d1 (I f u)) (I f (I d2 u)) := h5 u
  have r4 : W.le (I d0 (I t u)) (I f (I d1 u)) := h4 u
  -- t u ≥ d2 u ≥ f (t u) ≥ t u
  have a0 : W.le (I t u) (I f (I t u)) := W.infl (hI f) _
  have e1 : I d2 u = I t u := W.le_antisymm r2 (W.le_trans a0 (g11 u))
  have e2 : I f (I t u) = I t u := W.le_antisymm (W.le_trans (g11 u) r2) a0
  -- d1 u ≤ d1 (f u) ≤ f (d2 u) = f (t u) = t u, hence f (d1 u) ≤ t u
  have b1 : W.le (I d1 u) (I t u) := by
    have := W.le_trans (W.mono (hI d1) (W.infl (hI f) u)) r5
    rw [e1, e2] at this; exact this
  have b2 : W.le (I f (I d1 u)) (I t u) := by
    have := W.mono (hI f) b1; rw [e2] at this; exact this
  -- t u ≤ t (t u) ≤ d0 (t u) ≤ f (d1 u) ≤ t u
  have c0 : W.le (I t u) (I t (I t u)) := W.infl (hI t) _
  have c1 : W.le (I t (I t u)) (I t u) := W.le_trans (g9 _) (W.le_trans r4 b2)
  have ht : I t u = u := W.inj (hI t) (W.le_antisymm c1 c0)
  have hd2 : I d2 u = u := e1.trans ht
  have hf : I f u = u := by have := e2; rw [ht] at this; exact this
  have hd0 : I d0 u = u := by
    have lo : W.le u (I d0 u) := W.infl (hI d0) u
    have hi : W.le (I d0 u) u := by
      have := W.le_trans r4 b2; rw [ht] at this; exact this
    exact W.le_antisymm hi lo
  have hd1 : I d1 u = u := by
    have hi : W.le (I d1 u) u := by rw [ht] at b1; exact b1
    exact W.le_antisymm hi (W.infl (hI d1) u)
  exact ⟨hf, ht, hd0, hd1, hd2⟩

theorem fix_word_LR (u : α) (hfix : ∀ s, DigitLike s → I s u = u) :
    ∀ w : List Sym, (∀ s ∈ w, DigitLike s) → evalLR I w u = u := by
  intro w
  induction w with
  | nil => intro _; rfl
  | cons s ss ih =>
    intro hw
    show evalLR I ss (I s u) = u
    rw [hfix s (hw s (List.mem_cons_self ..))]
    exact ih (fun s' h => hw s' (List.mem_cons_of_mem _ h))

theorem fix_word_RL (u : α) (hfix : ∀ s, DigitLike s → I s u = u) :
    ∀ w : List Sym, (∀ s ∈ w, DigitLike s) → evalRL I w u = u := by
  intro w
  induction w with
  | nil => intro _; rfl
  | cons s ss ih =>
    intro hw
    show I s (evalRL I ss u) = u
    rw [ih (fun s' h => hw s' (List.mem_cons_of_mem _ h))]
    exact hfix s (hw s (List.mem_cons_self ..))

/-- MAIN, LR: weak orientation of all 11 rules ⇒ every L w R (w over f, t, d0, d1, d2) has the value of L R. -/
theorem total_collapse_LR
    (hrules : ∀ r ∈ collatzRules, ∀ p, W.le (evalLR I r.2 p) (evalLR I r.1 p))
    (w : List Sym) (hw : ∀ s ∈ w, DigitLike s) (x : α) :
    evalLR I (L :: w ++ [R]) x = evalLR I [L, R] x := by
  obtain ⟨hf, ht, hd0, hd1, hd2⟩ := fixed_LR W I hI
    (hrules ([t, R], [d2, R]) (by decide)) (hrules ([f, d1], [d0, t]) (by decide)) (hrules ([f, d2], [d1, f]) (by decide))
    (hrules ([L, d0], [L, t]) (by decide)) (hrules ([L, d2], [L, f, t]) (by decide)) x
  have hfix : ∀ s, DigitLike s → I s (I L x) = I L x := by
    intro s hs; rcases hs with rfl | rfl | rfl | rfl | rfl <;> assumption
  show evalLR I (w ++ [R]) (I L x) = I R (I L x)
  rw [evalLR_append, fix_word_LR W I hI (I L x) hfix w hw]; rfl

/-- MAIN, RL: the same in the other composition direction. -/
theorem total_collapse_RL
    (hrules : ∀ r ∈ collatzRules, ∀ p, W.le (evalRL I r.2 p) (evalRL I r.1 p))
    (w : List Sym) (hw : ∀ s ∈ w, DigitLike s) (x : α) :
    evalRL I (L :: w ++ [R]) x = evalRL I [L, R] x := by
  obtain ⟨hf, ht, hd0, hd1, hd2⟩ := fixed_RL W I hI
    (hrules ([t, R], [d2, R]) (by decide)) (hrules ([f, d1], [d0, t]) (by decide)) (hrules ([f, d2], [d1, f]) (by decide))
    (hrules ([L, d0], [L, t]) (by decide)) (hrules ([L, d2], [L, f, t]) (by decide)) x
  have hfix : ∀ s, DigitLike s → I s (I R x) = I R x := by
    intro s hs; rcases hs with rfl | rfl | rfl | rfl | rfl <;> assumption
  show I L (evalRL I (w ++ [R]) x) = I L (I R x)
  rw [evalRL_append, show evalRL I [R] x = I R x from rfl, fix_word_RL W I hI (I R x) hfix w hw]

end

#print axioms total_collapse_LR
#print axioms total_collapse_RL
