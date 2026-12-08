/- Collatz-T uses the eleven rules of Yolcu, Aaronson and Heule,
   An Automated Approach to the Collatz Conjecture, §3.2. -/
/-
  Pure Lean 4 (zero imports, zero `sorry`).
  1) `no_ordinal_1d_LR` & `no_ordinal_1d_RL`:
     Over ANY well-order (α, <) — ω, ω², ω^ω, ε₀, or any transfinite ordinal —
     NO strictly monotone 1D interpretation weakly orienting `collatz-T` can
     distinguish ANY two valid Collatz words `L w R` (every digit collapses to
     the identity on the boundary image, using only 5 rules in BOTH LR and RL).
  2) `omega2_escapes_global_rigidity`:
     Proves sharpness at ω²: unlike on Nat, a strictly monotone interpretation
     on ω² CAN weakly orient all 11 rules globally AND strictly orient `f R → R`
     at every (0, b) — yet still does zero work on any `L w R` word.
-/

-- ── Abstract Well-Orders (pure Init, no Mathlib) ────────────────────────────

universe carrier

structure WellOrder (α : Type carrier) where
  lt         : α → α → Prop
  irrefl     : ∀ a, ¬ lt a a
  trans      : ∀ {a b c}, lt a b → lt b c → lt a c
  trichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a
  wf         : WellFounded lt

def WellOrder.le {α : Type carrier} (W : WellOrder α) (a b : α) : Prop :=
  W.lt a b ∨ a = b

private theorem WellOrder.le_refl {α : Type carrier} (W : WellOrder α) (a : α) : W.le a a :=
  Or.inr rfl

private theorem WellOrder.le_trans {α : Type carrier} (W : WellOrder α) {a b c : α}
    (h1 : W.le a b) (h2 : W.le b c) : W.le a c := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (W.trans h1 h2)
    · exact Or.inl h1
  · exact h2

private theorem WellOrder.le_antisymm {α : Type carrier} (W : WellOrder α) {a b : α}
    (h1 : W.le a b) (h2 : W.le b a) : a = b := by
  rcases h1 with h1 | heq
  · rcases h2 with h2 | heq'
    · exact False.elim (W.irrefl a (W.trans h1 h2))
    · exact heq'.symm
  · exact heq

def StrictMonoWO {α : Type carrier} (W : WellOrder α) (g : α → α) : Prop :=
  ∀ a b, W.lt a b → W.lt (g a) (g b)

private theorem mono_of_strictMonoWO {α : Type carrier} (W : WellOrder α) {g : α → α}
    (hg : StrictMonoWO W g) {a b : α} (h : W.le a b) : W.le (g a) (g b) := by
  rcases h with hlt | rfl
  · exact Or.inl (hg a b hlt)
  · exact Or.inr rfl

private theorem le_of_strictMonoWO {α : Type carrier} (W : WellOrder α) {g : α → α}
    (hg : StrictMonoWO W g) {a b : α} (h : W.le (g a) (g b)) : W.le a b := by
  rcases W.trichotomy a b with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr heq
  · exfalso
    have hlt' : W.lt (g b) (g a) := hg b a hgt
    rcases h with hlt2 | heq2
    · exact W.irrefl (g a) (W.trans hlt2 hlt')
    · rw [heq2] at hlt'
      exact W.irrefl (g b) hlt'

/-- Classic transfinite lemma: every strictly monotone map on a well-order satisfies x ≤ g(x). -/
private theorem inflationary_of_strictMono {α : Type carrier} (W : WellOrder α)
    {g : α → α} (hg : StrictMonoWO W g) (x : α) : W.le x (g x) := by
  have hacc : Acc W.lt x := W.wf.apply x
  induction hacc with
  | intro a _ ih =>
    rcases W.trichotomy a (g a) with hlt | heq | hgt
    · exact Or.inl hlt
    · exact Or.inr heq
    · exfalso
      have h1 : W.le (g a) (g (g a)) := ih (g a) hgt
      have h2 : W.lt (g (g a)) (g a) := hg (g a) a hgt
      rcases h1 with hlt' | heq'
      · exact W.irrefl (g a) (W.trans hlt' h2)
      · rw [← heq'] at h2
        exact W.irrefl (g a) h2

-- ── 11-rule Collatz rewriting system ────────────────────────────────────────

inductive Sym where
  | f | t | d0 | d1 | d2 | L | R
  deriving DecidableEq, Repr

open Sym

def IsDigit : Sym → Prop
  | L => False
  | R => False
  | _ => True

def collatzRules : List (List Sym × List Sym) :=
  [ ([f, R], [R]),
    ([t, R], [d2, R]),
    ([f, d0], [d0, f]),
    ([f, d1], [d0, t]),
    ([f, d2], [d1, f]),
    ([t, d0], [d1, t]),
    ([t, d1], [d2, f]),
    ([t, d2], [d2, t]),
    ([L, d0], [L, t]),
    ([L, d1], [L, f, f]),
    ([L, d2], [L, f, t]) ]

/-- Left-to-right composition: [a b](x) = b(a(x)). -/
def evalLR {α : Type carrier} (I : Sym → α → α) : List Sym → α → α
  | [],      x => x
  | s :: ss, x => evalLR I ss (I s x)

/-- Right-to-left composition: [a b](x) = a(b(x)). -/
def evalRL {α : Type carrier} (I : Sym → α → α) : List Sym → α → α
  | [],      x => x
  | s :: ss, x => I s (evalRL I ss x)

private theorem evalLR_append {α : Type carrier} (I : Sym → α → α) (u v : List Sym) (x : α) :
    evalLR I (u ++ v) x = evalLR I v (evalLR I u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons s us ih => exact ih (I s x)

private theorem evalRL_append {α : Type carrier} (I : Sym → α → α) (u v : List Sym) (x : α) :
    evalRL I (u ++ v) x = evalRL I u (evalRL I v x) := by
  induction u with
  | nil => rfl
  | cons s us ih => exact congrArg (I s) ih

private theorem evalLR_digits_fixed {α : Type carrier} (I : Sym → α → α) (y : α) (w : List Sym)
    (hfix : ∀ s, IsDigit s → I s y = y) (hw : ∀ s ∈ w, IsDigit s) :
    evalLR I w y = y := by
  induction w with
  | nil => rfl
  | cons s ws ih =>
    simp only [evalLR]
    rw [hfix s (hw s (by simp))]
    exact ih (fun s' hs' => hw s' (by simp [hs']))

private theorem evalRL_digits_fixed {α : Type carrier} (I : Sym → α → α) (y : α) (w : List Sym)
    (hfix : ∀ s, IsDigit s → I s y = y) (hw : ∀ s ∈ w, IsDigit s) :
    evalRL I w y = y := by
  induction w with
  | nil => rfl
  | cons s ws ih =>
    simp only [evalRL]
    rw [ih (fun s' hs' => hw s' (by simp [hs']))]
    exact hfix s (hw s (by simp))

-- ═══════════════════════════════════════════════════════════════════════════
-- PART 1: Transfinite Collapse on Every Collatz Word `L w R` (LR and RL)
-- ═══════════════════════════════════════════════════════════════════════════

/--
  Over ANY well-order (α, <), any strictly monotone LR interpretation weakly
  orienting `collatz-T` collapses every valid Collatz string `L w R` to the
  common value `I R (I L x)` at input `x` — making strict decrease on any orbit impossible.
-/
theorem no_ordinal_1d_LR {α : Type carrier} (W : WellOrder α)
    (I : Sym → α → α)
    (hmono : ∀ s, StrictMonoWO W (I s))
    (hweak : ∀ r ∈ collatzRules, ∀ x, W.le (evalLR I r.2 x) (evalLR I r.1 x)) :
    ∀ (w : List Sym), (∀ s ∈ w, IsDigit s) → ∀ x,
      evalLR I (L :: (w ++ [R])) x = I R (I L x) := by
  have h_tR : ∀ x, W.le (I R (I d2 x)) (I R (I t x))       := hweak ([t, R], [d2, R])    (by decide)
  have h_L2 : ∀ x, W.le (I t (I f (I L x))) (I d2 (I L x)) := hweak ([L, d2], [L, f, t]) (by decide)
  have h_L0 : ∀ x, W.le (I t (I L x)) (I d0 (I L x))       := hweak ([L, d0], [L, t])    (by decide)
  have h_f2 : ∀ x, W.le (I f (I d1 x)) (I d2 (I f x))      := hweak ([f, d2], [d1, f])   (by decide)
  have h_f1 : ∀ x, W.le (I t (I d0 x)) (I d1 (I f x))      := hweak ([f, d1], [d0, t])   (by decide)

  have hd2_le_t : ∀ z, W.le (I d2 z) (I t z) :=
    fun z => le_of_strictMonoWO W (hmono R) (h_tR z)

  intro w hw x
  have hf : I f (I L x) = I L x := by
    have h1 : W.le (I t (I f (I L x))) (I t (I L x)) := W.le_trans (h_L2 x) (hd2_le_t (I L x))
    have h2 : W.le (I f (I L x)) (I L x) := le_of_strictMonoWO W (hmono t) h1
    exact W.le_antisymm h2 (inflationary_of_strictMono W (hmono f) (I L x))

  have hd1_le_d2 : W.le (I d1 (I L x)) (I d2 (I L x)) := by
    have h1 := h_f2 (I L x)
    rw [hf] at h1
    exact W.le_trans (inflationary_of_strictMono W (hmono f) (I d1 (I L x))) h1

  have ht0_le_d1 : W.le (I t (I d0 (I L x))) (I d1 (I L x)) := by
    have h1 := h_f1 (I L x)
    rw [hf] at h1
    exact h1

  have h0 : I d0 (I L x) = I L x := by
    have h1 : W.le (I t (I d0 (I L x))) (I t (I L x)) :=
      W.le_trans ht0_le_d1 (W.le_trans hd1_le_d2 (hd2_le_t (I L x)))
    have h2 : W.le (I d0 (I L x)) (I L x) := le_of_strictMonoWO W (hmono t) h1
    exact W.le_antisymm h2 (inflationary_of_strictMono W (hmono d0) (I L x))

  have ht : I t (I L x) = I L x := by
    have h1 : W.le (I t (I L x)) (I L x) := by have h := h_L0 x; rw [h0] at h; exact h
    exact W.le_antisymm h1 (inflationary_of_strictMono W (hmono t) (I L x))

  have h2 : I d2 (I L x) = I L x := by
    have hhi : W.le (I d2 (I L x)) (I L x) := by have h := hd2_le_t (I L x); rw [ht] at h; exact h
    exact W.le_antisymm hhi (inflationary_of_strictMono W (hmono d2) (I L x))

  have h1 : I d1 (I L x) = I L x := by
    have hhi : W.le (I d1 (I L x)) (I L x) := by simpa only [h2] using hd1_le_d2
    exact W.le_antisymm hhi (inflationary_of_strictMono W (hmono d1) (I L x))

  have hfix : ∀ s, IsDigit s → I s (I L x) = I L x := by
    intro s hs
    cases s with
    | f  => exact hf
    | t  => exact ht
    | d0 => exact h0
    | d1 => exact h1
    | d2 => exact h2
    | L  => exact False.elim hs
    | R  => exact False.elim hs

  simp only [evalLR]
  rw [evalLR_append, evalLR_digits_fixed I (I L x) w hfix hw]
  rfl

/--
  Same transfinite collapse for right-to-left composition (`evalRL`), using the
  exact same 5 rules: every valid Collatz string `L w R` collapses to `I L (I R x)`.
-/
theorem no_ordinal_1d_RL {α : Type carrier} (W : WellOrder α)
    (I : Sym → α → α)
    (hmono : ∀ s, StrictMonoWO W (I s))
    (hweak : ∀ r ∈ collatzRules, ∀ x, W.le (evalRL I r.2 x) (evalRL I r.1 x)) :
    ∀ (w : List Sym), (∀ s ∈ w, IsDigit s) → ∀ x,
      evalRL I (L :: (w ++ [R])) x = I L (I R x) := by
  have h_tR : ∀ x, W.le (I d2 (I R x)) (I t (I R x))       := hweak ([t, R], [d2, R])    (by decide)
  have h_L2 : ∀ x, W.le (I L (I f (I t x))) (I L (I d2 x)) := hweak ([L, d2], [L, f, t]) (by decide)
  have h_L0 : ∀ x, W.le (I L (I t x)) (I L (I d0 x))       := hweak ([L, d0], [L, t])    (by decide)
  have h_f2 : ∀ x, W.le (I d1 (I f x)) (I f (I d2 x))      := hweak ([f, d2], [d1, f])   (by decide)
  have h_f1 : ∀ x, W.le (I d0 (I t x)) (I f (I d1 x))      := hweak ([f, d1], [d0, t])   (by decide)

  have hft_le_d2 : ∀ z, W.le (I f (I t z)) (I d2 z) :=
    fun z => le_of_strictMonoWO W (hmono L) (h_L2 z)
  have ht_le_d0 : ∀ z, W.le (I t z) (I d0 z) :=
    fun z => le_of_strictMonoWO W (hmono L) (h_L0 z)

  intro w hw x
  have hft_eq_t : I f (I t (I R x)) = I t (I R x) := by
    have hhi : W.le (I f (I t (I R x))) (I t (I R x)) := W.le_trans (hft_le_d2 (I R x)) (h_tR x)
    exact W.le_antisymm hhi (inflationary_of_strictMono W (hmono f) (I t (I R x)))

  have hd2_eq_t : I d2 (I R x) = I t (I R x) := by
    have hlo : W.le (I t (I R x)) (I d2 (I R x)) :=
      W.le_trans (inflationary_of_strictMono W (hmono f) (I t (I R x))) (hft_le_d2 (I R x))
    exact W.le_antisymm (h_tR x) hlo

  have hd1_le_t : W.le (I d1 (I R x)) (I t (I R x)) := by
    have h1 : W.le (I d1 (I R x)) (I d1 (I f (I R x))) :=
      mono_of_strictMonoWO W (hmono d1) (inflationary_of_strictMono W (hmono f) (I R x))
    have h2 : W.le (I d1 (I f (I R x))) (I f (I d2 (I R x))) := h_f2 (I R x)
    rw [hd2_eq_t, hft_eq_t] at h2
    exact W.le_trans h1 h2

  have ht : I t (I R x) = I R x := by
    have h1 : W.le (I t (I t (I R x))) (I d0 (I t (I R x))) := ht_le_d0 (I t (I R x))
    have h2 : W.le (I d0 (I t (I R x))) (I f (I d1 (I R x))) := h_f1 (I R x)
    have h3 : W.le (I f (I d1 (I R x))) (I f (I t (I R x))) :=
      mono_of_strictMonoWO W (hmono f) hd1_le_t
    rw [hft_eq_t] at h3
    have h4 : W.le (I t (I t (I R x))) (I t (I R x)) := W.le_trans h1 (W.le_trans h2 h3)
    have hhi : W.le (I t (I R x)) (I R x) := le_of_strictMonoWO W (hmono t) h4
    exact W.le_antisymm hhi (inflationary_of_strictMono W (hmono t) (I R x))

  have hf : I f (I R x) = I R x := by have h := hft_eq_t; rw [ht] at h; exact h
  have h2 : I d2 (I R x) = I R x := by have h := hd2_eq_t; rw [ht] at h; exact h

  have h1 : I d1 (I R x) = I R x := by
    have hhi : W.le (I d1 (I R x)) (I R x) := by have h := hd1_le_t; rw [ht] at h; exact h
    exact W.le_antisymm hhi (inflationary_of_strictMono W (hmono d1) (I R x))

  have h0 : I d0 (I R x) = I R x := by
    have hhi : W.le (I d0 (I R x)) (I R x) := by
      have h := h_f1 (I R x); rw [ht, h1, hf] at h; exact h
    exact W.le_antisymm hhi (inflationary_of_strictMono W (hmono d0) (I R x))

  have hfix : ∀ s, IsDigit s → I s (I R x) = I R x := by
    intro s hs
    cases s with
    | f  => exact hf
    | t  => exact ht
    | d0 => exact h0
    | d1 => exact h1
    | d2 => exact h2
    | L  => exact False.elim hs
    | R  => exact False.elim hs

  simp only [evalRL]
  rw [evalRL_append]
  change I L (evalRL I w (I R x)) = I L (I R x)
  rw [evalRL_digits_fixed I (I R x) w hfix hw]

#print axioms no_ordinal_1d_LR
#print axioms no_ordinal_1d_RL
/- Lower bound for global movement on a total well-order.

If a digit fixes the image of a strictly increasing boundary map, any point it
moves generates an ordered copy of lexicographic Nat × Nat in the carrier.
The different rows are obtained by iterating the boundary map.
-/
namespace BoundaryThreshold

def iter {α : Type carrier} (g : α → α) : Nat → α → α
  | 0, x => x
  | n+1, x => g (iter g n x)

private theorem iter_comm {α : Type carrier} (g : α → α) (n : Nat) (x : α) :
    iter g n (g x) = g (iter g n x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg g ih

private theorem iter_strict {α : Type carrier} (W : WellOrder α) (g : α → α)
    (hg : StrictMonoWO W g) (n : Nat) : StrictMonoWO W (iter g n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih => exact fun a b h => hg _ _ (ih a b h)

private theorem increasing_seq {α : Type carrier} (W : WellOrder α) (s : Nat → α)
    (h : ∀ i, W.lt (s i) (s (i+1))) {i j : Nat} (hij : i < j) : W.lt (s i) (s j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i = j
    · subst j; exact h i
    · exact W.trans (ih (by omega)) (h j)

def Lex (p q : Nat × Nat) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

/-- A moved point below an entire fixed boundary image forces order type at least ω². -/
theorem embeds_omega_sq {α : Type carrier} (W : WellOrder α) (B D : α → α)
    (hB : StrictMonoWO W B) (hD : StrictMonoWO W D)
    (fixed : ∀ a, D (B a) = B a) (x : α) (moved : D x ≠ x) :
    ∃ e : Nat × Nat → α, ∀ p q, Lex p q → W.lt (e p) (e q) := by
  have xd : W.lt x (D x) := (inflationary_of_strictMono W hD x).resolve_right (Ne.symm moved)
  have xb : W.lt x (B x) := by
    rcases inflationary_of_strictMono W hB x with h | he
    · exact h
    · have h := fixed x
      rw [← he] at h
      exact False.elim (moved h)
  let a := fun k => iter D k x
  have adjacent : ∀ k, W.lt (a k) (a (k+1)) := by
    intro k
    have h := iter_strict W D hD k _ _ xd
    rwa [iter_comm] at h
  have below : ∀ k, W.lt (a k) (B x) := by
    intro k
    induction k with
    | zero => exact xb
    | succ k ih =>
      have h := hD _ _ ih
      rw [fixed] at h
      exact h
  let e := fun (p : Nat × Nat) => iter B p.1 (a p.2)
  refine ⟨e, ?_⟩
  intro ⟨i,m⟩ ⟨j,n⟩ hpq
  rcases hpq with hij | ⟨he, hmn⟩
  · have row : W.lt (iter B i (a m)) (iter B (i+1) x) := by
      have h := iter_strict W B hB i _ _ (below m)
      rwa [iter_comm] at h
    have later : W.le (iter B (i+1) x) (iter B j x) := by
      have hnext : ∀ k, W.lt (iter B k x) (iter B (k+1) x) := by
        intro k
        have h := iter_strict W B hB k _ _ xb
        rwa [iter_comm] at h
      change i < j at hij
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hij) with heq | hlt
      · exact Or.inr (congrArg (fun k => iter B k x) heq)
      · exact Or.inl (increasing_seq W _ hnext hlt)
    have last : W.le (iter B j x) (iter B j (a n)) := by
      exact mono_of_strictMonoWO W (iter_strict W B hB j)
        (inflationary_of_strictMono W (iter_strict W D hD n) x)
    rcases W.le_trans later last with ht | ht
    · exact W.trans row ht
    · change W.lt (iter B i (a m)) (iter B j (a n))
      exact ht ▸ row
  · change i = j at he
    subst j
    exact iter_strict W B hB i _ _ (increasing_seq W a adjacent hmn)

/-- LR specialization to any one of the five digits of Collatz-T. -/
theorem collatz_lower_LR {α : Type carrier} (W : WellOrder α) (I : Sym → α → α)
    (hm : ∀ s, StrictMonoWO W (I s))
    (hw : ∀ r ∈ collatzRules, ∀ x, W.le (evalLR I r.2 x) (evalLR I r.1 x))
    (s : Sym) (hs : IsDigit s) (x : α) (moves : I s x ≠ x) :
    ∃ e : Nat × Nat → α, ∀ p q, Lex p q → W.lt (e p) (e q) := by
  apply embeds_omega_sq W (I L) (I s) (hm L) (hm s) _ x moves
  intro z
  have h := no_ordinal_1d_LR W I hm hw [s] (by simpa using hs) z
  change I R (I s (I L z)) = I R (I L z) at h
  exact W.le_antisymm (le_of_strictMonoWO W (hm R) (Or.inr h))
    (le_of_strictMonoWO W (hm R) (Or.inr h.symm))

theorem collatz_lower_RL {α : Type carrier} (W : WellOrder α) (I : Sym → α → α)
    (hm : ∀ s, StrictMonoWO W (I s))
    (hw : ∀ r ∈ collatzRules, ∀ x, W.le (evalRL I r.2 x) (evalRL I r.1 x))
    (s : Sym) (hs : IsDigit s) (x : α) (moves : I s x ≠ x) :
    ∃ e : Nat × Nat → α, ∀ p q, Lex p q → W.lt (e p) (e q) := by
  apply embeds_omega_sq W (I R) (I s) (hm R) (hm s) _ x moves
  intro z
  have h := no_ordinal_1d_RL W I hm hw [s] (by simpa using hs) z
  change I L (I s (I R z)) = I L (I R z) at h
  exact W.le_antisymm (le_of_strictMonoWO W (hm L) (Or.inr h))
    (le_of_strictMonoWO W (hm L) (Or.inr h.symm))

end BoundaryThreshold
#print axioms BoundaryThreshold.collatz_lower_LR
#print axioms BoundaryThreshold.collatz_lower_RL

namespace SharpWitness

abbrev P := Nat × Nat

def D (p : P) : P := if p.1 = 0 then (p.1, p.2+1) else p
def B (p : P) : P := (p.1+1, p.2)

def W2 : WellOrder P where
  lt := BoundaryThreshold.Lex
  irrefl := by intro ⟨a,b⟩ h; unfold BoundaryThreshold.Lex at h; simp at h
  trans := by
    intro ⟨a,b⟩ ⟨c,d⟩ ⟨i,j⟩ h k
    change a < c ∨ (a=c ∧ b<d) at h
    change c < i ∨ (c=i ∧ d<j) at k
    change a < i ∨ (a=i ∧ b<j)
    omega
  trichotomy := by
    intro ⟨a,b⟩ ⟨c,d⟩
    simp [BoundaryThreshold.Lex,Prod.mk.injEq]
    omega
  wf := by
    constructor
    intro ⟨a,b⟩
    induction a using Nat.strongRecOn generalizing b with
    | ind a outer =>
      induction b using Nat.strongRecOn with
      | ind b inner =>
        constructor
        intro ⟨c,d⟩ h
        change c<a ∨ (c=a ∧ d<b) at h
        rcases h with ha | ⟨rfl,hb⟩
        · exact outer c ha d
        · exact inner d hb

def I : Sym → P → P
  | L => B
  | R => id
  | _ => D

theorem allStrict (s : Sym) : StrictMonoWO W2 (I s) := by
  intro ⟨a,b⟩ ⟨c,d⟩ h
  change a<c ∨ (a=c ∧ b<d) at h
  cases s <;> simp only [I,D,B,id,W2,BoundaryThreshold.Lex]
  all_goals by_cases ha : a = 0 <;> by_cases hc : c = 0 <;> simp_all <;> omega

private theorem DB (p : P) : D (B p) = B p := by simp [D,B]
private theorem inflation (p : P) : W2.le p (D p) := inflationary_of_strictMono W2 (allStrict f) p

theorem weakAll : ∀ r ∈ collatzRules, ∀ p, W2.le (evalLR I r.2 p) (evalLR I r.1 p) := by
  intro r hr p
  simp [collatzRules] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact inflation p
  all_goals simp only [evalLR,I,id,DB] <;> exact Or.inr rfl

theorem omega2_escapes_global_rigidity :
    (∀ s, StrictMonoWO W2 (I s)) ∧
    (∀ r ∈ collatzRules, ∀ p, W2.le (evalLR I r.2 p) (evalLR I r.1 p)) ∧
    (∀ b, W2.lt (evalLR I [R] (0,b)) (evalLR I [f,R] (0,b))) ∧
    (∀ w, (∀ s ∈ w, IsDigit s) → ∀ p, evalLR I (L :: (w ++ [R])) p = B p) := by
  refine ⟨allStrict, weakAll, ?_, no_ordinal_1d_LR W2 I allStrict weakAll⟩
  intro b
  exact Or.inr ⟨rfl,Nat.lt_succ_self _⟩

end SharpWitness
#print axioms SharpWitness.omega2_escapes_global_rigidity

namespace HWCertificate

def hwLe (p q : Nat × Nat) : Prop :=
  p.1 ≤ q.1 ∧ p.2 ≤ q.2

def hwLt (p q : Nat × Nat) : Prop :=
  p.1 < q.1 ∧ p.2 ≤ q.2

def WeakMonoHW (g : Nat × Nat → Nat × Nat) : Prop :=
  ∀ p q, hwLe p q → hwLe (g p) (g q)

def StrictMonoHW (g : Nat × Nat → Nat × Nat) : Prop :=
  ∀ p q, hwLt p q → hwLt (g p) (g q)

-- ── 1-bit nonlinear witness on Nat × Nat ────────────────────────────────────

def phiR (y : Nat) : Nat :=
  if 3 ≤ y then 1 else 0

private theorem phiR_mono {a b : Nat} (h : a ≤ b) : phiR a ≤ phiR b := by
  unfold phiR
  split <;> split <;> omega

private theorem phiR_tR (y : Nat) : phiR (3 * y + 2) ≤ phiR (2 * y + 1) := by
  unfold phiR
  split <;> split <;> omega

def hwI : Sym → (Nat × Nat) → (Nat × Nat)
  | L,  (x, _) => (x, 1)
  | f,  (x, y) => (x, 2 * y)
  | t,  (x, y) => (x, 2 * y + 1)
  | d0, (x, y) => (x, 3 * y)
  | d1, (x, y) => (x, 3 * y + 1)
  | d2, (x, y) => (x, 3 * y + 2)
  | R,  (x, y) => (x + phiR y, 0)

/--
  Over the Hofbauer–Waldmann partial order on `Nat × Nat`, `L w R` collapse fails:
  all 11 rules are weakly oriented globally, every symbol is weakly and strictly
  HW-monotone, and `L f f R` strictly dominates `L f R` at every input `(x, y)`.
-/
theorem hw2_escapes_lwr_collapse :
    (∀ s, WeakMonoHW (hwI s)) ∧
    (∀ s, StrictMonoHW (hwI s)) ∧
    (∀ r ∈ collatzRules, ∀ p, hwLe (evalLR hwI r.2 p) (evalLR hwI r.1 p)) ∧
    (∀ p, hwLt (evalLR hwI [L, f, R] p) (evalLR hwI [L, f, f, R] p)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨hx, hy⟩
    have hφ : phiR y₁ ≤ phiR y₂ := phiR_mono hy
    cases s <;> simp only [hwI, hwLe] <;> omega
  · intro s ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨hx, hy⟩
    have hφ : phiR y₁ ≤ phiR y₂ := phiR_mono hy
    cases s <;> simp only [hwI, hwLt] <;> omega
  · intro r hr ⟨x, y⟩
    have hfR : phiR y ≤ phiR (2 * y) := phiR_mono (by omega)
    have htR : phiR (3 * y + 2) ≤ phiR (2 * y + 1) := phiR_tR y
    simp [collatzRules] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [evalLR, hwI, hwLe] <;> omega
  · intro ⟨x, y⟩
    simp [evalLR, hwI, hwLt, phiR]

-- ── Exact plateau ceiling of the base-2/base-3 embedding ────────────────────

private theorem phiR_plateau_aux (φ : Nat → Nat)
    (hmono : ∀ a b, a ≤ b → φ a ≤ φ b)
    (htR : ∀ y, φ (3 * y + 2) ≤ φ (2 * y + 1)) :
    ∀ k m, 3 ≤ m → m ≤ k + 3 → φ m = φ 3 := by
  intro k
  induction k with
  | zero =>
    intro m hlo hhi
    have hm : m = 3 := by omega
    rw [hm]
  | succ k ih =>
    intro m hlo hhi
    by_cases hle : m ≤ k + 3
    · exact ih m hlo hle
    · have hm : m = k + 4 := by omega
      rw [hm]
      have hy_lo : 3 ≤ 2 * ((k + 2) / 2) + 1 := by omega
      have hy_hi : 2 * ((k + 2) / 2) + 1 ≤ k + 3 := by omega
      have hy_cov : k + 4 ≤ 3 * ((k + 2) / 2) + 2 := by omega
      have h1 : φ 3 ≤ φ (k + 4) := hmono 3 (k + 4) (by omega)
      have h2 : φ (k + 4) ≤ φ (3 * ((k + 2) / 2) + 2) := hmono (k + 4) _ hy_cov
      have h3 : φ (3 * ((k + 2) / 2) + 2) ≤ φ (2 * ((k + 2) / 2) + 1) := htR ((k + 2) / 2)
      have h4 : φ (2 * ((k + 2) / 2) + 1) = φ 3 := ih _ hy_lo hy_hi
      omega

/--
  Any weakly increasing readout `φ : Nat → Nat` compatible with `t R → 2 R`
  under the exact Collatz embedding is pinned to `φ 2 = φ 1` and a constant
  plateau `φ n = φ 3` for all `n ≥ 3`.
-/
theorem phiR_rigidity (φ : Nat → Nat)
    (hmono : ∀ a b, a ≤ b → φ a ≤ φ b)
    (htR : ∀ y, φ (3 * y + 2) ≤ φ (2 * y + 1)) :
    φ 2 = φ 1 ∧ ∀ n, 3 ≤ n → φ n = φ 3 := by
  constructor
  · have h1 : φ 1 ≤ φ 2 := hmono 1 2 (by omega)
    have h2 := htR 0
    simp only [Nat.mul_zero, Nat.zero_add] at h2
    omega
  · intro n hn
    exact phiR_plateau_aux φ hmono htR (n - 3) n hn (by omega)

end HWCertificate

namespace HW2CanonicalSteps

/-- One step of the shortcut Collatz map. -/
def step (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The two equalities from the readout rigidity theorem suffice. -/
theorem strict_drop_iff (φ : Nat → Nat)
    (hsmall : φ 2 = φ 1)
    (hplateau : ∀ n, 3 ≤ n → φ n = φ 3)
    (n : Nat) (hpos : 0 < n) :
    φ (step n) < φ n ↔ n = 4 ∧ φ 2 < φ 3 := by
  by_cases hfour : n = 4
  · subst n
    change φ 2 < φ 4 ↔ 4 = 4 ∧ φ 2 < φ 3
    simp [hplateau 4 (by decide)]
  · have hstep : φ (step n) = φ n := by
      by_cases hlarge : 3 ≤ n
      · have htlarge : 3 ≤ step n := by
          unfold step
          split <;> omega
        exact (hplateau (step n) htlarge).trans (hplateau n hlarge).symm
      · have hsmalln : n = 1 ∨ n = 2 := by omega
        rcases hsmalln with rfl | rfl
        · exact hsmall
        · exact hsmall.symm
    simp [hstep, hfour]

/-- The threshold at three realizes the strict edge. -/
def threshold (n : Nat) : Nat := if 3 ≤ n then 1 else 0

theorem threshold_mono (a b : Nat) (hab : a ≤ b) :
    threshold a ≤ threshold b := by
  unfold threshold
  split <;> split <;> omega

theorem threshold_tR (y : Nat) :
    threshold (3 * y + 2) ≤ threshold (2 * y + 1) := by
  unfold threshold
  split <;> split <;> omega

theorem threshold_strict_drop_iff (n : Nat) (hpos : 0 < n) :
    threshold (step n) < threshold n ↔ n = 4 := by
  have hplateau (m : Nat) (hm : 3 ≤ m) : threshold m = threshold 3 := by
    simp [threshold, hm]
  simpa [threshold] using strict_drop_iff threshold (by decide) hplateau n hpos

end HW2CanonicalSteps

/-- On positive canonical integers, a strict decrease through *any* admissible
    monotone readout of this exact mixed-base construction can occur only at 4 → 2. -/
theorem admissible_readout_drop_iff (φ : Nat → Nat)
    (mono : ∀ a b, a ≤ b → φ a ≤ φ b)
    (tr : ∀ y, φ (3*y+2) ≤ φ (2*y+1)) (n : Nat) (hn : 0 < n) :
    φ (HW2CanonicalSteps.step n) < φ n ↔ n = 4 ∧ φ 2 < φ 3 := by
  obtain ⟨eq12, plateau⟩ := HWCertificate.phiR_rigidity φ mono tr
  exact HW2CanonicalSteps.strict_drop_iff φ eq12 plateau n hn

#print axioms HWCertificate.hw2_escapes_lwr_collapse
#print axioms HWCertificate.phiR_rigidity
#print axioms admissible_readout_drop_iff
#print axioms HW2CanonicalSteps.threshold_strict_drop_iff

/-- For right-to-left evaluation, the boundary rule fR → R is equal at every
    valuation on every well-order satisfying the hypotheses. -/
theorem right_boundary_fR_equal {α : Type carrier} (W : WellOrder α) (I : Sym → α → α)
    (hm : ∀ s, StrictMonoWO W (I s))
    (hw : ∀ r ∈ collatzRules, ∀ x, W.le (evalRL I r.2 x) (evalRL I r.1 x)) (x : α) :
    evalRL I [f,R] x = evalRL I [R] x := by
  have h := no_ordinal_1d_RL W I hm hw [f] (by simp [IsDigit]) x
  change I L (I f (I R x)) = I L (I R x) at h
  exact W.le_antisymm (le_of_strictMonoWO W (hm L) (Or.inr h))
    (le_of_strictMonoWO W (hm L) (Or.inr h.symm))

#print axioms right_boundary_fR_equal

/-!
# One-dimensional boundary rigidity for the mixed-base Collatz system

The eleven rules are those of Yolcu, Aaronson and Heule, *An Automated Approach
to the Collatz Conjecture*, §3 (the table following Example 3.13).
The carrier can be any well-ordered set. Each letter acts by a strictly
increasing self-map; an oriented rule means that the right-hand side is
pointwise at most the left-hand side. We give both conventions for reading
compositions. Neither theorem assumes additivity, multiplication, or continuity.
-/
namespace CollatzOrdinalRigidity

universe u

structure WellOrder (α : Type u) where
  lt : α → α → Prop
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  compare : ∀ x y, lt x y ∨ x = y ∨ lt y x
  wf : WellFounded lt

namespace WellOrder

variable {α : Type u} (O : WellOrder α)

def Le (x y : α) : Prop := x = y ∨ O.lt x y
def Increasing (f : α → α) : Prop := ∀ {x y}, O.lt x y → O.lt (f x) (f y)

theorem chain {x y z : α} (h : O.Le x y) (k : O.Le y z) : O.Le x z := by
  rcases h with rfl | h
  · exact k
  rcases k with rfl | k
  · exact Or.inr h
  · exact Or.inr (O.trans h k)

theorem no_reverse {x y : α} (h : O.lt x y) : ¬ O.Le y x := by
  rintro (rfl | k)
  · exact O.irrefl _ h
  · exact O.irrefl _ (O.trans h k)

theorem equal {x y : α} (h : O.Le x y) (k : O.Le y x) : x = y := by
  rcases h with e | h
  · exact e
  · exact False.elim (O.no_reverse h k)

theorem map_le {f : α → α} (s : O.Increasing f) {x y} (h : O.Le x y) : O.Le (f x) (f y) := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (s h)

theorem reflect_le {f : α → α} (s : O.Increasing f) {x y} (h : O.Le (f x) (f y)) : O.Le x y := by
  rcases O.compare x y with k | k | k
  · exact Or.inr k
  · exact Or.inl k
  · exact False.elim (O.no_reverse (s k) h)

theorem inflation {f : α → α} (s : O.Increasing f) (x : α) : O.Le x (f x) := by
  induction x using O.wf.induction with
  | h x ih =>
    rcases O.compare x (f x) with k | k | k
    · exact Or.inr k
    · exact Or.inl k
    · exact False.elim (O.no_reverse (s k) (ih (f x) k))

end WellOrder

inductive Digit | f | t | zero | one | two
inductive Letter | digit (d : Digit) | left | right
abbrev f := Letter.digit .f
abbrev t := Letter.digit .t
abbrev z := Letter.digit .zero
abbrev o := Letter.digit .one
abbrev g := Letter.digit .two
abbrev L := Letter.left
abbrev R := Letter.right

inductive Rule : List Letter → List Letter → Prop
  | even : Rule [f, R] [R]
  | odd : Rule [t, R] [g, R]
  | fZero : Rule [f, z] [z, f]
  | fOne : Rule [f, o] [z, t]
  | fTwo : Rule [f, g] [o, f]
  | tZero : Rule [t, z] [o, t]
  | tOne : Rule [t, o] [g, f]
  | tTwo : Rule [t, g] [g, t]
  | leftZero : Rule [L, z] [L, t]
  | leftOne : Rule [L, o] [L, f, f]
  | leftTwo : Rule [L, g] [L, f, t]

variable {α : Type u}

def evalLR (I : Letter → α → α) : List Letter → α → α
  | [], p => p
  | a :: w, p => evalLR I w (I a p)

def evalRL (I : Letter → α → α) : List Letter → α → α
  | [], p => p
  | a :: w, p => I a (evalRL I w p)

def Orients (O : WellOrder α) (eval : List Letter → α → α) : Prop :=
  ∀ {u v}, Rule u v → ∀ p, O.Le (eval v p) (eval u p)

/- The same five inequalities suffice in both conventions. -/
structure BoundaryRules (O : WellOrder α) (eval : List Letter → α → α) : Prop where
  odd : ∀ p, O.Le (eval [g, R] p) (eval [t, R] p)
  fOne : ∀ p, O.Le (eval [z, t] p) (eval [f, o] p)
  fTwo : ∀ p, O.Le (eval [o, f] p) (eval [f, g] p)
  leftZero : ∀ p, O.Le (eval [L, t] p) (eval [L, z] p)
  leftTwo : ∀ p, O.Le (eval [L, f, t] p) (eval [L, g] p)

theorem Orients.toBoundary {O : WellOrder α} {eval : List Letter → α → α} (H : Orients O eval) :
    BoundaryRules O eval :=
  ⟨H .odd, H .fOne, H .fTwo, H .leftZero, H .leftTwo⟩

variable (O : WellOrder α) (I : Letter → α → α) (s : ∀ a, O.Increasing (I a))
include s

theorem digits_fix_left (H : BoundaryRules O (evalLR I)) (p : α) (d : Digit) :
    I (.digit d) (I L p) = I L p := by
  let x := I L p
  have hg (y : α) : O.Le (I g y) (I t y) := O.reflect_le (s R) (H.odd y)
  have boundary : O.Le (I t (I f x)) (I g x) := H.leftTwo p
  have hf : I f x = x :=
    O.equal (O.reflect_le (s t) (O.chain boundary (hg x))) (O.inflation (s f) x)
  rw [hf] at boundary
  have hgt : I g x = I t x := O.equal (hg x) boundary
  have htz : O.Le (I t x) (I z x) := H.leftZero p
  have h1 : O.Le (I t (I z x)) (I o (I f x)) := H.fOne x
  have h2 : O.Le (I f (I o x)) (I g (I f x)) := H.fTwo x
  rw [hf] at h1 h2
  rw [hgt] at h2
  have hot : O.Le (I o x) (I t x) := O.chain (O.inflation (s f) _) h2
  have hzt : O.Le (I t (I z x)) (I t x) := O.chain h1 hot
  have ht : I t x = x :=
    O.equal (O.reflect_le (s t) (O.chain (O.map_le (s t) htz) hzt)) (O.inflation (s t) x)
  have hz : I z x = x := O.equal (O.reflect_le (s t) hzt) (O.inflation (s z) x)
  rw [ht] at hot hgt
  have ho : I o x = x := O.equal hot (O.inflation (s o) x)
  cases d
  · exact hf
  · exact ht
  · exact hz
  · exact ho
  · exact hgt

theorem digits_fix_right (H : BoundaryRules O (evalRL I)) (p : α) (d : Digit) :
    I (.digit d) (I R p) = I R p := by
  let x := I R p
  have lower (y : α) : O.Le (I f (I t y)) (I g y) := O.reflect_le (s L) (H.leftTwo y)
  have upper : O.Le (I g x) (I t x) := H.odd p
  have hft : I f (I t x) = I t x := O.equal (O.chain (lower x) upper) (O.inflation (s f) _)
  have hgt : I g x = I t x :=
    O.equal upper (O.chain (O.inflation (s f) _) (lower x))
  have h2 : O.Le (I o (I f x)) (I f (I g x)) := H.fTwo x
  rw [hgt, hft] at h2
  have hot : O.Le (I o x) (I t x) := O.chain (O.map_le (s o) (O.inflation (s f) x)) h2
  have h1 : O.Le (I z (I t x)) (I f (I o x)) := H.fOne x
  have hzt := O.chain h1 (O.map_le (s f) hot)
  rw [hft] at hzt
  have htz (y : α) : O.Le (I t y) (I z y) := O.reflect_le (s L) (H.leftZero y)
  have ht : I t x = x :=
    O.equal (O.reflect_le (s t) (O.chain (htz (I t x)) hzt)) (O.inflation (s t) x)
  rw [ht] at hft hgt hot hzt
  have ho : I o x = x := O.equal hot (O.inflation (s o) x)
  have hz : I z x = x := O.equal hzt (O.inflation (s z) x)
  cases d
  · exact hft
  · exact ht
  · exact hz
  · exact ho
  · exact hgt

theorem boundary_LR_of_five (H : BoundaryRules O (evalLR I)) (p : α) (w : List Digit) :
    evalLR I (L :: w.map Letter.digit ++ [R]) p = evalLR I [L, R] p := by
  change evalLR I (w.map Letter.digit ++ [R]) (I L p) = I R (I L p)
  induction w with
  | nil => rfl
  | cons d w ih =>
    change evalLR I (w.map Letter.digit ++ [R]) (I (.digit d) (I L p)) = _
    rw [digits_fix_left O I s H p d]
    exact ih

theorem boundary_RL_of_five (H : BoundaryRules O (evalRL I)) (p : α) (w : List Digit) :
    evalRL I (L :: w.map Letter.digit ++ [R]) p = evalRL I [L, R] p := by
  apply congrArg (I L)
  show evalRL I (w.map Letter.digit ++ [R]) p = I R p
  induction w with
  | nil => rfl
  | cons d w ih =>
    change I (.digit d) (evalRL I (w.map Letter.digit ++ [R]) p) = I R p
    rw [ih]
    exact digits_fix_right O I s H p d

theorem boundary_LR (H : Orients O (evalLR I)) (p : α) (w : List Digit) :
    evalLR I (L :: w.map Letter.digit ++ [R]) p = evalLR I [L, R] p :=
  boundary_LR_of_five O I s H.toBoundary p w

theorem boundary_RL (H : Orients O (evalRL I)) (p : α) (w : List Digit) :
    evalRL I (L :: w.map Letter.digit ++ [R]) p = evalRL I [L, R] p :=
  boundary_RL_of_five O I s H.toBoundary p w

#print axioms boundary_LR_of_five
#print axioms boundary_RL_of_five
#print axioms boundary_LR
#print axioms boundary_RL

end CollatzOrdinalRigidity

/-! Standalone extension: the first section is the independently checked boundary proof.
The alternative fifth inequality is `t0 → 1t` in the paper's notation.
The exhaustive lower bound on the number of rules is a separate result. -/
namespace CollatzOrdinalRigidity

universe v
variable {β : Type v}

structure AlternativeFive (O : WellOrder β) (ev : List Letter → β → β) : Prop where
  odd : ∀ p, O.Le (ev [g, R] p) (ev [t, R] p)
  fOne : ∀ p, O.Le (ev [z, t] p) (ev [f, o] p)
  fTwo : ∀ p, O.Le (ev [o, f] p) (ev [f, g] p)
  tZero : ∀ p, O.Le (ev [o, t] p) (ev [t, z] p)
  leftTwo : ∀ p, O.Le (ev [L, f, t] p) (ev [L, g] p)

theorem alternative_fix_left (O : WellOrder β) (I : Letter → β → β)
    (s : ∀ a, O.Increasing (I a)) (H : AlternativeFive O (evalLR I)) (p : β) (d : Digit) :
    I (.digit d) (I L p) = I L p := by
  let x := I L p
  have hg (y : β) : O.Le (I g y) (I t y) := O.reflect_le (s R) (H.odd y)
  have b : O.Le (I t (I f x)) (I g x) := H.leftTwo p
  have hf : I f x = x :=
    O.equal (O.reflect_le (s t) (O.chain b (hg x))) (O.inflation (s f) x)
  have step (y : β) (hy : I f y = y) :
      I z y = y ∧ I o y = I t y ∧ I f (I t y) = I t y ∧ I g y = I t y := by
    have a1 : O.Le (I t (I z y)) (I o (I f y)) := H.fOne y
    have a2 : O.Le (I f (I o y)) (I g (I f y)) := H.fTwo y
    rw [hy] at a1 a2
    have upper := O.chain a2 (hg y)
    have ot := O.chain (O.inflation (s f) _) upper
    have zo : I z y = y :=
      O.equal (O.reflect_le (s t) (O.chain a1 ot)) (O.inflation (s z) y)
    rw [zo] at a1
    have oe : I o y = I t y := O.equal ot a1
    rw [oe] at a2 upper
    exact ⟨zo, oe, O.equal upper (O.inflation (s f) _),
           O.equal (hg y) (O.chain (O.inflation (s f) _) a2)⟩
  obtain ⟨hz, ho, hft, hgt⟩ := step x hf
  have hz' := (step (I t x) hft).1
  have hh : O.Le (I t (I o x)) (I z (I t x)) := H.tZero x
  rw [ho, hz'] at hh
  have ht := O.equal (O.reflect_le (s t) hh) (O.inflation (s t) x)
  rw [ht] at ho hgt
  cases d
  · exact hf
  · exact ht
  · exact hz
  · exact ho
  · exact hgt

def natOrder : WellOrder Nat where
  lt := Nat.lt
  irrefl := Nat.lt_irrefl
  trans := Nat.lt_trans
  compare := Nat.lt_trichotomy
  wf := Nat.lt_wfRel.wf

private theorem toNatLe {x y : Nat} (h : natOrder.Le x y) : x ≤ y := by
  rcases h with rfl | k
  · exact Nat.le_refl _
  · exact Nat.le_of_lt k

/- Strict increase on the naturals preserves any positive excess over the identity
at every larger index. Thus an unbounded family of fixed points forces global identity. -/
theorem identity_from_cofinal_fixes {F : Nat → Nat} (s : natOrder.Increasing F)
    (fixed : ∀ x, ∃ y, x ≤ y ∧ F y = y) (x : Nat) : F x = x := by
  have hx := toNatLe (natOrder.inflation s x)
  rcases Nat.lt_or_eq_of_le hx with k | k
  · obtain ⟨y, bound, eqn⟩ := fixed x
    have persist : ∀ n, x ≤ n → n < F n := by
      intro n h
      induction h with
      | refl => exact k
      | step _ ih => exact Nat.lt_of_le_of_lt ih (s (Nat.lt_succ_self _))
    have bad := persist y bound
    rw [eqn] at bad
    exact False.elim (Nat.lt_irrefl y bad)
  · exact k.symm

private theorem from_boundary {F B : Nat → Nat}
    (sf : natOrder.Increasing F) (sb : natOrder.Increasing B)
    (fixes : ∀ p, F (B p) = B p) (x : Nat) : F x = x :=
  identity_from_cofinal_fixes sf (fun n => ⟨B n, toNatLe (natOrder.inflation sb n), fixes n⟩) x

def AllDigitsId (I : Letter → Nat → Nat) : Prop := ∀ d p, I (.digit d) p = p

theorem original_LR_identity (I : Letter → Nat → Nat) (s : ∀ a, natOrder.Increasing (I a))
    (H : BoundaryRules natOrder (evalLR I)) : AllDigitsId I :=
  fun d => from_boundary (s (.digit d)) (s L) (fun p => digits_fix_left natOrder I s H p d)

theorem original_RL_identity (I : Letter → Nat → Nat) (s : ∀ a, natOrder.Increasing (I a))
    (H : BoundaryRules natOrder (evalRL I)) : AllDigitsId I :=
  fun d => from_boundary (s (.digit d)) (s R) (fun p => digits_fix_right natOrder I s H p d)

theorem alternative_LR_identity (I : Letter → Nat → Nat) (s : ∀ a, natOrder.Increasing (I a))
    (H : AlternativeFive natOrder (evalLR I)) : AllDigitsId I :=
  fun d => from_boundary (s (.digit d)) (s L) (fun p => alternative_fix_left natOrder I s H p d)

theorem alternative_RL_identity (I : Letter → Nat → Nat) (s : ∀ a, natOrder.Increasing (I a))
    (H : AlternativeFive natOrder (evalRL I)) : AllDigitsId I := by
  let O := natOrder
  have stage (p : Nat) :
      I f (I t (I R p)) = I t (I R p) ∧ I z (I t (I R p)) = I t (I R p) := by
    let x := I R p
    have lower : O.Le (I f (I t x)) (I g x) := O.reflect_le (s L) (H.leftTwo x)
    have upper : O.Le (I g x) (I t x) := H.odd p
    have hft : I f (I t x) = I t x := O.equal (O.chain lower upper) (O.inflation (s f) _)
    have hgt : I g x = I t x := O.equal upper (O.chain (O.inflation (s f) _) lower)
    have a2 : O.Le (I o (I f x)) (I f (I g x)) := H.fTwo x
    rw [hgt, hft] at a2
    have hot := O.chain (O.map_le (s o) (O.inflation (s f) x)) a2
    have a1 : O.Le (I z (I t x)) (I f (I o x)) := H.fOne x
    have hzt := O.chain a1 (O.map_le (s f) hot)
    rw [hft] at hzt
    exact ⟨hft, O.equal hzt (O.inflation (s z) _)⟩
  have stab : O.Increasing (fun p => I t (I R p)) := fun h => s t (s R h)
  have hf := from_boundary (s f) stab (fun p => (stage p).1)
  have hz := from_boundary (s z) stab (fun p => (stage p).2)
  have to' (x : Nat) : O.Le (I t x) (I o x) := by
    have h : O.Le (I z (I t x)) (I f (I o x)) := H.fOne x
    rwa [hz, hf] at h
  have ht (x : Nat) : I t x = x := by
    have h : O.Le (I o (I t x)) (I t (I z x)) := H.tZero x
    rw [hz] at h
    exact O.equal (O.reflect_le (s t) (O.chain (to' (I t x)) h)) (O.inflation (s t) x)
  have ho (x : Nat) : I o x = x := by
    have h : O.Le (I o (I t x)) (I t (I z x)) := H.tZero x
    rw [ht, hz, ht] at h
    exact O.equal h (O.inflation (s o) x)
  have hg (x : Nat) : I g x = x := by
    apply from_boundary (s g) (s R) _ x
    intro p
    have h : O.Le (I g (I R p)) (I t (I R p)) := H.odd p
    rw [ht] at h
    exact O.equal h (O.inflation (s g) _)
  intro d
  cases d
  · exact hf
  · exact ht
  · exact hz
  · exact ho
  · exact hg



theorem identity_orients_LR (I : Letter → Nat → Nat) (h : AllDigitsId I) :
    Orients natOrder (evalLR I) := by
  unfold AllDigitsId at h
  intro u v rule p
  apply Or.inl
  cases rule <;> dsimp only [evalLR, f, t, z, o, g] <;> repeat rw [h]

theorem identity_orients_RL (I : Letter → Nat → Nat) (h : AllDigitsId I) :
    Orients natOrder (evalRL I) := by
  unfold AllDigitsId at h
  intro u v rule p
  apply Or.inl
  cases rule <;> dsimp only [evalRL, f, t, z, o, g] <;> repeat rw [h]

theorem full_LR_iff (I : Letter → Nat → Nat) (s : ∀ a, natOrder.Increasing (I a)) :
    Orients natOrder (evalLR I) ↔ AllDigitsId I :=
  ⟨fun h => original_LR_identity I s h.toBoundary, identity_orients_LR I⟩

theorem full_RL_iff (I : Letter → Nat → Nat) (s : ∀ a, natOrder.Increasing (I a)) :
    Orients natOrder (evalRL I) ↔ AllDigitsId I :=
  ⟨fun h => original_RL_identity I s h.toBoundary, identity_orients_RL I⟩

#print axioms alternative_fix_left
#print axioms identity_from_cofinal_fixes
#print axioms alternative_LR_identity
#print axioms alternative_RL_identity
#print axioms full_LR_iff
#print axioms full_RL_iff

end CollatzOrdinalRigidity


namespace CollatzFourRuleLower

private abbrev Rule := List Sym × List Sym

private def vector (i : Nat) : Nat × Nat × Nat × Nat × Nat :=
  match i with
  | 0 => (0, 0, 1, 0, 0)
  | 1 => (0, 0, 1, 1, 0)
  | 2 => (1, 1, 2, 2, 2)
  | 3 => (1, 0, 0, 0, 0)
  | _ => (0, 1, 0, 1, 1)

private def offset (i : Nat) : Sym → Nat
  | f => (vector i).1
  | t => (vector i).2.1
  | d0 => (vector i).2.2.1
  | d1 => (vector i).2.2.2.1
  | d2 => (vector i).2.2.2.2
  | L | R => 0

private def translate (i : Nat) (s : Sym) (x : Nat) : Nat := x + offset i s

private def weight (i : Nat) : List Sym → Nat
  | [] => 0
  | s :: w => offset i s + weight i w

private theorem evalLR_translate (i : Nat) (w : List Sym) (x : Nat) :
    evalLR (translate i) w x = x + weight i w := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    simp only [evalLR, ih, translate, weight, Nat.add_assoc]

private theorem evalRL_translate (i : Nat) (w : List Sym) (x : Nat) :
    evalRL (translate i) w x = x + weight i w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    simp only [evalRL, ih, translate, weight, Nat.add_assoc]
    rw [Nat.add_comm (weight i w)]

private def indices : List Nat := [0, 1, 2, 3, 4]

/-- Each rule has at most one failing witness. The neutral tag is 5. -/
private def badTag (r : Rule) : Nat :=
  collatzRules.idxOf r |> fun j =>
    match j with
    | 3 => 0
    | 4 => 1
    | 1 => 2
    | 6 | 9 | 10 => 3
    | 5 | 8 => 4
    | _ => 5

private theorem checkedWeights :
    collatzRules.all (fun r =>
      indices.all (fun i => decide (badTag r = i ∨ weight i r.2 ≤ weight i r.1))) = true := by
  decide

private theorem weight_le_of_tag_ne (r : Rule) (hr : r ∈ collatzRules)
    (i : Nat) (hi : i ∈ indices) (hne : badTag r ≠ i) :
    weight i r.2 ≤ weight i r.1 := by
  have hrcheck := List.all_eq_true.mp checkedWeights r hr
  have hicheck := List.all_eq_true.mp hrcheck i hi
  exact (of_decide_eq_true hicheck).resolve_left hne

private theorem nodup_length_le_of_subset (xs ys : List Nat) (hx : xs.Nodup)
    (hsub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have hnot := (List.nodup_cons.mp hx).1
    have hxmem : x ∈ ys := hsub List.mem_cons_self
    let isHead (y : Nat) : Bool := y.beq x
    have htail : xs ⊆ ys.eraseP isHead := by
      intro y hy
      have hyx : y ≠ x := by
        intro heq
        exact hnot (heq ▸ hy)
      have hkeep : ¬ isHead y := fun heq => hyx (Eq.mp Nat.beq_eq heq)
      exact (List.mem_eraseP_of_neg hkeep).mpr (hsub (List.mem_cons_of_mem _ hy))
    have hlen := ih (ys.eraseP isHead) (List.nodup_cons.mp hx).2 htail
    rw [List.length_eraseP_of_mem (p := isHead) hxmem (Nat.beq_refl x : isHead x = true)] at hlen
    have hpos : 0 < ys.length := List.length_pos_of_mem hxmem
    exact (Nat.le_sub_iff_add_le hpos).mp hlen

private theorem missingTag (rules : List Rule) (hlen : rules.length ≤ 4) :
    ∃ i ∈ indices, i ∉ rules.map badTag := by
  by_cases h : indices.any (fun i => !(rules.map badTag).contains i) = true
  · obtain ⟨i, hi, hmissing⟩ := List.any_eq_true.mp h
    exact ⟨i, hi, by simpa using hmissing⟩
  · have hsub : indices ⊆ rules.map badTag := by
      intro i hi
      by_cases hm : i ∈ rules.map badTag
      · exact hm
      · exact False.elim (h (List.any_eq_true.mpr ⟨i, hi, by simpa using hm⟩))
    have hbound := nodup_length_le_of_subset indices (rules.map badTag) (by decide) hsub
    change 5 ≤ (rules.map badTag).length at hbound
    rw [List.length_map] at hbound
    exact False.elim (Nat.not_succ_le_self 4 (Nat.le_trans hbound hlen))

/-- Every list of at most four of the eleven rules admits a strictly increasing
translation interpretation on Nat that orients the list in both composition
orders, fixes both boundaries, and moves some digit at zero. The list may repeat rules. -/
theorem four_rules_admit_nonidentity (rules : List (List Sym × List Sym))
    (hsub : rules ⊆ collatzRules) (hlen : rules.length ≤ 4) :
    ∃ I : Sym → Nat → Nat,
      (∀ s a b, a < b → I s a < I s b) ∧
      (∀ r ∈ rules, ∀ x, evalLR I r.2 x ≤ evalLR I r.1 x) ∧
      (∀ r ∈ rules, ∀ x, evalRL I r.2 x ≤ evalRL I r.1 x) ∧
      (∀ x, I L x = x ∧ I R x = x) ∧
      ∃ s, IsDigit s ∧ I s 0 ≠ 0 := by
  obtain ⟨i, hi, hmissing⟩ := missingTag rules hlen
  have hweight (r : Rule) (hr : r ∈ rules) : weight i r.2 ≤ weight i r.1 := by
    apply weight_le_of_tag_ne r (hsub hr) i hi
    intro heq
    exact hmissing (heq ▸ List.mem_map_of_mem hr)
  refine ⟨translate i, ?_, ?_, ?_, fun x => ⟨rfl, rfl⟩, ?_⟩
  · intro s a b hab
    exact Nat.add_lt_add_right hab _
  · intro r hr x
    simp only [evalLR_translate]
    exact Nat.add_le_add_left (hweight r hr) x
  · intro r hr x
    simp only [evalRL_translate]
    exact Nat.add_le_add_left (hweight r hr) x
  · have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
      simpa [indices] using hi
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact ⟨d0, trivial, by decide⟩
    · exact ⟨d0, trivial, by decide⟩
    · exact ⟨d0, trivial, by decide⟩
    · exact ⟨f, trivial, by decide⟩
    · exact ⟨t, trivial, by decide⟩

end CollatzFourRuleLower

namespace UniformObstruction

private theorem padded (r : List Sym × List Sym) (hr : r ∈ collatzRules) :
    ∃ (u v a b : List Sym),
      (∀ s ∈ a, IsDigit s) ∧ (∀ s ∈ b, IsDigit s) ∧
      (u ++ r.1 ++ v = L :: (a ++ [R])) ∧ (u ++ r.2 ++ v = L :: (b ++ [R])) := by
  simp [collatzRules] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨[L],[],[f],[],by simp [IsDigit]⟩
  · exact ⟨[L],[],[t],[d2],by simp [IsDigit]⟩
  · exact ⟨[L],[R],[f,d0],[d0,f],by simp [IsDigit]⟩
  · exact ⟨[L],[R],[f,d1],[d0,t],by simp [IsDigit]⟩
  · exact ⟨[L],[R],[f,d2],[d1,f],by simp [IsDigit]⟩
  · exact ⟨[L],[R],[t,d0],[d1,t],by simp [IsDigit]⟩
  · exact ⟨[L],[R],[t,d1],[d2,f],by simp [IsDigit]⟩
  · exact ⟨[L],[R],[t,d2],[d2,t],by simp [IsDigit]⟩
  · exact ⟨[],[R],[d0],[t],by simp [IsDigit]⟩
  · exact ⟨[],[R],[d1],[f,f],by simp [IsDigit]⟩
  · exact ⟨[],[R],[d2],[f,t],by simp [IsDigit]⟩

private theorem lmono {α : Type carrier} (W : WellOrder α) (I : Sym → α → α)
    (hm : ∀ s, StrictMonoWO W (I s)) (w : List Sym) : StrictMonoWO W (evalLR I w) := by
  induction w with
  | nil => exact fun _ _ h => h
  | cons s w ih => exact fun a b h => ih _ _ (hm s a b h)

private theorem rmono {α : Type carrier} (W : WellOrder α) (I : Sym → α → α)
    (hm : ∀ s, StrictMonoWO W (I s)) (w : List Sym) : StrictMonoWO W (evalRL I w) := by
  induction w with
  | nil => exact fun _ _ h => h
  | cons s w ih => exact fun a b h => hm s _ _ (ih a b h)

theorem no_uniform_rule_LR {α : Type carrier} [Nonempty α] (W : WellOrder α) (I : Sym → α → α)
    (hm : ∀ s, StrictMonoWO W (I s))
    (hw : ∀ r ∈ collatzRules, ∀ x, W.le (evalLR I r.2 x) (evalLR I r.1 x)) :
    ∀ r ∈ collatzRules, ¬ (∀ x, W.lt (evalLR I r.2 x) (evalLR I r.1 x)) := by
  intro r hr h
  obtain ⟨x⟩ := ‹Nonempty α›
  obtain ⟨u,v,a,b,ha,hb,h1,h2⟩ := padded r hr
  have eq : evalLR I (u ++ r.2 ++ v) x = evalLR I (u ++ r.1 ++ v) x := by
    rw [h1,h2,no_ordinal_1d_LR W I hm hw a ha,no_ordinal_1d_LR W I hm hw b hb]
  simp only [evalLR_append] at eq
  have strict := lmono W I hm v _ _ (h (evalLR I u x))
  rw [eq] at strict
  exact W.irrefl _ strict

theorem no_uniform_rule_RL {α : Type carrier} [Nonempty α] (W : WellOrder α) (I : Sym → α → α)
    (hm : ∀ s, StrictMonoWO W (I s))
    (hw : ∀ r ∈ collatzRules, ∀ x, W.le (evalRL I r.2 x) (evalRL I r.1 x)) :
    ∀ r ∈ collatzRules, ¬ (∀ x, W.lt (evalRL I r.2 x) (evalRL I r.1 x)) := by
  intro r hr h
  obtain ⟨x⟩ := ‹Nonempty α›
  obtain ⟨u,v,a,b,ha,hb,h1,h2⟩ := padded r hr
  have eq : evalRL I (u ++ r.2 ++ v) x = evalRL I (u ++ r.1 ++ v) x := by
    rw [h1,h2,no_ordinal_1d_RL W I hm hw a ha,no_ordinal_1d_RL W I hm hw b hb]
  simp only [evalRL_append] at eq
  have strict := rmono W I hm u _ _ (h (evalRL I v x))
  rw [eq] at strict
  exact W.irrefl _ strict

end UniformObstruction
#print axioms UniformObstruction.no_uniform_rule_LR
#print axioms UniformObstruction.no_uniform_rule_RL


namespace ReverseSharpWitness
open SharpWitness (P D B W2)

/-- Digits f,t use D, digits 0,1,2 use D twice, L is identity, and R is B. -/
def I : Sym → P → P
  | f | t => D
  | d0 | d1 | d2 => fun p => D (D p)
  | L => id
  | R => B

private theorem strictD : StrictMonoWO W2 D := SharpWitness.allStrict f
private theorem strictB : StrictMonoWO W2 B := SharpWitness.allStrict L

theorem allStrict (s : Sym) : StrictMonoWO W2 (I s) := by
  intro x y h
  cases s
  · exact strictD x y h
  · exact strictD x y h
  · exact strictD _ _ (strictD x y h)
  · exact strictD _ _ (strictD x y h)
  · exact strictD _ _ (strictD x y h)
  · exact h
  · exact strictB x y h

private theorem DB (p : P) : D (B p) = B p := by simp [D, B]

theorem weakAll : ∀ r ∈ collatzRules, ∀ p, W2.le (evalRL I r.2 p) (evalRL I r.1 p) := by
  intro r hr p
  simp [collatzRules] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [evalRL, I, id, DB]
  all_goals first | exact Or.inr rfl | exact inflationary_of_strictMono W2 strictD (D p)

theorem strictBottom (b : Nat) : W2.lt (evalRL I [L,t] (0,b)) (evalRL I [L,d0] (0,b)) :=
  Or.inr ⟨rfl, Nat.lt_succ_self _⟩

theorem omega2_escapes_global_rigidity :
    (∀ s, StrictMonoWO W2 (I s)) ∧
    (∀ r ∈ collatzRules, ∀ p, W2.le (evalRL I r.2 p) (evalRL I r.1 p)) ∧
    (∀ b, W2.lt (evalRL I [L,t] (0,b)) (evalRL I [L,d0] (0,b))) ∧
    (∀ w, (∀ s ∈ w, IsDigit s) → ∀ p, evalRL I (L :: (w ++ [R])) p = B p) :=
  ⟨allStrict, weakAll, strictBottom, no_ordinal_1d_RL W2 I allStrict weakAll⟩

end ReverseSharpWitness

namespace Omega2Initial
open SharpWitness (P W2)

/-- An initial copy of ω² in a well-order, with every point below its image in the image. -/
structure Segment {α : Type carrier} (W : WellOrder α) where
  embed : P → α
  comparison : ∀ p q, W.lt (embed p) (embed q) ↔ W2.lt p q
  downwardClosed : ∀ {x p}, W.lt x (embed p) → ∃ q, embed q = x

private theorem injective {α : Type carrier} {W : WellOrder α} (S : Segment W)
    {p q : P} (h : S.embed p = S.embed q) : p = q := by
  rcases W2.trichotomy p q with lt | eq | gt
  · have t := (S.comparison p q).mpr lt
    rw [h] at t
    exact False.elim (W.irrefl _ t)
  · exact eq
  · have t := (S.comparison q p).mpr gt
    rw [h] at t
    exact False.elim (W.irrefl _ t)

/-- Conjugate on the initial segment and use identity on the arbitrary tail. -/
noncomputable def extend {α : Type carrier} {W : WellOrder α} (S : Segment W)
    (J : Sym → P → P) (s : Sym) (x : α) : α := by
  classical
  exact if h : ∃ p, S.embed p = x then S.embed (J s (Classical.choose h)) else x

@[simp] theorem extendInside {α : Type carrier} {W : WellOrder α} (S : Segment W)
    (J : Sym → P → P) (s : Sym) (p : P) : extend S J s (S.embed p) = S.embed (J s p) := by
  classical
  have h : ∃ q, S.embed q = S.embed p := ⟨p, rfl⟩
  have choice : Classical.choose h = p := injective S (Classical.choose_spec h)
  simp [extend, choice]

@[simp] theorem extendOutside {α : Type carrier} {W : WellOrder α} (S : Segment W)
    (J : Sym → P → P) (s : Sym) (x : α) (h : ¬∃ p, S.embed p = x) : extend S J s x = x := by
  classical
  simp [extend, h]

theorem extendStrict {α : Type carrier} {W : WellOrder α} (S : Segment W)
    (J : Sym → P → P) (strict : ∀ s, StrictMonoWO W2 (J s)) (s : Sym) :
    StrictMonoWO W (extend S J s) := by
  classical
  intro x y h
  by_cases hx : ∃ p, S.embed p = x
  · obtain ⟨p, rfl⟩ := hx
    by_cases hy : ∃ q, S.embed q = y
    · obtain ⟨q, rfl⟩ := hy
      rw [extendInside, extendInside]
      exact (S.comparison _ _).mpr (strict s p q ((S.comparison _ _).mp h))
    · rw [extendInside, extendOutside S J s y hy]
      rcases W.trichotomy (S.embed (J s p)) y with lt | eq | gt
      · exact lt
      · exact False.elim (hy ⟨J s p, eq⟩)
      · exact False.elim (hy (S.downwardClosed gt))
  · by_cases hy : ∃ q, S.embed q = y
    · obtain ⟨q, rfl⟩ := hy
      exact False.elim (hx (S.downwardClosed h))
    · rw [extendOutside S J s x hx, extendOutside S J s y hy]
      exact h

private theorem liftWeak {α : Type carrier} {W : WellOrder α} (S : Segment W) {p q : P}
    (h : W2.le p q) : W.le (S.embed p) (S.embed q) := by
  rcases h with lt | rfl
  · exact Or.inl ((S.comparison _ _).mpr lt)
  · exact Or.inr rfl

private theorem evalLRInside {α : Type carrier} {W : WellOrder α} (S : Segment W)
    (J : Sym → P → P) (w : List Sym) (p : P) :
    evalLR (extend S J) w (S.embed p) = S.embed (evalLR J w p) := by
  induction w generalizing p with
  | nil => rfl
  | cons s w ih => simp only [evalLR, extendInside, ih]

private theorem evalRLInside {α : Type carrier} {W : WellOrder α} (S : Segment W)
    (J : Sym → P → P) (w : List Sym) (p : P) :
    evalRL (extend S J) w (S.embed p) = S.embed (evalRL J w p) := by
  induction w with
  | nil => rfl
  | cons s w ih => simp only [evalRL, ih, extendInside]

private theorem evalLROutside {α : Type carrier} {W : WellOrder α} (S : Segment W)
    (J : Sym → P → P) (w : List Sym) (x : α) (h : ¬∃ p, S.embed p = x) :
    evalLR (extend S J) w x = x := by
  induction w with
  | nil => rfl
  | cons s w ih => simp only [evalLR, extendOutside S J s x h, ih]

private theorem evalRLOutside {α : Type carrier} {W : WellOrder α} (S : Segment W)
    (J : Sym → P → P) (w : List Sym) (x : α) (h : ¬∃ p, S.embed p = x) :
    evalRL (extend S J) w x = x := by
  induction w with
  | nil => rfl
  | cons s w ih => simp only [evalRL, ih, extendOutside S J s x h]

theorem lrWeakAll {α : Type carrier} {W : WellOrder α} (S : Segment W) :
    ∀ r ∈ collatzRules, ∀ x, W.le (evalLR (extend S SharpWitness.I) r.2 x)
      (evalLR (extend S SharpWitness.I) r.1 x) := by
  classical
  intro r hr x
  by_cases h : ∃ p, S.embed p = x
  · obtain ⟨p, rfl⟩ := h
    rw [evalLRInside, evalLRInside]
    exact liftWeak S (SharpWitness.weakAll r hr p)
  · rw [evalLROutside S _ _ x h, evalLROutside S _ _ x h]
    exact Or.inr rfl

theorem rlWeakAll {α : Type carrier} {W : WellOrder α} (S : Segment W) :
    ∀ r ∈ collatzRules, ∀ x, W.le (evalRL (extend S ReverseSharpWitness.I) r.2 x)
      (evalRL (extend S ReverseSharpWitness.I) r.1 x) := by
  classical
  intro r hr x
  by_cases h : ∃ p, S.embed p = x
  · obtain ⟨p, rfl⟩ := h
    rw [evalRLInside, evalRLInside]
    exact liftWeak S (ReverseSharpWitness.weakAll r hr p)
  · rw [evalRLOutside S _ _ x h, evalRLOutside S _ _ x h]
    exact Or.inr rfl

theorem extendedLRWitness {α : Type carrier} {W : WellOrder α} (S : Segment W) :
    let J := extend S SharpWitness.I
    (∀ s, StrictMonoWO W (J s)) ∧
    (∀ r ∈ collatzRules, ∀ x, W.le (evalLR J r.2 x) (evalLR J r.1 x)) ∧
    (∀ b, W.lt (evalLR J [R] (S.embed (0,b))) (evalLR J [f,R] (S.embed (0,b)))) ∧
    (∀ w, (∀ s ∈ w, IsDigit s) → ∀ x, evalLR J (L :: (w ++ [R])) x = J R (J L x)) := by
  dsimp only
  refine ⟨extendStrict S _ SharpWitness.allStrict, lrWeakAll S, ?_,
    no_ordinal_1d_LR W _ (extendStrict S _ SharpWitness.allStrict) (lrWeakAll S)⟩
  intro b
  rw [evalLRInside, evalLRInside]
  exact (S.comparison _ _).mpr (SharpWitness.omega2_escapes_global_rigidity.2.2.1 b)

theorem extendedRLWitness {α : Type carrier} {W : WellOrder α} (S : Segment W) :
    let J := extend S ReverseSharpWitness.I
    (∀ s, StrictMonoWO W (J s)) ∧
    (∀ r ∈ collatzRules, ∀ x, W.le (evalRL J r.2 x) (evalRL J r.1 x)) ∧
    (∀ b, W.lt (evalRL J [L,t] (S.embed (0,b))) (evalRL J [L,d0] (S.embed (0,b)))) ∧
    (∀ w, (∀ s ∈ w, IsDigit s) → ∀ x, evalRL J (L :: (w ++ [R])) x = J L (J R x)) := by
  dsimp only
  refine ⟨extendStrict S _ ReverseSharpWitness.allStrict, rlWeakAll S, ?_,
    no_ordinal_1d_RL W _ (extendStrict S _ ReverseSharpWitness.allStrict) (rlWeakAll S)⟩
  intro b
  rw [evalRLInside, evalRLInside]
  exact (S.comparison _ _).mpr (ReverseSharpWitness.strictBottom b)

/-- Put the lexicographic ω² block before every point of the tail. -/
def tailLt {α : Type carrier} (V : WellOrder α) : Sum P α → Sum P α → Prop
  | .inl p, .inl q => W2.lt p q
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr a, .inr b => V.lt a b

private theorem accLeft {α : Type carrier} (V : WellOrder α) (p : P) :
    Acc (tailLt V) (.inl p) := by
  induction p using W2.wf.induction with
  | h p ih =>
    constructor
    intro x h
    cases x with
    | inl q => exact ih q h
    | inr _ => exact False.elim h

private theorem accRight {α : Type carrier} (V : WellOrder α) (a : α) :
    Acc (tailLt V) (.inr a) := by
  induction a using V.wf.induction with
  | h a ih =>
    constructor
    intro x h
    cases x with
    | inl p => exact accLeft V p
    | inr b => exact ih b h

def withTail {α : Type carrier} (V : WellOrder α) : WellOrder (Sum P α) where
  lt := tailLt V
  irrefl := by
    intro x
    cases x with
    | inl p => exact W2.irrefl p
    | inr a => exact V.irrefl a
  trans := by
    intro x y z hxy hyz
    cases x <;> cases y <;> cases z
    · exact W2.trans hxy hyz
    · exact True.intro
    · exact False.elim hyz
    · exact True.intro
    · exact False.elim hxy
    · exact False.elim hxy
    · exact False.elim hyz
    · exact V.trans hxy hyz
  trichotomy := by
    intro x y
    cases x with
    | inl p =>
      cases y with
      | inl q =>
        rcases W2.trichotomy p q with lt | rfl | gt
        · exact Or.inl lt
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr gt)
      | inr _ => exact Or.inl True.intro
    | inr a =>
      cases y with
      | inl _ => exact Or.inr (Or.inr True.intro)
      | inr b =>
        rcases V.trichotomy a b with lt | rfl | gt
        · exact Or.inl lt
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr gt)
  wf := ⟨fun x => match x with | .inl p => accLeft V p | .inr a => accRight V a⟩

def initialInSum {α : Type carrier} (V : WellOrder α) : Segment (withTail V) where
  embed := Sum.inl
  comparison := fun _ _ => Iff.rfl
  downwardClosed := by
    intro x p h
    cases x with
    | inl q => exact ⟨q, rfl⟩
    | inr _ => exact False.elim h

theorem sumTailFixed {α : Type carrier} (V : WellOrder α) (J : Sym → P → P) (s : Sym) (a : α) :
    extend (initialInSum V) J s (.inr a) = .inr a := by
  apply extendOutside
  rintro ⟨p, h⟩
  change Sum.inl p = Sum.inr a at h
  cases h

end Omega2Initial


namespace HW2AffineSingleton

open HWCertificate (hwLt hwLe WeakMonoHW StrictMonoHW)

def digit (p : Nat × Nat) : Nat × Nat := (p.1 + p.2, 0)

def I : Sym → Nat × Nat → Nat × Nat
  | L => fun p => (p.1, 1)
  | R => fun p => (p.1, 0)
  | _ => digit

/-- Natural upper triangular affine presentation. The linear part of each
map has a single nonzero row, with first entry one. -/
theorem affine (s : Sym) :
    ∃ b v : Nat, ∀ p : Nat × Nat, I s p = (p.1 + b * p.2, v) := by
  cases s
  case L => exact ⟨0, 1, fun p => by simp [I]⟩
  case R => exact ⟨0, 0, fun p => by simp [I]⟩
  all_goals exact ⟨1, 0, fun p => by simp [I, digit]⟩

theorem digit_idempotent (p : Nat × Nat) : digit (digit p) = digit p := rfl

theorem weakMono (s : Sym) : WeakMonoHW (I s) := by
  obtain ⟨b, v, h⟩ := affine s
  intro p q hpq
  rw [h p, h q]
  exact ⟨Nat.add_le_add hpq.1 (Nat.mul_le_mul_left b hpq.2), Nat.le_refl v⟩

theorem strictMono (s : Sym) : StrictMonoHW (I s) := by
  obtain ⟨b, v, h⟩ := affine s
  intro p q hpq
  rw [h p, h q]
  exact ⟨Nat.add_lt_add_of_lt_of_le hpq.1 (Nat.mul_le_mul_left b hpq.2), Nat.le_refl v⟩

theorem weakAll : ∀ r ∈ collatzRules, ∀ p, hwLe (evalLR I r.2 p) (evalLR I r.1 p) := by
  intro r hr ⟨x, y⟩
  simp [collatzRules] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [evalLR, I, digit, hwLe]

theorem fR_strict_iff (p : Nat × Nat) :
    hwLt (evalLR I [R] p) (evalLR I [f, R] p) ↔ 0 < p.2 := by
  simp [evalLR, I, digit, hwLt]

/-- Every rule other than the bare boundary rule is equal at every input. -/
theorem other_rules_equal (r : List Sym × List Sym) (hr : r ∈ collatzRules)
    (hne : r ≠ ([f, R], [R])) (p : Nat × Nat) :
    evalLR I r.2 p = evalLR I r.1 p := by
  simp [collatzRules] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hne rfl)
  all_goals rfl

theorem no_bare_rule_everywhere_strict (r : List Sym × List Sym) (hr : r ∈ collatzRules) :
    ¬ ∀ p, hwLt (evalLR I r.2 p) (evalLR I r.1 p) := by
  intro h
  have hzero := h (0, 0)
  by_cases heq : r = ([f, R], [R])
  · subst r
    exact Nat.not_lt_zero 0 ((fR_strict_iff (0, 0)).mp hzero)
  · rw [other_rules_equal r hr heq] at hzero
    exact Nat.lt_irrefl _ hzero.1

theorem two_to_one_strict (p : Nat × Nat) :
    hwLt (evalLR I [L, R] p) (evalLR I [L, f, R] p) := by
  exact ⟨Nat.lt_succ_self p.1, Nat.le_refl 0⟩

/-- Binary digits after the leading one, listed from most to least significant. -/
def binaryTail (n : Nat) : List Sym :=
  if 1 < n then binaryTail (n / 2) ++ [if n % 2 = 0 then f else t] else []
termination_by n
decreasing_by omega

private theorem binaryTail_digits (n : Nat) :
    ∀ s ∈ binaryTail n, s = f ∨ s = t := by
  rw [binaryTail]
  split
  · rename_i hn
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact binaryTail_digits (n / 2) s hs
    · have hlast := List.mem_singleton.mp hs
      split at hlast <;> simp [hlast]
  · simp
termination_by n
decreasing_by omega

private theorem binaryTail_nonempty {n : Nat} (hn : 1 < n) :
    binaryTail n ≠ [] := by
  rw [binaryTail, ite_eq_left hn]
  simp

private theorem eval_binary_digits (w : List Sym) (h : ∀ s ∈ w, s = f ∨ s = t)
    (x : Nat) : evalLR I w (x, 0) = (x, 0) := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    have htail : ∀ a ∈ w, a = f ∨ a = t :=
      fun a ha => h a (List.mem_cons_of_mem _ ha)
    rcases h s List.mem_cons_self with rfl | rfl <;> exact ih htail

def canonicalWord (n : Nat) : List Sym := L :: binaryTail n ++ [R]

theorem canonical_eval (n : Nat) (p : Nat × Nat) :
    evalLR I (canonicalWord n) p = (p.1 + (if 1 < n then 1 else 0), 0) := by
  have hd := binaryTail_digits n
  by_cases hn : 1 < n
  · cases h : binaryTail n with
    | nil => exact False.elim (binaryTail_nonempty hn h)
    | cons s w =>
      rw [h] at hd
      have hw : ∀ a ∈ w, a = f ∨ a = t :=
        fun a ha => hd a (List.mem_cons_of_mem _ ha)
      have hs := hd s List.mem_cons_self
      rw [canonicalWord, h, ite_eq_left hn]
      rcases hs with rfl | rfl <;>
        simp only [List.cons_append, evalLR, I, digit, evalLR_append, eval_binary_digits w hw]
  · have hnil : binaryTail n = [] := by rw [binaryTail, ite_eq_right hn]
    rw [canonicalWord, hnil, ite_eq_right hn]
    rfl

theorem canonical_strict_iff (n : Nat) (hn : 0 < n) (p : Nat × Nat) :
    hwLt (evalLR I (canonicalWord (HW2CanonicalSteps.step n)) p)
      (evalLR I (canonicalWord n) p) ↔ n = 2 := by
  constructor
  · intro h
    rw [canonical_eval, canonical_eval] at h
    have hlt := h.1
    change p.1 + (if 1 < HW2CanonicalSteps.step n then 1 else 0) <
      p.1 + (if 1 < n then 1 else 0) at hlt
    by_cases hsrc : 1 < n <;> by_cases htgt : 1 < HW2CanonicalSteps.step n <;>
      simp only [hsrc, htgt, ite_true, ite_false, Nat.add_zero] at hlt
    all_goals unfold HW2CanonicalSteps.step at htgt
    all_goals split at htgt <;> omega
  · rintro rfl
    rw [canonical_eval, canonical_eval]
    exact ⟨Nat.lt_succ_self p.1, Nat.le_refl 0⟩

/-- At one, the shortcut moves in the opposite direction in this order. -/
theorem one_to_two_increases (p : Nat × Nat) :
    hwLt (evalLR I (canonicalWord 1) p)
      (evalLR I (canonicalWord (HW2CanonicalSteps.step 1)) p) := by
  rw [canonical_eval, canonical_eval]
  exact ⟨Nat.lt_succ_self p.1, Nat.le_refl 0⟩

theorem canonical_edges_equal_of_three_le (n : Nat) (hn : 3 ≤ n) (p : Nat × Nat) :
    evalLR I (canonicalWord (HW2CanonicalSteps.step n)) p =
      evalLR I (canonicalWord n) p := by
  have htarget : 1 < HW2CanonicalSteps.step n := by
    unfold HW2CanonicalSteps.step
    split <;> omega
  rw [canonical_eval, canonical_eval, ite_eq_left htarget, ite_eq_left (show 1 < n by omega)]

end HW2AffineSingleton


namespace HW3AffineFour

abbrev Point := Nat × Nat × Nat

def weak (p q : Point) : Prop := p.1 ≤ q.1 ∧ p.2.1 ≤ q.2.1 ∧ p.2.2 ≤ q.2.2

def strict (p q : Point) : Prop := p.1 < q.1 ∧ p.2.1 ≤ q.2.1 ∧ p.2.2 ≤ q.2.2

def I : Sym → Point → Point
  | L, (x, _, _) => (x, 1, 0)
  | R, (x, _, _) => (x, 0, 0)
  | f, (x, a, b) => (x + b, 0, a)
  | t, (x, a, b) | d0, (x, a, b) | d1, (x, a, b) | d2, (x, a, b) => (x + a + b, 0, 0)

theorem strictWellFounded : WellFounded strict :=
  Subrelation.wf (fun h => h.1) (InvImage.wf (fun p : Point => p.1) Nat.lt_wfRel.wf)

theorem weakMonotone (s : Sym) (p q : Point) (h : weak p q) : weak (I s p) (I s q) := by
  obtain ⟨x, a, b⟩ := p
  obtain ⟨y, c, d⟩ := q
  change x ≤ y ∧ a ≤ c ∧ b ≤ d at h
  obtain ⟨hx, ha, hb⟩ := h
  cases s <;> simp only [I, weak] <;> omega

theorem strictMonotone (s : Sym) (p q : Point) (h : strict p q) : strict (I s p) (I s q) := by
  obtain ⟨x, a, b⟩ := p
  obtain ⟨y, c, d⟩ := q
  change x < y ∧ a ≤ c ∧ b ≤ d at h
  obtain ⟨hx, ha, hb⟩ := h
  cases s <;> simp only [I, strict] <;> omega

theorem weakAll : ∀ r ∈ collatzRules, ∀ p, weak (evalLR I r.2 p) (evalLR I r.1 p) := by
  intro r hr ⟨x, a, b⟩
  simp [collatzRules] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [evalLR, I, weak] <;> omega

theorem bareStrictIff (x a b : Nat) :
    strict (evalLR I [R] (x, a, b)) (evalLR I [f, R] (x, a, b)) ↔ 0 < b := by
  simp only [evalLR, I, strict]
  omega

theorem bareEqualAtZero (x a : Nat) : evalLR I [f, R] (x, a, 0) = evalLR I [R] (x, a, 0) := rfl

theorem canonicalFourToTwo :
    (evalLR HWCertificate.hwI [L, f, f] (0, 0)).2 = 4 ∧
    (evalLR HWCertificate.hwI [L, f] (0, 0)).2 = 2 ∧ HW2CanonicalSteps.step 4 = 2 := by decide

theorem fourToTwoIsContextualRule :
    ∃ prefixWord lhs rhs suffixWord : List Sym, (lhs, rhs) ∈ collatzRules ∧
      prefixWord ++ lhs ++ suffixWord = [L, f, f, R] ∧
      prefixWord ++ rhs ++ suffixWord = [L, f, R] :=
  ⟨[L, f], [f, R], [R], [], by decide, rfl, rfl⟩

theorem strictFourToTwo (p : Point) :
    strict (evalLR I [L, f, R] p) (evalLR I [L, f, f, R] p) := by
  obtain ⟨x, a, b⟩ := p
  simp [evalLR, I, strict]

theorem witness :
    WellFounded strict ∧
    (∀ s p q, weak p q → weak (I s p) (I s q)) ∧
    (∀ s p q, strict p q → strict (I s p) (I s q)) ∧
    (∀ r ∈ collatzRules, ∀ p, weak (evalLR I r.2 p) (evalLR I r.1 p)) ∧
    (∀ p, strict (evalLR I [L, f, R] p) (evalLR I [L, f, f, R] p)) :=
  ⟨strictWellFounded, weakMonotone, strictMonotone, weakAll, strictFourToTwo⟩

end HW3AffineFour


/-! Five is the least number of concrete rules needed to force global digit
identity on the naturals in either reading direction. Both upper witnesses and
the counterinterpretations use the public `Sym`, `collatzRules` and evaluators. -/
namespace CollatzNatMinimum

abbrev RulePair := List Sym × List Sym
abbrev Interpretation := Sym → Nat → Nat

inductive Direction | lr | rl

def evaluate : Direction → Interpretation → List Sym → Nat → Nat
  | .lr => evalLR
  | .rl => evalRL

def originalFive : List RulePair :=
  [([t,R],[d2,R]), ([f,d1],[d0,t]), ([f,d2],[d1,f]), ([L,d0],[L,t]), ([L,d2],[L,f,t])]

def alternativeFive : List RulePair :=
  [([t,R],[d2,R]), ([f,d1],[d0,t]), ([f,d2],[d1,f]), ([t,d0],[d1,t]), ([L,d2],[L,f,t])]

def Strict (I : Interpretation) : Prop := ∀ s a b, a < b → I s a < I s b
def DigitIdentity (I : Interpretation) : Prop := ∀ s, IsDigit s → ∀ p, I s p = p
def Weak (d : Direction) (rules : List RulePair) (I : Interpretation) : Prop :=
  ∀ r ∈ rules, ∀ p, evaluate d I r.2 p ≤ evaluate d I r.1 p
def Forces (d : Direction) (rules : List RulePair) : Prop :=
  ∀ I, Strict I → Weak d rules I → DigitIdentity I

private def symbol : CollatzOrdinalRigidity.Letter → Sym
  | .digit .f => f
  | .digit .t => t
  | .digit .zero => d0
  | .digit .one => d1
  | .digit .two => d2
  | .left => L
  | .right => R

private def lifted (I : Interpretation) (s : CollatzOrdinalRigidity.Letter) := I (symbol s)

private def oldEval (d : Direction) (I : Interpretation) :=
  match d with
  | .lr => CollatzOrdinalRigidity.evalLR (lifted I)
  | .rl => CollatzOrdinalRigidity.evalRL (lifted I)

private theorem eval_transfer (d : Direction) (I : Interpretation)
    (w : List CollatzOrdinalRigidity.Letter) (p : Nat) :
    oldEval d I w p = evaluate d I (w.map symbol) p := by
  cases d with
  | lr =>
    induction w generalizing p with
    | nil => rfl
    | cons a w ih => exact ih (I (symbol a) p)
  | rl =>
    induction w with
    | nil => rfl
    | cons a w ih => exact congrArg (I (symbol a)) ih

private theorem orient_transfer {d : Direction} {I : Interpretation} {rules : List RulePair}
    (h : Weak d rules I) {u v : List CollatzOrdinalRigidity.Letter}
    (member : (u.map symbol, v.map symbol) ∈ rules) (p : Nat) :
    CollatzOrdinalRigidity.natOrder.Le (oldEval d I v p) (oldEval d I u p) := by
  rw [eval_transfer, eval_transfer]
  rcases Nat.lt_or_eq_of_le (h _ member p) with less | eqn
  · exact Or.inr less
  · exact Or.inl eqn

private theorem strict_transfer {I : Interpretation} (h : Strict I) (a : CollatzOrdinalRigidity.Letter) :
    CollatzOrdinalRigidity.natOrder.Increasing (lifted I a) := fun {x y} k => h (symbol a) x y k

private theorem identity_transfer {I : Interpretation} (h : CollatzOrdinalRigidity.AllDigitsId (lifted I)) :
    DigitIdentity I := by
  intro s digit
  cases s with
  | f => exact h .f
  | t => exact h .t
  | d0 => exact h .zero
  | d1 => exact h .one
  | d2 => exact h .two
  | L => exact False.elim digit
  | R => exact False.elim digit

theorem original_forces (d : Direction) : Forces d originalFive := by
  intro I strict weak
  have h : CollatzOrdinalRigidity.BoundaryRules CollatzOrdinalRigidity.natOrder (oldEval d I) := by
    constructor <;> apply orient_transfer weak <;> decide
  apply identity_transfer
  cases d with
  | lr => exact CollatzOrdinalRigidity.original_LR_identity _ (strict_transfer strict) h
  | rl => exact CollatzOrdinalRigidity.original_RL_identity _ (strict_transfer strict) h

theorem alternative_forces (d : Direction) : Forces d alternativeFive := by
  intro I strict weak
  have h : CollatzOrdinalRigidity.AlternativeFive CollatzOrdinalRigidity.natOrder (oldEval d I) := by
    constructor <;> apply orient_transfer weak <;> decide
  apply identity_transfer
  cases d with
  | lr => exact CollatzOrdinalRigidity.alternative_LR_identity _ (strict_transfer strict) h
  | rl => exact CollatzOrdinalRigidity.alternative_RL_identity _ (strict_transfer strict) h

theorem four_counterinterpretation (rules : List RulePair) (sub : rules ⊆ collatzRules)
    (bound : rules.length ≤ 4) :
    ∃ I, Strict I ∧ Weak .lr rules I ∧ Weak .rl rules I ∧
      (∀ p, I L p = p ∧ I R p = p) ∧ ∃ s, IsDigit s ∧ I s 0 ≠ 0 :=
  CollatzFourRuleLower.four_rules_admit_nonidentity rules sub bound

theorem lower_bound (d : Direction) (rules : List RulePair) (sub : rules ⊆ collatzRules)
    (forces : Forces d rules) : 5 ≤ rules.length := by
  apply Nat.ge_of_not_lt
  intro below
  obtain ⟨I, strict, lr, rl, _, s, digit, moved⟩ :=
    four_counterinterpretation rules sub (Nat.le_of_lt_succ below)
  have weak : Weak d rules I := by cases d <;> assumption
  exact moved (forces I strict weak s digit 0)

theorem minimum_is_five (d : Direction) :
    (originalFive.length = 5 ∧ originalFive.Nodup ∧ originalFive ⊆ collatzRules ∧ Forces d originalFive) ∧
    (alternativeFive.length = 5 ∧ alternativeFive.Nodup ∧ alternativeFive ⊆ collatzRules ∧ Forces d alternativeFive) ∧
    (∀ rules : List RulePair, rules ⊆ collatzRules → Forces d rules → 5 ≤ rules.length) :=
  ⟨⟨rfl, by decide, by decide, original_forces d⟩,
   ⟨rfl, by decide, by decide, alternative_forces d⟩, lower_bound d⟩

theorem identity_equalizes (d : Direction) (I : Interpretation) (h : DigitIdentity I)
    (r : RulePair) (hr : r ∈ collatzRules) (p : Nat) :
    evaluate d I r.1 p = evaluate d I r.2 p := by
  have hf := h f (by trivial)
  have ht := h t (by trivial)
  have h0 := h d0 (by trivial)
  have h1 := h d1 (by trivial)
  have h2 := h d2 (by trivial)
  simp only [collatzRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h <;> subst r <;>
    cases d <;> dsimp only [evaluate, evalLR, evalRL] <;> simp only [hf, ht, h0, h1, h2]

theorem full_weak_iff_digit_identity (d : Direction) (I : Interpretation) (strict : Strict I) :
    Weak d collatzRules I ↔ DigitIdentity I := by
  constructor
  · intro weak
    have sub : originalFive ⊆ collatzRules := by decide
    exact original_forces d I strict (fun r hr => weak r (sub hr))
  · intro identity r hr p
    exact Nat.le_of_eq (identity_equalizes d I identity r hr p).symm

theorem all_eleven_equal (d : Direction) (I : Interpretation) (strict : Strict I)
    (weak : Weak d collatzRules I) (r : RulePair) (hr : r ∈ collatzRules) (p : Nat) :
    evaluate d I r.1 p = evaluate d I r.2 p :=
  identity_equalizes d I ((full_weak_iff_digit_identity d I strict).mp weak) r hr p

#print axioms minimum_is_five
#print axioms all_eleven_equal

end CollatzNatMinimum

/- A homogeneous rank-one control for the distinction between pointwise
    flatness and uniform strictness.  Digit matrix [[1,1],[0,0]];
    both boundary matrices [[1,0],[0,0]]. -/
namespace HW2PureLinear
open HWCertificate (hwLt hwLe WeakMonoHW StrictMonoHW)

def b : Sym → Nat | L | R => 0 | _ => 1
def I (s : Sym) (p : Nat × Nat) : Nat × Nat := (p.1 + b s * p.2, 0)

theorem weakMono (s : Sym) : WeakMonoHW (I s) :=
  fun _ _ h => ⟨Nat.add_le_add h.1 (Nat.mul_le_mul_left _ h.2), Nat.le_refl _⟩
theorem strictMono (s : Sym) : StrictMonoHW (I s) :=
  fun _ _ h => ⟨Nat.add_lt_add_of_lt_of_le h.1 (Nat.mul_le_mul_left _ h.2), Nat.le_refl _⟩

theorem weakAll : ∀ r ∈ collatzRules, ∀ p, hwLe (evalLR I r.2 p) (evalLR I r.1 p) := by
  intro r hr ⟨x,y⟩
  simp [collatzRules] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [evalLR,I,b,hwLe]

theorem fR_strict_iff (p : Nat × Nat) :
    hwLt (evalLR I [R] p) (evalLR I [f,R] p) ↔ 0 < p.2 := by
  simp [hwLt,evalLR,I,b]

end HW2PureLinear
#print axioms HW2PureLinear.fR_strict_iff

namespace MiddleRuleTrace

/-
  Middle-rule trace cycle for unrestricted natural matrices of any dimension. Proof by Opus.
  Pure Lean 4: no imports, no `sorry`.
  Matrices are functions Nat → Nat → Nat read on indices < d. LR composition: M(ab) = M_b · M_a.
  The six middle rules  f0→0f, f1→0t, f2→1f, t0→1t, t1→2f, t2→2t  weakly oriented ENTRYWISE (matrix parts) give
      tr(M_2 M_f) ≥ tr(M_f M_1) = tr(M_1 M_f) ≥ tr(M_t M_0) = tr(M_0 M_t) ≥ tr(M_t M_1) = tr(M_1 M_t) ≥ tr(M_f M_2) = tr(M_2 M_f),
  so all four traces are equal, and an entrywise ≥ between two matrices with equal traces forces equal diagonals.
  CONCLUSION (proved below): for each of the six middle rules, diag(M(lhs)) = diag(M(rhs)) entry by entry.
  SCOPE: this constrains only the LINEAR parts. It says nothing about the affine offsets, where the strict part of a
  matrix interpretation lives (first offset component); equal diagonals alone do not block a strict rule.
-/

def rsum : Nat → (Nat → Nat) → Nat
  | 0,     _ => 0
  | n + 1, g => rsum n g + g n

theorem rsum_add (n : Nat) (g h : Nat → Nat) : rsum n (fun i => g i + h i) = rsum n g + rsum n h := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rsum, ih]; omega

theorem rsum_comm (n m : Nat) (F : Nat → Nat → Nat) :
    rsum n (fun i => rsum m (fun k => F i k)) = rsum m (fun k => rsum n (fun i => F i k)) := by
  induction n with
  | zero =>
    simp only [rsum]
    induction m with
    | zero => rfl
    | succ m ih => simp only [rsum, ← ih]
  | succ n ih =>
    simp only [rsum, ih]
    rw [← rsum_add]

theorem rsum_le (n : Nat) (g h : Nat → Nat) (hle : ∀ i, i < n → g i ≤ h i) : rsum n g ≤ rsum n h := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [rsum]
    exact Nat.add_le_add (ih (fun i hi => hle i (Nat.lt_succ_of_lt hi))) (hle n (Nat.lt_succ_self n))

/-- Equal sums of termwise-dominated nonnegative terms: every term equal. -/
theorem rsum_eq_of_le (n : Nat) (g h : Nat → Nat) (hle : ∀ i, i < n → g i ≤ h i) (heq : rsum n g = rsum n h) :
    ∀ i, i < n → g i = h i := by
  induction n with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    have h1 : rsum n g ≤ rsum n h := rsum_le n g h (fun i hi => hle i (Nat.lt_succ_of_lt hi))
    have h2 : g n ≤ h n := hle n (Nat.lt_succ_self n)
    simp only [rsum] at heq
    have e1 : rsum n g = rsum n h := by omega
    have e2 : g n = h n := by omega
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact ih (fun i hi => hle i (Nat.lt_succ_of_lt hi)) e1 i hi
    · subst hi; exact e2

abbrev Mat := Nat → Nat → Nat

def mul (d : Nat) (A B : Mat) : Mat := fun i j => rsum d (fun k => A i k * B k j)
def tr (d : Nat) (A : Mat) : Nat := rsum d (fun i => A i i)
def MLe (d : Nat) (A B : Mat) : Prop := ∀ i j, i < d → j < d → A i j ≤ B i j

theorem tr_mul_comm (d : Nat) (A B : Mat) : tr d (mul d A B) = tr d (mul d B A) := by
  unfold tr mul
  rw [rsum_comm]
  congr 1; funext k; congr 1; funext i; exact Nat.mul_comm _ _

theorem tr_le (d : Nat) (A B : Mat) (h : MLe d A B) : tr d A ≤ tr d B :=
  rsum_le d _ _ (fun i hi => h i i hi hi)

theorem diag_eq (d : Nat) (A B : Mat) (h : MLe d A B) (he : tr d A = tr d B) : ∀ i, i < d → A i i = B i i :=
  rsum_eq_of_le d (fun i => A i i) (fun i => B i i) (fun i hi => h i i hi hi) he

/-- The six middle rules, LR: M(ab) = M_b · M_a; rule l → r weak iff M(r) ≤ M(l) entrywise. -/
theorem middle_rules_diagonals (d : Nat) (Mf Mt M0 M1 M2 : Mat)
    (r_f0 : MLe d (mul d Mf M0) (mul d M0 Mf))    -- f0 → 0f : M(0f) = Mf·M0 ≤ M(f0) = M0·Mf
    (r_f1 : MLe d (mul d Mt M0) (mul d M1 Mf))    -- f1 → 0t : M(0t) = Mt·M0 ≤ M(f1) = M1·Mf
    (r_f2 : MLe d (mul d Mf M1) (mul d M2 Mf))    -- f2 → 1f : M(1f) = Mf·M1 ≤ M(f2) = M2·Mf
    (r_t0 : MLe d (mul d Mt M1) (mul d M0 Mt))    -- t0 → 1t : M(1t) = Mt·M1 ≤ M(t0) = M0·Mt
    (r_t1 : MLe d (mul d Mf M2) (mul d M1 Mt))    -- t1 → 2f : M(2f) = Mf·M2 ≤ M(t1) = M1·Mt
    (r_t2 : MLe d (mul d Mt M2) (mul d M2 Mt)) :  -- t2 → 2t : M(2t) = Mt·M2 ≤ M(t2) = M2·Mt
    (∀ i, i < d → mul d Mf M0 i i = mul d M0 Mf i i) ∧ (∀ i, i < d → mul d Mt M0 i i = mul d M1 Mf i i) ∧
    (∀ i, i < d → mul d Mf M1 i i = mul d M2 Mf i i) ∧ (∀ i, i < d → mul d Mt M1 i i = mul d M0 Mt i i) ∧
    (∀ i, i < d → mul d Mf M2 i i = mul d M1 Mt i i) ∧ (∀ i, i < d → mul d Mt M2 i i = mul d M2 Mt i i) := by
  have a1 := tr_le d _ _ r_f2; have a2 := tr_le d _ _ r_f1; have a3 := tr_le d _ _ r_t0; have a4 := tr_le d _ _ r_t1
  have c1 := tr_mul_comm d Mf M1; have c2 := tr_mul_comm d Mt M0; have c3 := tr_mul_comm d Mt M1; have c4 := tr_mul_comm d Mf M2
  -- a1: tr(Mf M1) ≤ tr(M2 Mf); a2: tr(Mt M0) ≤ tr(M1 Mf); a3: tr(Mt M1) ≤ tr(M0 Mt); a4: tr(Mf M2) ≤ tr(M1 Mt)
  have e_f2 : tr d (mul d Mf M1) = tr d (mul d M2 Mf) := by have := tr_mul_comm d M2 Mf; omega
  have e_f1 : tr d (mul d Mt M0) = tr d (mul d M1 Mf) := by have := tr_mul_comm d M2 Mf; omega
  have e_t0 : tr d (mul d Mt M1) = tr d (mul d M0 Mt) := by have := tr_mul_comm d M2 Mf; omega
  have e_t1 : tr d (mul d Mf M2) = tr d (mul d M1 Mt) := by have := tr_mul_comm d M2 Mf; omega
  have e_f0 : tr d (mul d Mf M0) = tr d (mul d M0 Mf) := tr_mul_comm d Mf M0
  have e_t2 : tr d (mul d Mt M2) = tr d (mul d M2 Mt) := tr_mul_comm d Mt M2
  exact ⟨diag_eq d _ _ r_f0 e_f0, diag_eq d _ _ r_f1 e_f1, diag_eq d _ _ r_f2 e_f2,
         diag_eq d _ _ r_t0 e_t0, diag_eq d _ _ r_t1 e_t1, diag_eq d _ _ r_t2 e_t2⟩

#print axioms middle_rules_diagonals

end MiddleRuleTrace

#print axioms CollatzNatMinimum.minimum_is_five
#print axioms CollatzNatMinimum.full_weak_iff_digit_identity
#print axioms CollatzNatMinimum.all_eleven_equal
#print axioms CollatzNatMinimum.four_counterinterpretation
#print axioms Omega2Initial.extendedLRWitness
#print axioms Omega2Initial.extendedRLWitness
#print axioms HW2AffineSingleton.canonical_strict_iff
#print axioms HW3AffineFour.witness
#print axioms ReverseSharpWitness.omega2_escapes_global_rigidity
