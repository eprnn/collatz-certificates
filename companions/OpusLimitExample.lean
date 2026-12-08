/-
  Opus, 8 December 2026. THE LIMIT OF THE GOOD-PAIR METHOD (Theorem A, T^rev / leftmost-first). Pure Lean 4, no imports.
  Carrier N × N^op: (x, k) ≤ (x', k') iff x ≤ x' and k' ≤ k (the second coordinate models y = 2^-k on R^2, so
  "k + 1" is the contraction y ↦ y/2). Strict: first coordinate up by at least 1, second weakly as for ≤.
  Maps: every digit and f, t send (x, k) to (x, k+1); L sends (x, k) to (x, 1); R sends (x, k) to (x+1, 0).
  PROVED: every map preserves ≤ and <; < is disjoint from the reversed ≤; all 11 rules are weakly oriented
  (leftmost first); and the orbit p_i = [L f^i](p) has NO increasing comparable pair p_i ≤ p_j (i < j).
  So the well-quasi-order hypothesis of Theorem A cannot simply be dropped: on such carriers the good pair the method
  needs does not exist. (No rule is strict here; this limits the METHOD, not the conclusion.)
-/

inductive Sym where
  | f | t | d0 | d1 | d2 | L | R
  deriving DecidableEq, Repr
open Sym
abbrev Word := List Sym

def rules : List (Word × Word) :=
  [([f, R], [R]), ([t, R], [d2, R]),
   ([f, d0], [d0, f]), ([f, d1], [d0, t]), ([f, d2], [d1, f]),
   ([t, d0], [d1, t]), ([t, d1], [d2, f]), ([t, d2], [d2, t]),
   ([L, d0], [L, t]), ([L, d1], [L, f, f]), ([L, d2], [L, f, t])]

def eval {α : Type} (I : Sym → α → α) : Word → α → α
  | [], p => p
  | s :: w, p => eval I w (I s p)

def le (a b : Nat × Nat) : Prop := a.1 ≤ b.1 ∧ b.2 ≤ a.2
def lt (a b : Nat × Nat) : Prop := a.1 + 1 ≤ b.1 ∧ b.2 ≤ a.2

def I : Sym → Nat × Nat → Nat × Nat
  | L, (x, _) => (x, 1)
  | R, (x, _) => (x + 1, 0)
  | f, (x, k) => (x, k + 1) | t, (x, k) => (x, k + 1)
  | d0, (x, k) => (x, k + 1) | d1, (x, k) => (x, k + 1) | d2, (x, k) => (x, k + 1)

theorem mono_le (s : Sym) (a b : Nat × Nat) (h : le a b) : le (I s a) (I s b) := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨h1, h2⟩ := h
  cases s <;> simp only [I, le] at * <;> omega

theorem mono_lt (s : Sym) (a b : Nat × Nat) (h : lt a b) : lt (I s a) (I s b) := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨h1, h2⟩ := h
  cases s <;> simp only [I, lt] at * <;> omega

theorem compatible (a b : Nat × Nat) (h : lt a b) : ¬ le b a := by
  obtain ⟨h1, _⟩ := h; intro ⟨h3, _⟩; omega

theorem weak_rules : ∀ r ∈ rules, ∀ p, le (eval I r.2 p) (eval I r.1 p) := by
  intro r hr p
  obtain ⟨x, k⟩ := p
  simp only [rules, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [eval, I, le] <;> omega

def fpow : Nat → Word
  | 0 => []
  | n + 1 => f :: fpow n

theorem orbit (x k i : Nat) : eval I (L :: fpow i) (x, k) = (x, 1 + i) := by
  show eval I (fpow i) (x, 1) = (x, 1 + i)
  suffices h : ∀ m, eval I (fpow i) (x, m) = (x, m + i) by simpa [Nat.add_comm] using h 1
  induction i with
  | zero => intro m; rfl
  | succ n ih => intro m; show eval I (fpow n) (x, m + 1) = (x, m + (n + 1)); rw [ih]; congr 1; omega

/-- MAIN: no increasing comparable pair in the orbit of L under f, from any start point. -/
theorem no_good_pair (p : Nat × Nat) (i j : Nat) (hij : i < j) :
    ¬ le (eval I (L :: fpow i) p) (eval I (L :: fpow j) p) := by
  obtain ⟨x, k⟩ := p
  rw [orbit, orbit]; intro ⟨_, h⟩; simp only at h; omega

#print axioms weak_rules
#print axioms no_good_pair
