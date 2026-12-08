/-
  Opus, 8 December 2026. NO SIMPLIFICATION-TYPE ORDERING REMOVES ANY RULE OF collatz-T: an explicit certificate.
  Pure Lean 4, no imports, no sorry. The canonical derivation 41 → 137 (56 literal steps, data below, checked by kernel
  evaluation) uses all eleven rules and is SELF-EMBEDDING: the word of 41 is a subsequence of the word of 137.
  THEOREM: let ≤ (le) be transitive, closed under contexts u·_·v, and contain the subsequence embedding (a ⊑ b → a ≤ b,
  the subterm property); let < (lt) be closed under contexts and disjoint from the reversed ≤. If every rule l → r has
  r ≤ l, then NO rule has r < l. (No Higman's lemma is needed: one derivation suffices.)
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

def lhs (i : Nat) : Word := (rules.getD i ([], [])).1
def rhs (i : Nat) : Word := (rules.getD i ([], [])).2

/-- Boolean check of a derivation: each step rewrites u·lhs i·v to u·rhs i·v. -/
def chainOK : Word → List (Word × Nat × Word) → Word → Bool
  | w, [], w' => w == w'
  | w, (u, i, v) :: rest, w' => (w == u ++ lhs i ++ v) && decide (i < 11) && chainOK (u ++ rhs i ++ v) rest w'

def uses (j : Nat) : List (Word × Nat × Word) → Bool
  | [] => false
  | (_, i, _) :: rest => (i == j) || uses j rest

/-- Boolean subsequence test. -/
def isSub : Word → Word → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then isSub as bs else isSub (a :: as) bs

def w41 : Word := [L, f, t, f, f, t, R]
def w137 : Word := [L, f, f, f, t, f, f, t, R]
def steps41 : List (Word × Nat × Word) := [
  ([L, f, t, f, f], 1, []),
  ([L, f, t, f], 4, [R]),
  ([L, f, t], 3, [f, R]),
  ([L, f], 5, [t, f, R]),
  ([L], 3, [t, t, f, R]),
  ([], 8, [t, t, t, f, R]),
  ([L, t, t, t, t], 0, []),
  ([L, t, t, t], 1, []),
  ([L, t, t], 7, [R]),
  ([L, t], 7, [t, R]),
  ([L], 7, [t, t, R]),
  ([], 10, [t, t, t, R]),
  ([L, f, t, t, t], 1, []),
  ([L, f, t, t], 7, [R]),
  ([L, f, t], 7, [t, R]),
  ([L, f], 7, [t, t, R]),
  ([L], 4, [t, t, t, R]),
  ([], 9, [f, t, t, t, R]),
  ([L, f, f, f, t, t], 1, []),
  ([L, f, f, f, t], 7, [R]),
  ([L, f, f, f], 7, [t, R]),
  ([L, f, f], 4, [t, t, R]),
  ([L, f], 3, [f, t, t, R]),
  ([L], 2, [t, f, t, t, R]),
  ([], 8, [f, t, f, t, t, R]),
  ([L, t, f, t, f, t], 1, []),
  ([L, t, f, t, f], 7, [R]),
  ([L, t, f, t], 4, [t, R]),
  ([L, t, f], 6, [f, t, R]),
  ([L, t], 4, [f, f, t, R]),
  ([L], 6, [f, f, f, t, R]),
  ([], 10, [f, f, f, f, t, R]),
  ([L, f, t, f, f, f, f], 1, []),
  ([L, f, t, f, f, f], 4, [R]),
  ([L, f, t, f, f], 3, [f, R]),
  ([L, f, t, f], 2, [t, f, R]),
  ([L, f, t], 2, [f, t, f, R]),
  ([L, f], 5, [f, f, t, f, R]),
  ([L], 3, [t, f, f, t, f, R]),
  ([], 8, [t, t, f, f, t, f, R]),
  ([L, t, t, t, f, f, t], 0, []),
  ([L, t, t, t, f, f], 1, []),
  ([L, t, t, t, f], 4, [R]),
  ([L, t, t, t], 3, [f, R]),
  ([L, t, t], 5, [t, f, R]),
  ([L, t], 6, [t, t, f, R]),
  ([L], 7, [f, t, t, f, R]),
  ([], 10, [t, f, t, t, f, R]),
  ([L, f, t, t, f, t, t], 0, []),
  ([L, f, t, t, f, t], 1, []),
  ([L, f, t, t, f], 7, [R]),
  ([L, f, t, t], 4, [t, R]),
  ([L, f, t], 6, [f, t, R]),
  ([L, f], 7, [f, f, t, R]),
  ([L], 4, [t, f, f, t, R]),
  ([], 9, [f, t, f, f, t, R])
]

theorem chain_ok : chainOK w41 steps41 w137 = true := by decide
theorem uses_all : ∀ j, j < 11 → uses j steps41 = true := by decide
theorem embeds : isSub w41 w137 = true := by decide

theorem mem_rule (i : Nat) (hi : i < 11) : (lhs i, rhs i) ∈ rules := by
  revert i; decide

section
variable (le lt : Word → Word → Prop)
  (trans : ∀ {a b c}, le a b → le b c → le a c)
  (refl : ∀ a, le a a)
  (ctx : ∀ {a b} (u v : Word), le a b → le (u ++ a ++ v) (u ++ b ++ v))
  (ctxS : ∀ {a b} (u v : Word), lt a b → lt (u ++ a ++ v) (u ++ b ++ v))
  (compat : ∀ {a b}, lt a b → ¬ le b a)
  (weak : ∀ r ∈ rules, le r.2 r.1)
include trans refl ctx ctxS weak compat
set_option linter.unusedSectionVars false

/-- Along a checked chain w ⇝ w', w' ≤ w; and if rule j (strict) is used, some step gives b < a with a ≤ w, w' ≤ b. -/
theorem chain_le (j : Nat) (strict : lt (rhs j) (lhs j)) :
    ∀ (st : List (Word × Nat × Word)) (w w' : Word), chainOK w st w' = true →
      le w' w ∧ (uses j st = true → ∃ a b, le a w ∧ lt b a ∧ le w' b) := by
  intro st
  induction st with
  | nil =>
    intro w w' h
    simp only [chainOK, beq_iff_eq] at h
    subst h; exact ⟨refl _, fun hu => by simp [uses] at hu⟩
  | cons s rest ih =>
    intro w w' h
    obtain ⟨u, i, v⟩ := s
    simp only [chainOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨hw, hi⟩, hr⟩ := h
    obtain ⟨h1, h2⟩ := ih _ _ hr
    have step : le (u ++ rhs i ++ v) w := hw ▸ ctx u v (weak _ (mem_rule i hi))
    refine ⟨trans h1 step, fun hu => ?_⟩
    simp only [uses, Bool.or_eq_true, beq_iff_eq] at hu
    rcases hu with hij | hu
    · subst hij
      exact ⟨w, u ++ rhs i ++ v, refl _, hw ▸ ctxS u v strict, h1⟩
    · obtain ⟨a, b, ha, hab, hb⟩ := h2 hu
      exact ⟨a, b, trans ha step, hab, hb⟩

/-- MAIN: with the subterm (embedding) property, no rule of collatz-T is strictly oriented while all eleven are weak. -/
theorem no_simplification_rule_removal
    (emb : ∀ a b, isSub a b = true → le a b) (j : Nat) (hj : j < 11) (strict : lt (rhs j) (lhs j)) : False := by
  obtain ⟨_, h2⟩ := chain_le le lt trans refl ctx ctxS compat weak j strict steps41 w41 w137 chain_ok
  obtain ⟨a, b, ha, hab, hb⟩ := h2 (uses_all j hj)
  -- a ≤ w41 ≤ w137 ≤ b, contradicting b < a
  exact compat hab (trans ha (trans (emb _ _ embeds) hb))
end

#print axioms no_simplification_rule_removal
