/-
  Pure Lean 4, no imports.
  The 11-rule Collatz rewriting system (Yolcu, Aaronson, Heule) admits no rule-removal
  step for `f R → R` or for `t R → d2 R` over ANY totally preordered carrier.
  No well-foundedness, no strict monotonicity, no inflationarity is assumed: the carrier
  may be the rationals, the reals, any ordinal, or a lexicographic product.

  Certificate (left-to-right evaluation), numbers 3 = `L t` and 4 = `L f f`:
    L t f R   (6)  →  L t R (3) → L d2 R → L f t R (5) → L f d2 R → L d1 f R → L f f f R (8)
    L f f t R (9)  →  L f f d2 R → L f d1 f R → L d0 t f R → L t t f R (14) → L t t R (7)
  The first derivation keeps the suffix `f R` and replaces the prefix `L t` by `L f f`;
  the second keeps the suffix `t R` and replaces `L f f` by `L t`.  In a total preorder
  the two prefix values are comparable, and either comparison contradicts one derivation.
-/

inductive Sym where
  | f | t | d0 | d1 | d2 | L | R
  deriving DecidableEq, Repr

open Sym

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
def evalLR {α : Type} (I : Sym → α → α) : List Sym → α → α
  | [],      x => x
  | s :: ss, x => evalLR I ss (I s x)

/-- Core statement on six explicit weak inequalities.  `le` is any transitive total relation.
    `a` stands for the value of the prefix `L`; the L-rules are assumed at that value only. -/
theorem core_LR {α : Type} (le : α → α → Prop)
    (trans : ∀ {a b c : α}, le a b → le b c → le a c)
    (F T D0 D1 D2 Rr : α → α)
    (mF : ∀ {a b}, le a b → le (F a) (F b))
    (mT : ∀ {a b}, le a b → le (T a) (T b))
    (mR : ∀ {a b}, le a b → le (Rr a) (Rr b))
    (a : α)
    (h_tR : ∀ s, le (Rr (D2 s)) (Rr (T s)))              -- t R → d2 R
    (h_f2 : ∀ s, le (F (D1 s)) (D2 (F s)))                -- f d2 → d1 f
    (h_f1 : ∀ s, le (T (D0 s)) (D1 (F s)))                -- f d1 → d0 t
    (h_L0 : le (T a) (D0 a))                              -- L d0 → L t
    (h_L1 : le (F (F a)) (D1 a))                          -- L d1 → L f f
    (h_L2 : le (T (F a)) (D2 a)) :                        -- L d2 → L f t
    -- both derivations, as weak inequalities around the two `f R → R` steps
    (le (T a) (F (F a)) → le (Rr (F (T a))) (Rr (T a))) ∧
    (le (F (F a)) (T a) → le (Rr (F (T (T a)))) (Rr (T (T a)))) := by
  refine ⟨?_, ?_⟩
  · intro hc
    -- L t f R ≤ L f f f R  (comparison) ;  L f f f R ≤ ... ≤ L t R  (derivation 1 after its first step)
    have c1 : le (Rr (F (T a))) (Rr (F (F (F a)))) := mR (mF hc)
    have s6 : le (Rr (F (F (F a)))) (Rr (F (D1 a))) := mR (mF h_L1)
    have s5 : le (Rr (F (D1 a))) (Rr (D2 (F a))) := mR (h_f2 a)
    have s4 : le (Rr (D2 (F a))) (Rr (T (F a))) := h_tR (F a)
    have s3 : le (Rr (T (F a))) (Rr (D2 a)) := mR h_L2
    have s2 : le (Rr (D2 a)) (Rr (T a)) := h_tR a
    exact trans c1 (trans s6 (trans s5 (trans s4 (trans s3 s2))))
  · intro hc
    -- L t t f R ≤ ... ≤ L f f t R  (derivation 2 before its last step) ;  L f f t R ≤ L t t R (comparison)
    have s4 : le (Rr (F (T (T a)))) (Rr (F (T (D0 a)))) := mR (mF (mT h_L0))
    have s3 : le (Rr (F (T (D0 a)))) (Rr (F (D1 (F a)))) := mR (mF (h_f1 a))
    have s2 : le (Rr (F (D1 (F a)))) (Rr (D2 (F (F a)))) := mR (h_f2 (F a))
    have s1 : le (Rr (D2 (F (F a)))) (Rr (T (F (F a)))) := h_tR (F (F a))
    have c2 : le (Rr (T (F (F a)))) (Rr (T (T a))) := mR (mT hc)
    exact trans s4 (trans s3 (trans s2 (trans s1 c2)))

/-- Over any total preorder, with weakly monotone symbol maps and all eleven rules weakly
    oriented (left-to-right evaluation), the rule `f R → R` is NOT strict at both of the
    two reachable values `[L t](x)` and `[L t t](x)`.  Strict means: not (lhs ≤ rhs). -/
theorem fR_not_strict_LR {α : Type} (le : α → α → Prop)
    (trans : ∀ {a b c : α}, le a b → le b c → le a c)
    (total : ∀ a b : α, le a b ∨ le b a)
    (I : Sym → α → α)
    (hmono : ∀ s a b, le a b → le (I s a) (I s b))
    (hweak : ∀ r ∈ collatzRules, ∀ x, le (evalLR I r.2 x) (evalLR I r.1 x)) (x : α) :
    le (evalLR I [f, R] (evalLR I [L, t] x)) (evalLR I [R] (evalLR I [L, t] x)) ∨
    le (evalLR I [f, R] (evalLR I [L, t, t] x)) (evalLR I [R] (evalLR I [L, t, t] x)) := by
  have h_tR : ∀ s, le (I R (I d2 s)) (I R (I t s)) := hweak ([t, R], [d2, R]) (by decide)
  have h_f2 : ∀ s, le (I f (I d1 s)) (I d2 (I f s)) := hweak ([f, d2], [d1, f]) (by decide)
  have h_f1 : ∀ s, le (I t (I d0 s)) (I d1 (I f s)) := hweak ([f, d1], [d0, t]) (by decide)
  have h_L0 : le (I t (I L x)) (I d0 (I L x)) := hweak ([L, d0], [L, t]) (by decide) x
  have h_L1 : le (I f (I f (I L x))) (I d1 (I L x)) := hweak ([L, d1], [L, f, f]) (by decide) x
  have h_L2 : le (I t (I f (I L x))) (I d2 (I L x)) := hweak ([L, d2], [L, f, t]) (by decide) x
  have core := core_LR le trans (I f) (I t) (I d0) (I d1) (I d2) (I R)
    (fun h => hmono f _ _ h) (fun h => hmono t _ _ h) (fun h => hmono R _ _ h)
    (I L x) h_tR h_f2 h_f1 h_L0 h_L1 h_L2
  rcases total (I t (I L x)) (I f (I f (I L x))) with hc | hc
  · exact Or.inl (core.1 hc)
  · exact Or.inr (core.2 hc)

/-- Consequence: on a nonempty total preorder no such interpretation makes `f R → R`
    strict at every value. -/
theorem fR_not_uniformly_strict_LR {α : Type} (le : α → α → Prop)
    (trans : ∀ {a b c : α}, le a b → le b c → le a c)
    (total : ∀ a b : α, le a b ∨ le b a)
    (I : Sym → α → α)
    (hmono : ∀ s a b, le a b → le (I s a) (I s b))
    (hweak : ∀ r ∈ collatzRules, ∀ x, le (evalLR I r.2 x) (evalLR I r.1 x)) (x : α) :
    ¬ (∀ y, ¬ le (evalLR I [f, R] y) (evalLR I [R] y)) := by
  intro hs
  rcases fR_not_strict_LR le trans total I hmono hweak x with h | h
  · exact hs _ h
  · exact hs _ h

/-- The same two derivations for the rule `t R → d2 R`: it is NOT strict at both of the
    reachable values `[L](x)` and `[L f f](x)`. -/
theorem tR_not_strict_LR {α : Type} (le : α → α → Prop)
    (trans : ∀ {a b c : α}, le a b → le b c → le a c)
    (total : ∀ a b : α, le a b ∨ le b a)
    (I : Sym → α → α)
    (hmono : ∀ s a b, le a b → le (I s a) (I s b))
    (hweak : ∀ r ∈ collatzRules, ∀ x, le (evalLR I r.2 x) (evalLR I r.1 x)) (x : α) :
    le (evalLR I [t, R] (evalLR I [L] x)) (evalLR I [d2, R] (evalLR I [L] x)) ∨
    le (evalLR I [t, R] (evalLR I [L, f, f] x)) (evalLR I [d2, R] (evalLR I [L, f, f] x)) := by
  have h_fR : ∀ s, le (I R s) (I R (I f s)) := hweak ([f, R], [R]) (by decide)
  have h_tR : ∀ s, le (I R (I d2 s)) (I R (I t s)) := hweak ([t, R], [d2, R]) (by decide)
  have h_f2 : ∀ s, le (I f (I d1 s)) (I d2 (I f s)) := hweak ([f, d2], [d1, f]) (by decide)
  have h_f1 : ∀ s, le (I t (I d0 s)) (I d1 (I f s)) := hweak ([f, d1], [d0, t]) (by decide)
  have h_L0 : le (I t (I L x)) (I d0 (I L x)) := hweak ([L, d0], [L, t]) (by decide) x
  have h_L1 : le (I f (I f (I L x))) (I d1 (I L x)) := hweak ([L, d1], [L, f, f]) (by decide) x
  have h_L2 : le (I t (I f (I L x))) (I d2 (I L x)) := hweak ([L, d2], [L, f, t]) (by decide) x
  have mF : ∀ {a b}, le a b → le (I f a) (I f b) := fun h => hmono f _ _ h
  have mT : ∀ {a b}, le a b → le (I t a) (I t b) := fun h => hmono t _ _ h
  have mR : ∀ {a b}, le a b → le (I R a) (I R b) := fun h => hmono R _ _ h
  rcases total (I t (I L x)) (I f (I f (I L x))) with hc | hc
  · left
    have e0 : le (I R (I t (I L x))) (I R (I f (I t (I L x)))) := h_fR _
    have c1 : le (I R (I f (I t (I L x)))) (I R (I f (I f (I f (I L x))))) := mR (mF hc)
    have s6 : le (I R (I f (I f (I f (I L x))))) (I R (I f (I d1 (I L x)))) := mR (mF h_L1)
    have s5 : le (I R (I f (I d1 (I L x)))) (I R (I d2 (I f (I L x)))) := mR (h_f2 _)
    have s4 : le (I R (I d2 (I f (I L x)))) (I R (I t (I f (I L x)))) := h_tR _
    have s3 : le (I R (I t (I f (I L x)))) (I R (I d2 (I L x))) := mR h_L2
    exact trans e0 (trans c1 (trans s6 (trans s5 (trans s4 s3))))
  · right
    have c2 : le (I R (I t (I f (I f (I L x))))) (I R (I t (I t (I L x)))) := mR (mT hc)
    have e0 : le (I R (I t (I t (I L x)))) (I R (I f (I t (I t (I L x))))) := h_fR _
    have s4 : le (I R (I f (I t (I t (I L x))))) (I R (I f (I t (I d0 (I L x))))) := mR (mF (mT h_L0))
    have s3 : le (I R (I f (I t (I d0 (I L x))))) (I R (I f (I d1 (I f (I L x))))) := mR (mF (h_f1 _))
    have s2 : le (I R (I f (I d1 (I f (I L x))))) (I R (I d2 (I f (I f (I L x))))) := mR (h_f2 _)
    exact trans c2 (trans e0 (trans s4 (trans s3 s2)))
