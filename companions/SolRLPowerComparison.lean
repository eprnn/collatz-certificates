import PowerCliqueTrace

namespace SolRLPowerComparison

open PowerCliqueWQO PowerCliqueWQO.Sym PowerCliqueCoverage
open PowerCliqueLift (Parity Follows)
open PowerCliqueTrace (canonicalTrace canonicalTrace_traced)

universe u

def evalRL {α : Type u} (I : Sym → α → α) : Word → α → α
  | [], p => p
  | s :: w, p => I s (evalRL I w p)

private theorem eval_append {α : Type u} (I : Sym → α → α) (a b : Word) (p : α) :
    evalRL I (a ++ b) p = evalRL I a (evalRL I b p) := by
  induction a with
  | nil => rfl
  | cons s w ih => simp only [List.cons_append, evalRL, ih]

variable {α : Type u} {le lt : α → α → Prop} {I : Sym → α → α}

abbrev Mono (rel : α → α → Prop) (I : Sym → α → α) :=
  ∀ s {a b}, rel a b → rel (I s a) (I s b)

abbrev WeakRulesRL (le : α → α → Prop) (I : Sym → α → α) :=
  ∀ r ∈ rules, ∀ p, le (evalRL I r.2 p) (evalRL I r.1 p)

private theorem eval_mono {rel : α → α → Prop} (mono : Mono rel I)
    (w : Word) {a b : α} (h : rel a b) : rel (evalRL I w a) (evalRL I w b) := by
  induction w with
  | nil => exact h
  | cons s w ih => exact mono s ih

private theorem path_weak (refl : ∀ a, le a a) (trans : ∀ {a b c}, le a b → le b c → le a c)
    (mono : Mono le I) (weak : WeakRulesRL le I) {a b : Word} (path : Path a b) (p : α) :
    le (evalRL I b p) (evalRL I a p) := by
  induction path with
  | refl => exact refl _
  | tail previous step ih =>
    cases step with
    | context left right mem =>
      apply trans _ ih
      simpa only [eval_append] using eval_mono mono left (weak _ mem (evalRL I right p))

private theorem no_reverse_of_marked
    (refl : ∀ a, le a a) (trans : ∀ {a b c}, le a b → le b c → le a c)
    (compatible : ∀ {a b}, lt a b → ¬ le b a)
    (mono : Mono le I) (strictMono : Mono lt I) (weak : WeakRulesRL le I)
    {r : Rule} {a b : Word} (marked : MarkedStep r a b)
    (strict : ∀ q, lt (evalRL I r.2 q) (evalRL I r.1 q)) (p : α) :
    ¬ le (evalRL I a p) (evalRL I b p) := by
  obtain ⟨_, left, right, before, after⟩ := marked
  intro reverse
  apply compatible (eval_mono strictMono left (strict (evalRL I right p)))
  simpa only [eval_append] using
    trans (path_weak refl trans mono weak before p)
      (trans reverse (path_weak refl trans mono weak after p))

private def up : List Parity :=
  [.odd, .even, .odd, .odd, .odd, .odd, .odd, .even, .odd, .even, .odd]

private def down : List Parity :=
  [.odd, .even, .odd, .even, .odd, .even, .even, .even, .odd, .odd]

private theorem up_marked (r : Rule) (hr : r ∈ rules) :
    MarkedStep r (closed (encode 41)) (closed (encode 137)) := by
  have run : Follows up 41 137 := by simp [up, Follows, PowerCliqueLift.step]
  apply (canonicalTrace_traced run).marked
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (cbv <;> repeat first | exact List.Mem.head _ | apply List.Mem.tail)

private theorem down_marked (r : Rule) (hr : r ∈ rules) :
    MarkedStep r (closed (encode 65)) (closed (encode 17)) := by
  have run : Follows down 65 17 := by simp [down, Follows, PowerCliqueLift.step]
  apply (canonicalTrace_traced run).marked
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (cbv <;> repeat first | exact List.Mem.head _ | apply List.Mem.tail)

/-- The suffix shared by 65 and 17. The other trace has one more leading `t`
    in its shared suffix, so its suffix value is `I t (suffixValue I p)`. -/
def suffixValue (I : Sym → α → α) (p : α) : α := evalRL I [f, f, t, R] p

def fCube (I : Sym → α → α) (p : α) : α := I f (I f (I f p))

/-- A uniformly strict rule forces opposite failures of weak comparison at
    these two linked arguments. Only the weak preorder laws enter the proof. -/
theorem power_comparisons_of_uniform_strict
    (refl : ∀ a, le a a) (trans : ∀ {a b c}, le a b → le b c → le a c)
    (compatible : ∀ {a b}, lt a b → ¬ le b a)
    (mono : Mono le I) (strictMono : Mono lt I) (weak : WeakRulesRL le I)
    (r : Rule) (hr : r ∈ rules) (strict : ∀ q, lt (evalRL I r.2 q) (evalRL I r.1 q)) (p : α) :
    let z := suffixValue I p
    (¬ le (fCube I z) (I f z)) ∧ (¬ le (I f (I t z)) (fCube I (I t z))) := by
  have fall := no_reverse_of_marked refl trans compatible mono strictMono weak (down_marked r hr) strict p
  have rise := no_reverse_of_marked refl trans compatible mono strictMono weak (up_marked r hr) strict p
  have dSource : encode 65 = [false, false, false, false, false, true] := by cbv
  have dTarget : encode 17 = [false, false, false, true] := by cbv
  have uSource : encode 41 = [false, true, false, false, true] := by cbv
  have uTarget : encode 137 = [false, false, false, true, false, false, true] := by cbv
  simp only [dSource, dTarget, closed, binaryPrefix, List.map_cons, List.map_nil, bit,
    List.cons_append, List.nil_append] at fall
  simp only [uSource, uTarget, closed, binaryPrefix, List.map_cons, List.map_nil, bit,
    List.cons_append, List.nil_append] at rise
  refine ⟨?_, ?_⟩
  · intro order
    apply fall
    exact mono L order
  · intro order
    apply rise
    exact mono L order

/-- Pointwise comparison in either fixed direction of `f` and `f³` excludes
    every uniformly strict rule in right-to-left evaluation. -/
theorem no_uniform_rule_of_pointwise_comparison [Nonempty α]
    (refl : ∀ a, le a a) (trans : ∀ {a b c}, le a b → le b c → le a c)
    (compatible : ∀ {a b}, lt a b → ¬ le b a)
    (mono : Mono le I) (strictMono : Mono lt I) (weak : WeakRulesRL le I)
    (cmp : (∀ q, le (I f q) (fCube I q)) ∨ (∀ q, le (fCube I q) (I f q))) :
    ∀ r ∈ rules, ¬ ∀ q, lt (evalRL I r.2 q) (evalRL I r.1 q) := by
  intro r hr strict
  obtain ⟨p⟩ := ‹Nonempty α›
  obtain ⟨fall, rise⟩ := power_comparisons_of_uniform_strict refl trans compatible mono strictMono weak r hr strict p
  rcases cmp with forward | backward
  · exact rise (forward _)
  · exact fall (backward _)

#print axioms power_comparisons_of_uniform_strict
#print axioms no_uniform_rule_of_pointwise_comparison

end SolRLPowerComparison
