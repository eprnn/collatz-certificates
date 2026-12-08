import CanonicalHorizon

namespace LinearMiddle
open PowerCliqueWQO PowerCliqueWQO.Sym PowerCliqueCoverage

/-- Boundary events are exactly the steps having an L or R on the left side. -/
abbrev boundaryCount (rs : List Rule) := CanonicalHorizon.growthCount rs + ClockedYAH.spent rs

/-- The noncommuting middle rule deleted in addition to f0 and t2. -/
inductive Omitted where | f1 | f2 | t0 | t1

def omittedRule : Omitted → Rule
  | .f1 => internalRule false .one
  | .f2 => internalRule false .two
  | .t0 => internalRule true .zero
  | .t1 => internalRule true .one

/-- In symbol order f,t,0,1,2 these rows are
(0,2,1,0,1), (2,0,4,3,0), (0,2,0,3,4), and (2,0,2,1,2). -/
def weight : Omitted → Sym → Nat
  | .f1,t => 2 | .f1,d0 | .f1,d2 => 1
  | .f2,f => 2 | .f2,d0 => 4 | .f2,d1 => 3
  | .t0,t => 2 | .t0,d1 => 3 | .t0,d2 => 4
  | .t1,f | .t1,d0 | .t1,d2 => 2 | .t1,d1 => 1
  | _,_ => 0

def potential (k : Omitted) (w : Word) : Nat := (w.map (weight k)).sum

private theorem potential_append (k : Omitted) (a b : Word) :
    potential k (a++b) = potential k a + potential k b := by simp [potential]

/-- Every surviving middle step pays one unit. A boundary event needs at most
four units including the cost of the step itself. -/
theorem rule_budget (k : Omitted) : ∀ q ∈ rules,
    q ≠ internalRule false .zero → q ≠ internalRule true .two → q ≠ omittedRule k →
    1 + potential k q.2 ≤ potential k q.1 + 4*(CanonicalHorizon.growth q + ClockedYAH.cost q) := by
  cases k <;> decide +kernel

theorem potential_le_length (k : Omitted) (w : Word) : potential k w ≤ 4*w.length := by
  induction w with
  | nil => simp [potential]
  | cons s w ih =>
    have h : weight k s ≤ 4 := by cases k <;> cases s <;> decide
    change weight k s + potential k w ≤ 4*(w.length+1)
    omega

/-- A stronger telescoping estimate keeps the endpoint potential. -/
theorem trace_budget (k : Omitted) {rs w v} (h : Traced rs w v)
    (f0 : internalRule false .zero ∉ rs) (t2 : internalRule true .two ∉ rs)
    (miss : omittedRule k ∉ rs) :
    rs.length + potential k v ≤ potential k w + 4*boundaryCount rs := by
  induction h with
  | nil w => simp [boundaryCount,CanonicalHorizon.growthCount,ClockedYAH.spent]
  | @snoc rs w pre post lhs rhs h rule ih =>
    have nof := fun ht => f0 (List.mem_append_left _ ht)
    have not' := fun ht => t2 (List.mem_append_left _ ht)
    have nom := fun ht => miss (List.mem_append_left _ ht)
    have prev := ih nof not' nom
    let q : Rule := (lhs,rhs)
    have ne {r : Rule} (absent : r ∉ rs++[q]) : q ≠ r := by
      intro eq
      apply absent
      simp [eq]
    have budget :=  rule_budget k q rule (ne f0) (ne t2) (ne miss)
    change 1 + potential k rhs ≤ potential k lhs + 4*(CanonicalHorizon.growth q + ClockedYAH.cost q) at budget
    simp only [potential_append] at prev ⊢
    change (rs++[q]).length + _ ≤ _ + 4*boundaryCount (rs++[q])
    simp only [boundaryCount,CanonicalHorizon.growth_append,ClockedYAH.spent_append,
      List.length_append,List.length_singleton]
    unfold boundaryCount at prev
    simp only [CanonicalHorizon.growthCount,ClockedYAH.spent,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Nat.add_zero] at prev ⊢
    omega

/-- If the two commutations and at least one of the four other internal rules
are absent, every allowed trace has length at most four times the initial word
length plus four times its count of boundary events. -/
theorem length_bound {rs w v} (h : Traced rs w v)
    (f0 : internalRule false .zero ∉ rs) (t2 : internalRule true .two ∉ rs)
    (miss : internalRule false .one ∉ rs ∨ internalRule false .two ∉ rs ∨
      internalRule true .zero ∉ rs ∨ internalRule true .one ∉ rs) :
    rs.length ≤ 4*(w.length+boundaryCount rs) := by
  have one (k : Omitted) (absent : omittedRule k ∉ rs) := trace_budget k h f0 t2 absent
  obtain ⟨k,absent⟩ : ∃ k : Omitted, omittedRule k ∉ rs := by
    rcases miss with hm|hm|hm|hm
    · exact ⟨.f1,hm⟩
    · exact ⟨.f2,hm⟩
    · exact ⟨.t0,hm⟩
    · exact ⟨.t1,hm⟩
  have := one k absent
  have := potential_le_length k w
  omega

end LinearMiddle
