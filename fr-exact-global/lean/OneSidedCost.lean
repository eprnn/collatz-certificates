import PowerCliqueCoverage

namespace OneSidedCost
open PowerCliqueWQO PowerCliqueWQO.Sym PowerCliqueCoverage

def isBit : Sym → Nat
  | f | t => 1
  | _ => 0

def isTer : Sym → Nat
  | d0 | d1 | d2 => 1
  | _ => 0

def bits (w : Word) : Nat := (w.map isBit).sum
def ters (w : Word) : Nat := (w.map isTer).sum

@[simp] theorem bits_append (u v : Word) : bits (u++v) = bits u + bits v := by
  simp [bits]
@[simp] theorem ters_append (u v : Word) : ters (u++v) = ters u + ters v := by
  simp [ters]

/-- Number of binary/ternary pairs in this order; markers do not contribute. -/
def inv : Word → Nat
  | [] => 0
  | a::w => isBit a * ters w + inv w

theorem inv_append (u v : Word) : inv (u++v) = inv u + inv v + bits u * ters v := by
  induction u with
  | nil => simp [inv,bits]
  | cons a u ih =>
    simp only [List.cons_append, inv, ters_append, ih]
    have hb : bits (a::u) = isBit a + bits u := rfl
    rw [hb,Nat.add_mul,Nat.mul_add]
    omega

def leftCost (w : Word) := inv w + ters w * ters w + ters w
def rightCost (w : Word) := inv w + bits w * bits w + bits w

private theorem left_step (pre post : Word) (q : Rule) (ok : q ∈ rules) (noR : R ∉ q.1) :
    leftCost (pre ++ q.2 ++ post) < leftCost (pre ++ q.1 ++ post) := by
  simp [rules] at ok
  rcases ok with h|h|h|h|h|h|h|h|h|h|h <;> subst q <;>
    simp [leftCost,inv_append,inv,bits,ters,isBit,isTer,
      Nat.add_mul,Nat.mul_add] at noR ⊢ <;> omega

private theorem right_step (pre post : Word) (q : Rule) (ok : q ∈ rules) (noL : L ∉ q.1) :
    rightCost (pre ++ q.2 ++ post) < rightCost (pre ++ q.1 ++ post) := by
  simp [rules] at ok
  rcases ok with h|h|h|h|h|h|h|h|h|h|h <;> subst q <;>
    simp [rightCost,inv_append,inv,bits,ters,isBit,isTer,
      Nat.add_mul,Nat.mul_add] at noL ⊢ <;> omega

theorem left_run {rs u v} (h : Traced rs u v) (noR : ∀ q ∈ rs, R ∉ q.1) :
    rs.length + leftCost v ≤ leftCost u := by
  induction h with
  | nil => simp
  | @snoc rs x pre post lhs rhs h mem ih =>
    have prev := ih (fun q qm => noR q (List.mem_append_left _ qm))
    have step := left_step pre post (lhs,rhs) mem (noR _ (by simp))
    dsimp only at step
    simp only [List.length_append,List.length_singleton]
    omega

theorem right_run {rs u v} (h : Traced rs u v) (noL : ∀ q ∈ rs, L ∉ q.1) :
    rs.length + rightCost v ≤ rightCost u := by
  induction h with
  | nil => simp
  | @snoc rs x pre post lhs rhs h mem ih =>
    have prev := ih (fun q qm => noL q (List.mem_append_left _ qm))
    have step := right_step pre post (lhs,rhs) mem (noL _ (by simp))
    dsimp only at step
    simp only [List.length_append,List.length_singleton]
    omega

theorem count_le (w : Word) : bits w + ters w ≤ w.length := by
  induction w with
  | nil => decide
  | cons a w ih =>
    change isBit a + bits w + (isTer a + ters w) ≤ w.length + 1
    cases a <;> simp only [isBit,isTer] <;> omega

theorem inv_le (w : Word) : inv w ≤ bits w * ters w := by
  induction w with
  | nil => decide
  | cons a w ih =>
    change isBit a * ters w + inv w ≤ (isBit a + bits w) * (isTer a + ters w)
    simp only [Nat.add_mul,Nat.mul_add]
    omega

private theorem cost_bounds (w : Word) :
    leftCost w ≤ w.length * (w.length+1) ∧ rightCost w ≤ w.length * (w.length+1) := by
  have n := count_le w
  have pairs := inv_le w
  have lc := Nat.mul_le_mul (by omega : ters w ≤ w.length) (by omega : bits w + ters w + 1 ≤ w.length+1)
  have rc := Nat.mul_le_mul (by omega : bits w ≤ w.length) (by omega : ters w + bits w + 1 ≤ w.length+1)
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_comm (ters w) (bits w)] at lc rc
  rw [Nat.mul_add,Nat.mul_one]
  constructor
  · unfold leftCost; omega
  · unfold rightCost; omega

/-- Deleting all use of either end of a word costs at most N(N+1) literal rewrites. -/
theorem one_sided {rs u v} (h : Traced rs u v)
    (side : (∀ q ∈ rs, L ∉ q.1) ∨ (∀ q ∈ rs, R ∉ q.1)) :
    rs.length ≤ u.length * (u.length+1) := by
  obtain ⟨hl,hr⟩ := cost_bounds u
  rcases side with noL | noR
  · have := right_run h noL; omega
  · have := left_run h noR; omega

end OneSidedCost
