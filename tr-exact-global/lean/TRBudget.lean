import TRPrep

namespace TRGlobal
open PowerCliqueWQO PowerCliqueWQO.Sym PowerCliqueCoverage
open OneSidedCost (bits ters inv)
private def potential (k : Nat) (w : Word) := inv w + k*bits w

private theorem local_drop (k : Nat) (pre post : Word) (q : Rule) (official : q∈rules)
    (ok : allowed q) (left : L ∉ q.1) (right : R∈q.1 → k=1) :
    potential k (pre++q.2++post)<potential k (pre++q.1++post) := by
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at official
  rcases official with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [potential,OneSidedCost.inv_append,inv,bits,ters,OneSidedCost.isBit,OneSidedCost.isTer,
      Nat.mul_add,allowed,ban] at ok left right ⊢ <;> omega

private theorem budget (k : Nat) {rs w z} (p : Traced rs w z)
    (ok : ∀ q∈rs, allowed q) (left : ∀ q∈rs, L∉q.1) (right : ∀ q∈rs, R∈q.1 → k=1) :
    rs.length+potential k z ≤ potential k w := by
  induction p with
  | nil => simp
  | @snoc rs w pre post lhs rhs h valid ih =>
    have prev := ih (fun q mem => ok q (List.mem_append_left _ mem))
      (fun q mem => left q (List.mem_append_left _ mem)) (fun q mem => right q (List.mem_append_left _ mem))
    have last := local_drop k pre post (lhs,rhs) valid (ok _ (by simp)) (left _ (by simp)) (right _ (by simp))
    change potential k (pre++rhs++post) < potential k (pre++lhs++post) at last
    simp only [List.length_append,List.length_singleton]
    omega

private theorem count_with_R (w : Word) : bits w + ters w + w.count R ≤ w.length := by
  induction w with
  | nil => decide
  | cons a w ih =>
    change OneSidedCost.isBit a + bits w +(OneSidedCost.isTer a+ters w)+_≤_
    cases a <;> simp [OneSidedCost.isBit,OneSidedCost.isTer] <;> omega

private theorem amgm (x y : Nat) : 4*(x*y) ≤ (x+y)*(x+y) := by
  have special (v d : Nat) : 4*(v*(v+d)) ≤ (v+(v+d))*(v+(v+d)) := by
    have e : (v+(v+d))*(v+(v+d)) = 4*(v*(v+d))+d*d := by grind
    rw [e]; omega
  by_cases le : x≤y
  · have s := special x (y-x); rwa [show x+(y-x)=y by omega] at s
  · have s := special y (x-y)
    rw [show y+(x-y)=x by omega,Nat.mul_comm y x,Nat.add_comm y x] at s; exact s

/-- Without L every interior step removes one binary-before-ternary inversion.
The only permitted right rule consumes a binary digit. -/
theorem no_left_quarter {w rs z} (p : Path w rs z) (no : L∉w) :
    rs.length ≤ w.length*w.length/4 := by
  have trace := p.traced.1
  have left := (no_marker trace L (.inl rfl) no).1
  have invBound := OneSidedCost.inv_le w
  have finish (x y : Nat) (cost : rs.length≤x*y) (space : x+y≤w.length) : rs.length≤w.length*w.length/4 := by
    have l := Nat.mul_le_mul_left 4 cost
    have g := amgm x y
    have sq := Nat.mul_le_mul space space
    omega
  by_cases hasR : R∈w
  · have b := budget 1 trace p.traced.2 left (fun _ _ _ => rfl)
    simp only [potential,Nat.one_mul] at b
    have n := count_with_R w
    have yes := List.count_pos_iff.mpr hasR
    apply finish (bits w) (ters w+1)
    · rw [Nat.mul_add,Nat.mul_one]; omega
    · omega
  · have right := (no_marker trace R (.inr rfl) hasR).1
    have b := budget 0 trace p.traced.2 left (fun q mem r => False.elim (right q mem r))
    simp only [potential,Nat.zero_mul,Nat.add_zero] at b
    exact finish _ _ (by omega) (OneSidedCost.count_le w)

theorem term_mono {a b : Nat} (h : a≤b) : term a ≤ term b :=
  ClosedFR.width_mono (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_of_le (by decide : 1<3) h)) 1)

theorem term_ge (m : Nat) : m+1 ≤ term m := by
  have p := Nat.pow_le_pow_left (by decide : 2≤3) m
  have h := Nat.two_pow_pos m
  have good : 2^m ≤ Peak m := by unfold Peak; omega
  exact Nat.add_le_add_right ((Nat.le_log2 (by omega : Peak m≠0)).mpr good) 1

theorem triangular (m : Nat) : m*(m+1) ≤ 2*U m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have w := term_ge m
    have sum : (m+1)*(m+1+1)=m*(m+1)+2*(m+1) := by grind
    calc (m+1)*(m+1+1) = _ := sum
         _ ≤ 2*U m + 2*term m := Nat.add_le_add ih (Nat.mul_le_mul_left 2 w)
         _ = _ := (Nat.mul_add 2 _ _).symm

theorem quarter_strict (n : Nat) (hn : 3≤n) : n*n/4 < U (n-1) := by
  have tri := triangular (n-1)
  rw [show n-1+1=n by omega] at tri
  have sm := Nat.mul_lt_mul_of_pos_right (show n<2*(n-1) by omega) (by omega : 0<n)
  rw [Nat.mul_assoc] at sm; omega

theorem U_mono {a b : Nat} (h : a≤b) : U a≤U b := by
  induction b with
  | zero =>
    have eq : a=0 := by omega
    subst a; exact Nat.le_refl _
  | succ b ih =>
    by_cases eq : a=b+1
    · rw [eq]; exact Nat.le_refl _
    · have l := ih (by omega); rw [U]; omega

theorem U_super (a b : Nat) : U a+U b ≤ U (a+b) := by
  induction b with
  | zero => simp [U]
  | succ b ih =>
    rw [Nat.add_succ]
    change U a + (U b+term b) ≤ U (a+b)+term (a+b)
    have t := term_mono (show b≤a+b by omega)
    omega

theorem split_strict {a b : Nat} (ha : 0<a) (hb : 0<b) :
    U (a-1)+U (b-1) < U (a+b-1) := by
  have sup := U_super (a-1) (b-1)
  let c:=a-1+(b-1)
  have w := term_ge c
  rw [show a+b-1=c+1 by dsimp [c]; omega,U]
  change _ ≤ U c at sup
  omega

end TRGlobal
