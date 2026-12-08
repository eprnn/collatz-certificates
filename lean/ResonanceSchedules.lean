/- Guarded positive shortcut paths for arbitrary finite schedules of O and OOE. -/
namespace ResonanceSchedules
inductive Block where | O | B deriving DecidableEq, Repr
open Block

/-- B represents two odd shortcut steps followed by an even shortcut step. -/
inductive Path : List Block → Nat → Nat → Prop where
  | nil (n) : Path [] n n
  | odd (x) : Path w (3*x+2) m → Path (O::w) (2*x+1) m
  | bridge (x) : Path w (9*x+4) m → Path (B::w) (8*x+3) m

def den : List Block → Nat
  | [] => 1
  | O::w => 2 * den w
  | B::w => 8 * den w
def num : List Block → Nat
  | [] => 1
  | O::w => 3 * num w
  | B::w => 9 * num w

private theorem odd_num (w : List Block) : num w % 2 = 1 := by
  induction w with
  | nil => decide
  | cons s w ih => cases s <;> simp only [num] <;> omega
private theorem pos_den (w : List Block) : 0 < den w := by
  induction w with
  | nil => decide
  | cons s w ih => cases s <;> simp only [den] <;> omega

/-- Lifting a start by its parity modulus preserves the path and shifts the endpoint
by the odd numerator. -/
theorem lift {w n m} (h : Path w n m) (t : Nat) :
    Path w (n+den w*t) (m+num w*t) := by
  induction h generalizing t with
  | nil => exact .nil _
  | @odd w m x h ih =>
    simp only [den,num,Nat.mul_assoc]
    have e : 2*x+1+2*(den w*t) = 2*(x+den w*t)+1 := by omega
    rw [e]
    apply Path.odd
    have H := ih (3*t)
    rw [show 3*(x+den w*t)+2 = 3*x+2+den w*(3*t) by simp [Nat.mul_left_comm, Nat.mul_add]; omega, show 3*(num w*t) = num w*(3*t) by simp [Nat.mul_left_comm]]
    exact H
  | @bridge w m x h ih =>
    simp only [den,num,Nat.mul_assoc]
    have e : 8*x+3+8*(den w*t) = 8*(x+den w*t)+3 := by omega
    rw [e]
    apply Path.bridge
    have H := ih (9*t)
    rw [show 9*(x+den w*t)+4 = 9*x+4+den w*(9*t) by simp [Nat.mul_left_comm, Nat.mul_add]; omega, show 9*(num w*t) = num w*(9*t) by simp [Nat.mul_left_comm]]
    exact H

private theorem land (m u : Nat) (hu : u % 2 = 1) : ∃ t, (m+u*t)%8=3 := by
  have table : ∀ a b : Fin 8, a.val % 2 = 1 →
      ∃ t : Fin 8, (b.val + a.val*t.val) % 8 = 3 := by decide
  obtain ⟨t, ht⟩ := table ⟨u%8, by omega⟩ ⟨m%8, by omega⟩ (by dsimp; omega)
  refine ⟨t.val,?_⟩
  change (m%8 + (u%8)*t.val)%8=3 at ht
  simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using ht

theorem append {w v n m l} (h : Path w n m) (g : Path v m l) :
    Path (w++v) n l := by
  induction h with
  | nil => exact g
  | odd x _ ih => exact .odd x (ih g)
  | bridge x _ ih => exact .bridge x (ih g)

private theorem realized_rev (w : List Block) : ∃ n m, Path w.reverse n m := by
  induction w with
  | nil => exact ⟨1,1,.nil 1⟩
  | cons s w ih =>
    obtain ⟨n,m,h⟩ := ih
    obtain ⟨t,ht⟩ := land m (num w.reverse) (odd_num _)
    let z := m + num w.reverse*t
    have hz : z%8=3 := ht
    have H := lift h t
    change Path w.reverse _ z at H
    rw [List.reverse_cons]
    cases s with
    | O =>
      have he : z=2*(z/2)+1 := by omega
      exact ⟨_,_,append H ((show Path [O] z (3*(z/2)+2) by exact Eq.subst (motive := fun v => Path [O] v (3*(z/2)+2)) he.symm (.odd (z/2) (.nil _))))⟩
    | B =>
      have he : z=8*(z/8)+3 := by omega
      exact ⟨_,_,append H ((show Path [B] z (9*(z/8)+4) by exact Eq.subst (motive := fun v => Path [B] v (9*(z/8)+4)) he.symm (.bridge (z/8) (.nil _))))⟩

/-- Every finite schedule is realized on arbitrarily large positive starts. -/
theorem realize (w : List Block) (N : Nat) : ∃ n m, N < n ∧ Path w n m := by
  obtain ⟨n,m,h⟩ := realized_rev w.reverse
  rw [List.reverse_reverse] at h
  have H := lift h (N+1)
  have he := Nat.mul_le_mul_right (N+1) (show 1 ≤ den w from pos_den w)
  exact ⟨_,_,by simp only [Nat.one_mul] at he; omega,H⟩

def T (n : Nat) := if n%2=0 then n/2 else (3*n+1)/2
theorem odd_step (x : Nat) : T (2*x+1)=3*x+2 := by simp [T]; omega
theorem bridge_steps (x : Nat) :
    T (8*x+3)=12*x+5 ∧ T (12*x+5)=18*x+8 ∧ T (18*x+8)=9*x+4 ∧
    8*x+3 < 12*x+5 ∧ 8*x+3 < 18*x+8 ∧ 8*x+3 < 9*x+4 := by
  unfold T; split <;> split <;> split <;> omega

/-- Exact order of two, written recursively so zero cannot have a finite valuation. -/
def V (n : Nat) : Nat → Prop
  | 0 => n%2=1
  | k+1 => n%2=0 ∧ V (n/2) k

private theorem doubleV (n k : Nat) : V (2*n) (k+1) ↔ V n k := by simp [V]
private theorem tripleV (n k : Nat) : V (3*n) k ↔ V n k := by
  induction k generalizing n with
  | zero => simp only [V]; omega
  | succ k ih =>
    by_cases h : n%2=0
    · have h' : (3*n)%2=0 := by omega
      have e : 3*n/2=3*(n/2) := by omega
      simp only [V,h,h',e,ih,true_and]
    · have h' : (3*n)%2≠0 := by omega
      simp only [V,h,h',false_and]
theorem countO (x k : Nat) : V (2*x+1+1) (k+1) ↔ V (3*x+2+1) k := by
  rw [show 2*x+1+1=2*(x+1) by omega, show 3*x+2+1=3*(x+1) by omega,doubleV,tripleV]
theorem countB (x k : Nat) : V (8*x+3+5) (k+3) ↔ V (9*x+4+5) k := by
  rw [show 8*x+3+5=2*(2*(2*(x+1))) by omega, show 9*x+4+5=3*(3*(x+1)) by omega]
  rw [doubleV,doubleV,doubleV,tripleV,tripleV]

def copies (b : Block) : Nat → List Block
  | 0 => []
  | k+1 => b :: copies b k

theorem segment {w v n m} (h : Path (w++v) n m) : ∃ mid, Path w n mid ∧ Path v mid m := by
  induction w generalizing n with
  | nil => exact ⟨n,.nil _,h⟩
  | cons s w ih =>
    cases h with
    | odd x h =>
      obtain ⟨j,h₁,h₂⟩ := ih h
      exact ⟨j,.odd x h₁,h₂⟩
    | bridge x h =>
      obtain ⟨j,h₁,h₂⟩ := ih h
      exact ⟨j,.bridge x h₁,h₂⟩

theorem odd_run {n m k} (h : Path (copies O k) n m) (u : Nat) :
    V (n+1) (u+k) ↔ V (m+1) u := by
  induction k generalizing n with
  | zero => cases h; rfl
  | succ k ih =>
    cases h with
    | odd x h => exact (countO x (u+k)).trans (ih h)

theorem bridge_run {n m k} (h : Path (copies B k) n m) (u : Nat) :
    V (n+5) (u+3*k) ↔ V (m+5) u := by
  induction k generalizing n with
  | zero => cases h; simp
  | succ k ih =>
    cases h with
    | bridge x h =>
      rw [show u+3*(k+1)=u+3*k+3 by omega]
      exact (countB x (u+3*k)).trans (ih h)

theorem incoming_B {w n m} (h : Path (B::w) n m) : V (n+1) 2 := by
  cases h with | bridge x h => simp only [V]; omega

theorem incoming_O3 {w n m} (h : Path (O::O::O::w) n m) : V (n+5) 2 := by
  have inv {v : List Block} {a c : Nat} (H : Path (O::v) a c) : ∃ x, a=2*x+1 ∧ Path v (3*x+2) c := by
    cases H with | odd x H => exact ⟨_,rfl,H⟩
  obtain ⟨x,hx,h⟩ := inv h
  obtain ⟨y,hy,h⟩ := inv h
  obtain ⟨z,hz,_⟩ := inv h
  simp only [V]; omega

/-- One B block begins after a final O, followed by b further B blocks and at
least three O's. The exact active costs across that switch are 3 and 3*(b+1)+2. -/
theorem forward_reset {w n m b}
    (h : Path (O :: (copies B (b+1) ++ (O::O::O::w))) n m) :
    ∃ p, Path [O] n p ∧ V (n+1) 3 ∧ V (p+5) (2+3*(b+1)) := by
  cases h with
  | odd x h =>
    obtain ⟨j,h₁,h₂⟩ := segment h
    exact ⟨_,.odd x (.nil _),(countO x 2).mpr (incoming_B h),
      (bridge_run h₁ 2).mpr (incoming_O3 h₂)⟩

/-- A final B followed by a run of at least three O's and the next B. The
source cost is 5, and the target cost is the O run length plus two. -/
theorem backward_reset {w n m a}
    (h : Path (B :: (copies O (a+3) ++ (B::w))) n m) :
    ∃ p, Path [B] n p ∧ V (n+5) 5 ∧ V (p+1) (2+(a+3)) := by
  cases h with
  | bridge x h =>
    obtain ⟨j,h₁,h₂⟩ := segment h
    exact ⟨_,.bridge x (.nil _),(countB x 2).mpr (incoming_O3 h),
      (odd_run h₁ 2).mpr (incoming_B h₂)⟩

#print axioms realize
#print axioms forward_reset
#print axioms backward_reset
end ResonanceSchedules
