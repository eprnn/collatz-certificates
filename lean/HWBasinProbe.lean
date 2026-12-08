/-! Finite certified basin readouts for the shortcut Collatz rewrite system.
The integer m>0 designates overflow. The two hidden natural coordinates
implement a finite antichain, with absorbing states below and above it. -/
namespace HWBasinProbe

abbrev Hidden := Nat × Nat
def LEh (p q : Hidden) := p.1 ≤ q.1 ∧ p.2 ≤ q.2
inductive Zone (m : Nat) where
  | low | atom (i : Fin (m+1)) | high
open Zone

def ix (m n : Nat) : Fin (m+1) := ⟨min n m, by omega⟩
def enc (m : Nat) : Zone m → Hidden
  | low => (0,0)
  | atom i => (i.val, m-i.val)
  | high => (m,m)
def dec (m : Nat) (p : Hidden) : Zone m :=
  if p.1+p.2 < m then low else if p.1+p.2 = m then atom (ix m p.1) else high

theorem retract {m : Nat} (hm : 0 < m) (z : Zone m) : dec m (enc m z) = z := by
  cases z with
  | low => simp [enc,dec,hm]
  | high => simp [enc,dec, show ¬m+m<m by omega, show m ≠ 0 by omega]
  | atom i =>
    have h : i.val + (m-i.val) = m := by have := i.isLt; omega
    simp [enc,dec,h]
    apply Fin.ext
    simp [ix]; omega

def Zle {m} : Zone m → Zone m → Prop
  | low, _ => True
  | _, high => True
  | atom i, atom j => i = j
  | _, _ => False

theorem dec_mono {m} {p q : Hidden} (h : LEh p q) : Zle (dec m p) (dec m q) := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  rcases h with ⟨h₁,h₂⟩
  change a ≤ c at h₁
  change b ≤ d at h₂
  by_cases hab : a+b < m
  · simp [dec, hab, Zle]
  by_cases hcd : c+d < m
  · omega
  by_cases he : a+b = m
  · by_cases hf : c+d = m
    · have h : a = c := by omega
      subst c
      simp [dec, he, hf, Zle]
    · simp [dec, hcd, he, hf, Zle]
  · have hf : c+d ≠ m := by omega
    simp [dec, hab, hcd, he, hf, Zle]

theorem enc_mono {m} {p q : Zone m} (h : Zle p q) : LEh (enc m p) (enc m q) := by
  cases p <;> cases q <;> simp_all [Zle, enc, LEh]
  all_goals omega

def action {m} (k b : Nat) : Zone m → Zone m
  | low => low
  | high => high
  | atom i => atom (ix m (k*i.val+b))

theorem action_mono {m k b} {p q : Zone m} (h : Zle p q) :
    Zle (action k b p) (action k b q) := by
  cases p <;> cases q <;> simp_all [action,Zle]

def alpha (m k b : Nat) (p : Hidden) := enc m (action k b (dec m p))
theorem alpha_mono {m k b} {p q : Hidden} (h : LEh p q) :
    LEh (alpha m k b p) (alpha m k b q) := enc_mono (action_mono (dec_mono h))

def weight {m} (r : Nat → Nat) (M : Nat) : Zone m → Nat
  | low => 0
  | high => M
  | atom i => r i.val

theorem weight_mono {m r M} (hM : ∀ i, r i ≤ M) {p q : Zone m} (h : Zle p q) :
    weight r M p ≤ weight r M q := by
  cases p <;> cases q <;> simp_all [weight, Zle]

/-- Every capped affine digit simulates the exact integer action, even after overflow. -/
theorem atom_action (m k b n : Nat) (hk : 0 < k) :
    action k b (atom (ix m n)) = atom (ix m (k*n+b)) := by
  simp only [action,ix]
  congr 1
  apply Fin.ext
  change min (k*min n m+b) m = min (k*n+b) m
  by_cases hn : n ≤ m
  · rw [Nat.min_eq_left hn]
  · have hm : m ≤ n := by omega
    have hc : m ≤ k*m := by simpa using Nat.mul_le_mul_right m hk
    have hh := Nat.mul_le_mul_left k hm
    rw [Nat.min_eq_right hm, Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]

def theta (m : Nat) (r : Nat → Nat) (M : Nat) (p : Hidden) := weight r M (dec m p)
theorem theta_mono {m r M} (hM : ∀ i, r i ≤ M) {p q : Hidden} (h : LEh p q) :
    theta m r M p ≤ theta m r M q := weight_mono hM (dec_mono h)

structure Rank (m : Nat) (r : Nat → Nat) : Prop where
  cap : ∀ n, r (min n m) = r n
  even : ∀ n, r n ≤ r (2*n)
  odd : ∀ n, r (3*n+2) ≤ r (2*n+1)

/-- The two active rule comparisons hold on the entire hidden grid. -/
theorem active {m r} (hm : 0 < m) (H : Rank m r) (M : Nat) (p : Hidden) :
    theta m r M p ≤ theta m r M (alpha m 2 0 p) ∧
    theta m r M (alpha m 3 2 p) ≤ theta m r M (alpha m 2 1 p) := by
  simp only [theta,alpha,retract hm]
  cases dec m p with
  | low => simp [action,weight]
  | high => simp [action,weight]
  | atom i =>
    simpa only [action,weight,ix,Nat.add_zero,H.cap] using And.intro (H.even i.val) (H.odd i.val)

theorem encoded_score {m r} (hm : 0 < m) (H : Rank m r) (M n : Nat) :
    theta m r M (enc m (atom (ix m n))) = r n := by
  simp [theta,retract hm,weight,ix,H.cap]

theorem composition {m k b l d k' b' l' d'} (hm : 0 < m)
    (hk : 0 < k) (hl : 0 < l) (hk' : 0 < k') (hl' : 0 < l')
    (eq : ∀ n : Nat, l*(k*n+b)+d = l'*(k'*n+b')+d') (p : Hidden) :
    alpha m l d (alpha m k b p) = alpha m l' d' (alpha m k' b' p) := by
  simp only [alpha,retract hm]
  cases dec m p with
  | low => rfl
  | high => rfl
  | atom i =>
    have hi : ix m i.val = i := by
      apply Fin.ext
      exact Nat.min_eq_left (by have := i.isLt; omega)
    rw [← hi, atom_action _ _ _ _ hk, atom_action _ _ _ _ hl,
      atom_action _ _ _ _ hk', atom_action _ _ _ _ hl', eq]

/-- Every arithmetic middle rule holds as an equality off the antichain too. -/
theorem six_middle {m : Nat} (hm : 0 < m) (p : Hidden) :
    alpha m 3 0 (alpha m 2 0 p) = alpha m 2 0 (alpha m 3 0 p) ∧
    alpha m 3 1 (alpha m 2 0 p) = alpha m 2 1 (alpha m 3 0 p) ∧
    alpha m 3 2 (alpha m 2 0 p) = alpha m 2 0 (alpha m 3 1 p) ∧
    alpha m 3 0 (alpha m 2 1 p) = alpha m 2 1 (alpha m 3 1 p) ∧
    alpha m 3 1 (alpha m 2 1 p) = alpha m 2 0 (alpha m 3 2 p) ∧
    alpha m 3 2 (alpha m 2 1 p) = alpha m 2 1 (alpha m 3 2 p) := by
  repeat' apply And.intro
  all_goals exact composition hm (by decide) (by decide) (by decide) (by decide) (fun n => by omega) p

def mark (m n : Nat) := enc m (atom (ix m n))

theorem alpha_mark {m} (hm : 0 < m) (k b n : Nat) (hk : 0 < k) :
    alpha m k b (mark m n) = mark m (k*n+b) := by
  simp [alpha,mark,retract hm,atom_action m k b n hk]

theorem three_left {m : Nat} (hm : 0 < m) :
    alpha m 3 0 (mark m 1) = alpha m 2 1 (mark m 1) ∧
    alpha m 3 1 (mark m 1) = alpha m 2 0 (alpha m 2 0 (mark m 1)) ∧
    alpha m 3 2 (mark m 1) = alpha m 2 1 (alpha m 2 0 (mark m 1)) := by
  simp only [alpha_mark hm _ _ _ (by decide : 0 < 2), alpha_mark hm _ _ _ (by decide : 0 < 3)]
  decide +revert

def T (n : Nat) := if n%2 = 0 then n/2 else (3*n+1)/2
theorem T_even (y : Nat) : T (2*y) = y := by unfold T; split <;> omega
theorem T_odd (y : Nat) : T (2*y+1) = 3*y+2 := by unfold T; split <;> omega

/-- A bounded certificate uses zero distance on the cycle and supplies integer distances on its basin. -/
structure Basin (m M : Nat) where
  mem : Nat → Bool
  distance : Nat → Nat
  support : ∀ n, mem n = true → n < m
  bounded : ∀ n, mem n = true → distance n ≤ M
  closed : ∀ n, mem n = true → mem (T n) = true
  one : distance 1 = 0
  two : distance 2 = 0
  desc : ∀ n, mem n = true → n ≠ 1 → n ≠ 2 → distance n = distance (T n) + 1

def rank {m M} (B : Basin m M) (n : Nat) := if B.mem n then B.distance n else M

theorem rank_bounded {m M} (B : Basin m M) (n : Nat) : rank B n ≤ M := by
  unfold rank
  split
  next h => exact B.bounded n h
  next => exact Nat.le_refl _

theorem rank_step {m M} (B : Basin m M) (n : Nat) : rank B (T n) ≤ rank B n := by
  by_cases h : B.mem n = true
  · have hc := B.closed n h
    simp only [rank,h,hc,ite_true]
    by_cases h₁ : n = 1
    · subst n
      change B.distance 2 ≤ B.distance 1
      rw [B.one,B.two]
      exact Nat.le_refl _
    by_cases h₂ : n = 2
    · subst n
      change B.distance 1 ≤ B.distance 2
      rw [B.one,B.two]
      exact Nat.le_refl _
    have := B.desc n h h₁ h₂
    omega
  · simpa [rank,h] using rank_bounded B (T n)

theorem basin_rank {m M} (B : Basin m M) : Rank m (rank B) := by
  constructor
  · intro n
    by_cases h : n ≤ m
    · rw [Nat.min_eq_left h]
    · have h₁ : B.mem n ≠ true := fun e => by have := B.support n e; omega
      have h₂ : B.mem m ≠ true := fun e => by have := B.support m e; omega
      simp [Nat.min_eq_right (by omega : m ≤ n),rank,h₁,h₂]
  · intro n
    simpa only [T_even] using rank_step B (2*n)
  · intro n
    simpa only [T_odd] using rank_step B (2*n+1)

theorem basin_strict {m M} (B : Basin m M) (hm : 0 < m) (n : Nat)
    (h : B.mem n = true) (h₁ : n ≠ 1) (h₂ : n ≠ 2) :
    theta m (rank B) M (mark m (T n)) < theta m (rank B) M (mark m n) := by
  simp only [mark,encoded_score hm (basin_rank B)]
  have hc := B.closed n h
  simp only [rank,h,hc,ite_true]
  have := B.desc n h h₁ h₂
  omega

inductive Sym where | f | t | d0 | d1 | d2 | L | R
open Sym

def rules : List (List Sym × List Sym) :=
  [([f,R],[R]), ([t,R],[d2,R]), ([f,d0],[d0,f]), ([f,d1],[d0,t]),
   ([f,d2],[d1,f]), ([t,d0],[d1,t]), ([t,d1],[d2,f]), ([t,d2],[d2,t]),
   ([L,d0],[L,t]), ([L,d1],[L,f,f]), ([L,d2],[L,f,t])]

abbrev Point := Nat × Hidden
def weak (p q : Point) := p.1 ≤ q.1 ∧ LEh p.2 q.2
def strict (p q : Point) := p.1 < q.1 ∧ LEh p.2 q.2

def interp (m : Nat) (r : Nat → Nat) (M : Nat) : Sym → Point → Point
  | f, (x,p) => (x,alpha m 2 0 p)
  | t, (x,p) => (x,alpha m 2 1 p)
  | d0, (x,p) => (x,alpha m 3 0 p)
  | d1, (x,p) => (x,alpha m 3 1 p)
  | d2, (x,p) => (x,alpha m 3 2 p)
  | L, (x,_) => (x,mark m 1)
  | R, (x,p) => (x + theta m r M p,(0,0))

def eval (m : Nat) (r : Nat → Nat) (M : Nat) : List Sym → Point → Point
  | [], p => p
  | s::w, p => eval m r M w (interp m r M s p)

private theorem hidden_refl (p : Hidden) : LEh p p := ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem weak_mono {m M} (B : Basin m M) (s : Sym) {p q : Point} (h : weak p q) :
    weak (interp m (rank B) M s p) (interp m (rank B) M s q) := by
  cases s <;> first | exact ⟨h.1,alpha_mono h.2⟩ | exact ⟨h.1,hidden_refl _⟩ |
    exact ⟨Nat.add_le_add h.1 (theta_mono (rank_bounded B) h.2),hidden_refl _⟩

theorem strict_mono {m M} (B : Basin m M) (s : Sym) {p q : Point} (h : strict p q) :
    strict (interp m (rank B) M s p) (interp m (rank B) M s q) := by
  cases s <;> first | exact ⟨h.1,alpha_mono h.2⟩ | exact ⟨h.1,hidden_refl _⟩ |
    exact ⟨Nat.add_lt_add_of_lt_of_le h.1 (theta_mono (rank_bounded B) h.2),hidden_refl _⟩

theorem all_eleven_weak {m M} (hm : 0 < m) (B : Basin m M)
    (u : List Sym × List Sym) (hu : u ∈ rules) (p : Point) :
    weak (eval m (rank B) M u.2 p) (eval m (rank B) M u.1 p) := by
  rcases p with ⟨x,p⟩
  obtain ⟨ha,hb⟩ := active hm (basin_rank B) M p
  obtain ⟨m₀,m₁,m₂,m₃,m₄,m₅⟩ := six_middle hm p
  obtain ⟨l₀,l₁,l₂⟩ := three_left hm
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨Nat.add_le_add_left ha x,hidden_refl _⟩
  · exact ⟨Nat.add_le_add_left hb x,hidden_refl _⟩
  all_goals
    simp only [eval,interp]
    first | rw [m₀] | rw [m₁] | rw [m₂] | rw [m₃] | rw [m₄] | rw [m₅] |
      rw [l₀] | rw [l₁] | rw [l₂]
    exact ⟨Nat.le_refl _,hidden_refl _⟩

inductive Digit where | f | t | d0 | d1 | d2
def symbol : Digit → Sym
  | .f => f | .t => t | .d0 => d0 | .d1 => d1 | .d2 => d2
def advance : Digit → Nat → Nat
  | .f,n => 2*n | .t,n => 2*n+1 | .d0,n => 3*n | .d1,n => 3*n+1 | .d2,n => 3*n+2
def value : List Digit → Nat → Nat
  | [], n => n
  | a::w, n => value w (advance a n)

private theorem digit_mark {m} (hm : 0 < m) (r M) (d : Digit) (x n : Nat) :
    interp m r M (symbol d) (x, mark m n) = (x, mark m (advance d n)) := by
  cases d <;> simp [interp,symbol,advance,alpha_mark hm 2 _ _ (by decide),
    alpha_mark hm 3 _ _ (by decide)]

theorem word_readout {m M} (hm : 0 < m) (B : Basin m M) (w : List Digit)
    (x n : Nat) : eval m (rank B) M (w.map symbol ++ [R]) (x, mark m n) =
    (x + rank B (value w n),(0,0)) := by
  induction w generalizing n with
  | nil => simp [eval,interp,value,mark,encoded_score hm (basin_rank B)]
  | cons d w ih =>
    simp only [List.map_cons,List.cons_append,eval,digit_mark hm,value,ih]

theorem canonical_readout {m M} (hm : 0 < m) (B : Basin m M) (w : List Digit)
    (p : Point) : eval m (rank B) M (L :: w.map symbol ++ [R]) p =
    (p.1 + rank B (value w 1),(0,0)) := by
  exact word_readout hm B w p.1 1

theorem canonical_step_strict {m M} (hm : 0 < m) (B : Basin m M) (u v : List Digit)
    (hu : B.mem (value u 1) = true) (h₁ : value u 1 ≠ 1) (h₂ : value u 1 ≠ 2)
    (hv : value v 1 = T (value u 1)) (p : Point) :
    strict (eval m (rank B) M (L :: v.map symbol ++ [R]) p)
      (eval m (rank B) M (L :: u.map symbol ++ [R]) p) := by
  rw [canonical_readout hm,canonical_readout hm,hv]
  have h := basin_strict B hm (value u 1) hu h₁ h₂
  simp only [mark, encoded_score hm (basin_rank B)] at h
  exact ⟨Nat.add_lt_add_left h _, hidden_refl _⟩

end HWBasinProbe
