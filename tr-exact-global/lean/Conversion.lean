import Extremal

namespace ClosedFR
inductive Digit where | bin (d : Fin 2) | ter (d : Fin 3)
  deriving DecidableEq, Repr

def value : List Digit → Nat
  | [] => 1
  | .bin d :: w => 2*value w + d.val
  | .ter d :: w => 3*value w + d.val

def prep : List Digit → Nat
  | [] => 0
  | .bin _ :: w => prep w
  | .ter _ :: w => width (value w) + prep w

def count : List Digit → Nat
  | [] => 0
  | .bin _ :: w => count w
  | .ter _ :: w => count w + 1

def Pure (w : List Digit) := count w = w.length

theorem count_le (w : List Digit) : count w ≤ w.length := by
  induction w with
  | nil => decide
  | cons d w ih => cases d <;> simp [count] <;> omega

theorem value_bounds (w : List Digit) : 2^w.length ≤ value w ∧ value w < 2*3^w.length := by
  induction w with
  | nil => decide
  | cons d w ih =>
    cases d with
    | bin d => have q:=d.isLt; simp [value,Nat.pow_succ]; omega
    | ter d => have q:=d.isLt; simp [value,Nat.pow_succ]; omega

theorem pure_bounds (w : List Digit) (p : Pure w) : 3^w.length ≤ value w := by
  induction w with
  | nil => decide
  | cons d w ih =>
    have c := count_le w
    cases d with
    | bin d => simp [Pure,count] at p; omega
    | ter d =>
      have hp : Pure w := by simpa [Pure,count] using p
      have := ih hp
      simp [value,Nat.pow_succ]; omega

/-- Converting an arbitrary word can gain at most one step per position over a pure ternary word. -/
theorem prep_disadvantage (a b : List Digit) (len : a.length=b.length) (pure : Pure b) : prep a ≤ prep b+a.length := by
  induction a generalizing b with
  | nil => simp [prep]
  | cons d a ih =>
    cases b with
    | nil => simp at len
    | cons e b =>
      have hlen : a.length=b.length := by simpa using len
      cases e with
      | bin e => have := count_le b; simp [Pure,count] at pure; omega
      | ter e =>
        have pb : Pure b := by simpa [Pure,count] using pure
        have prev := ih b hlen pb
        have low := pure_bounds b pb
        have high := (value_bounds a).2
        rw [hlen] at high
        have positive := Nat.one_le_pow b.length 3 (by decide)
        have width2 := width_mono (show value a ≤ 2*value b by omega)
        have eq : width (2*value b) = width (value b)+1 := by
          unfold width; rw [Nat.log2_two_mul (by omega)]
        rw [eq] at width2
        cases d <;> simp [prep] <;> omega

/-- Largest possible contribution of the j rightmost ternary positions at a fixed final value. -/
def potential : Nat → Nat → Nat
  | 0,_ => 0
  | j+1,n => width (n/3) + potential j (n/3)

theorem potential_mono (j : Nat) {a b : Nat} (h : a ≤ b) : potential j a ≤ potential j b := by
  induction j generalizing a b with
  | zero => simp [potential]
  | succ j ih =>
    have d := Nat.div_le_div_right (c:=3) h
    exact Nat.add_le_add (width_mono d) (ih d)

theorem potential_grows (j n : Nat) : potential j n < potential (j+1) n := by
  induction j generalizing n with
  | zero => simp [potential,width]
  | succ j ih => exact Nat.add_lt_add_left (ih (n/3)) _

theorem potential_strict {t m : Nat} (h : t<m) (n : Nat) : potential t n < potential m n := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases e : t=m
    · subst t; apply potential_grows
    · exact Nat.lt_trans (ih (by omega)) (potential_grows m n)

theorem prep_potential (w : List Digit) : prep w ≤ potential (count w) (value w) := by
  induction w with
  | nil => decide
  | cons d w ih =>
    cases d with
    | bin d => exact Nat.le_trans ih (potential_mono _ (by simp [value]; omega))
    | ter d =>
      have eq : (3*value w + d.val)/3 = value w := by have := d.isLt; omega
      simp [prep,potential,count,value,eq]; exact ih

theorem pure_potential (w : List Digit) (p : Pure w) : prep w = potential w.length (value w) := by
  induction w with
  | nil => decide
  | cons d w ih =>
    cases d with
    | bin d => have := count_le w; simp [Pure,count] at p; omega
    | ter d =>
      have pp : Pure w := by simpa [Pure,count] using p
      have eq : (3*value w + d.val)/3 = value w := by have := d.isLt; omega
      simp [prep,potential,value,eq,ih pp]

def ternary : Nat → Nat → List Digit
  | 0,_ => []
  | m+1,n => .ter ⟨n%3, Nat.mod_lt _ (by decide)⟩ :: ternary m (n/3)

theorem ternary_spec (m n : Nat) (lo : 3^m≤n) (hi : n<2*3^m) :
    (ternary m n).length=m ∧ Pure (ternary m n) ∧ value (ternary m n)=n := by
  induction m generalizing n with
  | zero => simp [ternary,Pure,count,value] at *; omega
  | succ m ih =>
    rw [Nat.pow_succ] at lo hi
    obtain ⟨l,p,v⟩ := ih (n/3) (by omega) (by omega)
    simp [ternary,l,Pure,count,value,v,Pure] at p ⊢; omega

theorem pure_recovers (w : List Digit) (p : Pure w) : ternary w.length (value w)=w := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    cases d with
    | bin d => have := count_le w; simp [Pure,count] at p; omega
    | ter d =>
      have hp : Pure w := by simpa [Pure,count] using p
      have e : (3*value w + d.val)/3=value w := by have := d.isLt; omega
      have r : (3*value w + d.val)%3=d.val := by have := d.isLt; omega
      simp [ternary,value,e,r,ih hp]

def exponent (m : Nat) := width (3^m)
def star (m : Nat) := 2^(exponent m)-1
def starWord (m : Nat) := ternary m (star m)

theorem star_bounds (m : Nat) : 3^m ≤ star m ∧ star m < 2*3^m := by
  have p := Nat.one_le_pow m 3 (by decide)
  have high := Nat.lt_log2_self (n:=3^m)
  have low := Nat.log2_self_le (n:=3^m) (by omega)
  unfold star exponent width
  constructor
  · omega
  · rw [Nat.pow_succ]; omega

theorem exponent_gt (m : Nat) : m < exponent m := by
  have h := Nat.pow_le_pow_left (by decide : 2≤3) m
  have l := (Nat.le_log2 (by have := Nat.one_le_pow m 3 (by decide); omega : 3^m≠0)).2 h
  unfold exponent width; omega

theorem star_spec (m : Nat) : (starWord m).length=m ∧ Pure (starWord m) ∧ value (starWord m)=star m :=
  ternary_spec m _ (star_bounds m).1 (star_bounds m).2

theorem star_run {m : Nat} (hm : 0<m) : OddCost (star m) (tail (exponent m) 1) := by
  have p := Nat.one_lt_pow (by omega : m≠0) (by decide : 1<3)
  have h := (star_bounds m).1
  have large : 1<star m := by omega
  unfold star at large ⊢
  simpa only [Nat.mul_one] using tail_runs (exponent m) 1 (by decide) (by simpa only [Nat.mul_one] using large)

theorem score_max (w : List Digit) {c : Nat} (cost : OddCost (value w) c) (hm : w.length>0)
    (other : w ≠ starWord w.length) : prep w + c < prep (starWord w.length) + tail (exponent w.length) 1 := by
  let m := w.length
  obtain ⟨len,pure,val⟩ := star_spec m
  change prep w+c < prep (starWord m) + tail (exponent m) 1
  by_cases same : value w=star m
  · have notp : ¬ Pure w := by
      intro p; apply other; exact (pure_recovers w p).symm.trans (congrArg (ternary m) same)
    have fewer : count w < m := by have t := count_le w; unfold Pure at notp; dsimp [m]; omega
    have bound := Nat.lt_of_le_of_lt (prep_potential w) (potential_strict fewer (value w))
    have pe := pure_potential _ pure
    rw [len,val] at pe
    rw [same,←pe] at bound
    have canon := star_run (m:=m) hm
    rw [←same] at canon
    rw [oddCost_unique cost canon]; omega
  · have pb := prep_disadvantage w (starWord m) len.symm pure
    have ub := (value_bounds w).2
    have lb := (value_bounds w).1
    have pos := Nat.one_lt_pow (by omega : w.length≠0) (by decide : 1<2)
    have large : 3^m < 2^(exponent m) := Nat.lt_log2_self
    have within : value w+1 < 2^(exponent m+1) := by
      rw [Nat.pow_succ]; change value w<2*3^m at ub; omega
    have tailBound := oddCost_dominance (by omega) cost within same
    have gap := exponent_gt m
    change prep w ≤ prep (starWord m)+m at pb
    omega

end ClosedFR
