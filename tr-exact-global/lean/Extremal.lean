import Std

namespace ClosedFR

def width (n : Nat) := n.log2+1

theorem width_mono {n v : Nat} (h : n ≤ v) : width n ≤ width v := by
  cases n with
  | zero => simp [width,Nat.log2_zero]
  | succ n =>
    have hp : v ≠ 0 := by omega
    have hl := (Nat.le_log2 hp).2 (Nat.le_trans (Nat.log2_self_le (Nat.succ_ne_zero n)) h)
    exact Nat.add_le_add_right hl 1

theorem width_mersenne {k : Nat} (hk : k>0) : width (2^k-1) = k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  have hp := Nat.two_pow_pos j
  have h : (2^(j+1)-1).log2=j := by
    apply (Nat.log2_eq_iff (n:=2^(j+1)-1) (by rw [Nat.pow_succ]; omega)).2
    rw [Nat.pow_succ]; omega
  exact congrArg (·+1) h

/-- The suffix starting at 2^s u−1 takes s odd actions when u is odd and the start exceeds 1. -/
def tail : Nat → Nat → Nat
  | 0, _ => 0
  | s+1, u => width (2^(s+1)*u-1) + tail s (3*u)

theorem tail_mono (s : Nat) {a b : Nat} (h : a ≤ b) : tail s a ≤ tail s b := by
  induction s generalizing a b with
  | zero => simp [tail]
  | succ s ih =>
    exact Nat.add_le_add (width_mono (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ h) _)) (ih (Nat.mul_le_mul_left _ h))

theorem tail_drop (s h u : Nat) : tail s (3^h*u) ≤ tail (s+h) u := by
  induction h generalizing u with
  | zero => simp
  | succ h ih =>
    simp only [Nat.add_succ,tail,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (ih (3*u)) (Nat.le_add_left _ _)

theorem tail_gap (s h u : Nat) (hh : h>0) (hu : u ≤ 3^h) :
    tail s u + (s+h) ≤ tail (s+h) 1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h≠0)
  have skip := tail_drop s j 3
  rw [←Nat.pow_succ] at skip
  have comp := Nat.le_trans (tail_mono s hu) skip
  simp only [Nat.add_succ,tail,Nat.mul_one]
  rw [width_mersenne (by omega)]
  change tail s u + (s+j+1) ≤ (s+j+1) + tail (s+j) 3
  omega

theorem cofactor_ceiling (h : Nat) (hh : 0<h) : 2^(h+1) ≤ 3^h+1 := by
  cases h with
  | zero => omega
  | succ j =>
    induction j with
    | zero => decide
    | succ j ih =>
      have hp := Nat.one_le_pow (j+1) 3 (by decide)
      have h := ih (by omega)
      rw [Nat.pow_succ 2 (j+1+1),Nat.pow_succ 3 (j+1)]
      omega

theorem dynamic_dominance {n k s u : Nat} (hp : u>0) (hf : n+1=2^s*u)
    (hr : n+1<2^(k+1)) (hne : n ≠ 2^k-1) : tail s u + k ≤ tail k 1 := by
  have hk : s<k := by
    apply Classical.byContradiction
    intro x
    have v : k≤s := by omega
    by_cases eq : k=s
    · subst k
      have p := Nat.two_pow_pos s
      have lim : 2^s*u < 2^s*2 := by simpa [Nat.pow_succ, hf] using hr
      have := Nat.lt_of_mul_lt_mul_left lim
      have one : u=1 := by omega
      simp [one] at hf; omega
    · have h1 := Nat.pow_le_pow_of_le (a:=2) (by decide) (show k+1≤s by omega)
      have h2 := Nat.mul_le_mul_left (2^s) (show 1≤u by omega)
      simp at h2; omega
  let h:=k-s
  have hsum : k=s+h := by dsimp [h]; omega
  have hpos : h>0 := by dsimp [h]; omega
  have hmul : 2^s*u < 2^s*2^(h+1) := by
    rw [←Nat.pow_add,←hf]; simpa [hsum,Nat.add_assoc] using hr
  have low := Nat.lt_of_mul_lt_mul_left hmul
  have hi := cofactor_ceiling h hpos
  rw [hsum]; exact tail_gap s h u hpos (by omega)

/-- Operational arithmetic cost, with no transition out of 1. -/
inductive OddCost : Nat → Nat → Prop where
  | stop {n} (h : n≤1 ∨ n%2=0) : OddCost n 0
  | step {n c} (hn : 1<n) (ho : n%2=1) (rest : OddCost ((3*n+1)/2) c) : OddCost n (width n+c)

theorem tail_runs (s u : Nat) (hu : u%2=1) (hn : 1<2^s*u-1) :
    OddCost (2^s*u-1) (tail s u) := by
  induction s generalizing u with
  | zero => simp only [Nat.pow_zero,Nat.one_mul,tail]; exact .stop (Or.inr (by omega))
  | succ s ih =>
    have hp := Nat.two_pow_pos s
    have uz : 0<u := by omega
    have pos := Nat.mul_pos hp uz
    have val : 2^(s+1)*u=2*(2^s*u) := by rw [Nat.pow_succ]; ac_rfl
    have vnext : (3*(2^(s+1)*u-1)+1)/2=2^s*(3*u)-1 := by
      rw [val,show 2^s*(3*u)=3*(2^s*u) by ac_rfl]; omega
    apply OddCost.step hn (by rw [val]; omega)
    rw [vnext]; apply ih _ (by omega)
    rw [show 2^s*(3*u)=3*(2^s*u) by ac_rfl]; omega

theorem factor_two (v : Nat) (hp : 0<v) : ∃ s u, v=2^s*u ∧ u%2=1 := by
  by_cases e : v%2=1
  · exact ⟨0,v,by simp,e⟩
  · have half : 0<v/2 := by omega
    obtain ⟨s,u,h,hu⟩ := factor_two (v/2) half
    refine ⟨s+1,u,?_,hu⟩
    rw [Nat.pow_succ,show 2^s*2*u=2*(2^s*u) by ac_rfl,←h]; omega
termination_by v

theorem oddCost_unique {n c d : Nat} (a : OddCost n c) (b : OddCost n d) : c=d := by
  induction a generalizing d with
  | stop h => cases b <;> omega
  | step h o _ ih =>
    cases b with
    | stop h2 => omega
    | step _ _ b2 => rw [ih b2]

theorem oddCost_dominance {n k c : Nat} (hn : 1<n) (cost : OddCost n c)
    (hr : n+1<2^(k+1)) (hne : n≠2^k-1) : c+k ≤ tail k 1 := by
  obtain ⟨s,u,e,par⟩ := factor_two (n+1) (by omega)
  have en : 2^s*u-1=n := by omega
  have a:=tail_runs s u par (by omega)
  rw [en] at a; rw [oddCost_unique cost a]
  exact dynamic_dominance (by omega) e hr hne

end ClosedFR
