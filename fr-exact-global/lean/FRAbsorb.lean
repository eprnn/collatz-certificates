import FinalCostFormula

namespace FRGlobal
open ClosedFR
abbrev H (m : Nat) := score (starWord m)

private theorem sums_split (a b : Nat) (f : Nat → Nat) :
    sumBelow (a+b) f = sumBelow a f + sumBelow b (fun j => f (a+j)) := by
  induction a generalizing f with
  | zero => simp [sumBelow]
  | succ a ih =>
    rw [Nat.succ_add,sumBelow_succ,sumBelow_succ a,ih]
    simp only [Nat.succ_add,Nat.add_succ,Nat.add_zero,Nat.add_assoc]

private theorem sums_le (n : Nat) (f g : Nat → Nat) (h : ∀ i<n, f i≤g i) :
    sumBelow n f ≤ sumBelow n g := by
  induction n generalizing f g with
  | zero => simp [sumBelow]
  | succ n ih =>
    rw [sumBelow_succ,sumBelow_succ]
    exact Nat.add_le_add (h 0 (by omega)) (ih _ _ (fun j hj => h (j+1) (by omega)))

private theorem sums_const_add (a n : Nat) (f : Nat → Nat) :
    sumBelow n (fun j => a+f j) = a*n+sumBelow n f := by
  induction n generalizing f with
  | zero => simp [sumBelow]
  | succ n ih =>
    rw [sumBelow_succ,sumBelow_succ n f,ih,Nat.mul_succ]; omega

private theorem k_eq (n : Nat) : exponent n = floorLogThree n+1 := rfl

private theorem f_lower (a b : Nat) : floorLogThree a+floorLogThree b≤floorLogThree (a+b) := by
  apply (Nat.le_log2 (Nat.ne_of_gt (Nat.pow_pos (by decide : 0<3)))).mpr
  rw [Nat.pow_add,Nat.pow_add]
  exact Nat.mul_le_mul (Nat.log2_self_le (Nat.ne_of_gt (Nat.pow_pos (by decide : 0<3))))
    (Nat.log2_self_le (Nat.ne_of_gt (Nat.pow_pos (by decide : 0<3))))

private theorem f_upper (a b : Nat) : floorLogThree (a+b) ≤ floorLogThree a+floorLogThree b+1 := by
  have sm : floorLogThree (a+b)<floorLogThree a+floorLogThree b+2 := by
    apply (Nat.log2_lt (Nat.ne_of_gt (Nat.pow_pos (by decide : 0<3)))).mpr
    rw [show floorLogThree a+floorLogThree b+2=(floorLogThree a+1)+(floorLogThree b+1) by omega,Nat.pow_add,Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_log2_self (n:=3^a)) (Nat.lt_log2_self (n:=3^b))
  omega

private theorem f_ge (a : Nat) : a ≤ floorLogThree a := by
  have h := exponent_gt a
  rw [k_eq] at h; omega

private theorem k_shift (a b : Nat) : exponent a+b ≤ exponent (a+b) := by
  have l := f_lower a b; have h := f_ge b; simp only [k_eq]; omega

private theorem k_pair (a b : Nat) : exponent a+exponent b ≤ exponent (a+b+2) := by
  have e := f_lower a b
  have h := k_shift (a+b) 2
  simp only [k_eq] at *; omega

private def extra (j : Nat) := ceilLogThree j-j

private theorem ceil_ge (j : Nat) : j≤ceilLogThree j := by
  have h := f_ge j
  by_cases z : j=0 <;> simp [ceilLogThree,z] <;> omega

private theorem extra_shift (j s : Nat) : extra j ≤ extra (s+j) := by
  have h := f_lower s j
  have lo := f_ge s
  by_cases z : j=0
  · subst j; simp [extra,ceilLogThree]
  · have nz : s+j≠0 := by omega
    simp only [extra,ceilLogThree,ite_eq_right z,ite_eq_right nz]
    omega

private def E (k : Nat) := sumBelow k extra
private def Q (k : Nat) := k*k+E k
private def P (m : Nat) := sumBelow m (fun i => exponent m-floorLogThree (i+1))

private theorem e_le (x s : Nat) : E x+E s ≤ E (x+s) := by
  unfold E
  rw [sums_split]
  exact Nat.add_le_add_left (sums_le s _ _ (fun j _ => extra_shift j x)) _

private theorem q_shift (k s : Nat) : Q k + 2*k*s + s*s ≤ Q (k+s) := by
  have e := e_le k s
  unfold Q
  have eq : (k+s)*(k+s) = k*k + 2*k*s + s*s := by grind
  rw [eq]; omega

private theorem q_mono {a b : Nat} (h : a≤b) : Q a ≤ Q b := by
  have e := q_shift a (b-a)
  rw [show a+(b-a)=b by omega] at e; omega

private theorem q_super (a b : Nat) (ha : 0<a) (hb : 0<b) : Q a+Q b < Q (a+b) := by
  have e := e_le a b
  have pos := Nat.mul_pos ha hb
  have eq : (a+b)*(a+b)=a*a+b*b+2*(a*b) := by grind
  unfold Q
  rw [eq]; omega

private theorem h_decomp (m : Nat) (hm : 0<m) : H m=P m+Q (exponent m) := by
  unfold H
  rw [exact_maximum_formula _ hm]
  apply congrArg (P m + ·)
  rw [show Q (exponent m)=sumBelow (exponent m) (fun j => exponent m+extra j) from (sums_const_add _ _ _).symm]
  apply sumBelow_congr
  intro j hj
  have h := ceil_ge j
  unfold extra; omega

private theorem p_mono (m s : Nat) : P m ≤ P (m+s) := by
  have km := k_shift m s
  unfold P
  rw [sums_split]
  have h := sums_le m (fun i => exponent m - floorLogThree (i+1)) (fun i => exponent (m+s) - floorLogThree (i+1)) (by intro i _; omega)
  omega

private theorem p_super (m u : Nat) : P m+P u ≤ P (m+u+2) := by
  let k := exponent (m+u+2)
  have both : exponent m+exponent u ≤ k := k_pair _ _
  have f : ∀ i, floorLogThree (m+i+1) ≤ floorLogThree m+floorLogThree (i+1)+1 := by
    intro i; simpa only [Nat.add_assoc] using f_upper m (i+1)
  have h1 := sums_le m (fun i => exponent m-floorLogThree (i+1)) (fun i => k-floorLogThree (i+1)) (by intro i _; omega)
  have h2 := sums_le u (fun i => exponent u-floorLogThree (i+1)) (fun i => k-floorLogThree (m+i+1))
    (by intro i _; have := f i; rw [k_eq m] at both; omega)
  change _ ≤ sumBelow (m+u+2) (fun i => k-floorLogThree (i+1))
  rw [sums_split (m+u) 2, sums_split m u]
  unfold P
  omega

theorem absorb_side (m s : Nat) (hm : 0<m) (hs : 0<s) : H m + s*(s+1) < H (m+s) := by
  rw [h_decomp m hm,h_decomp (m+s) (by omega)]
  have prep := p_mono m s
  have dynamic := q_shift (exponent m) s
  have inc := q_mono (k_shift m s)
  have km := exponent_gt m
  have big := Nat.mul_le_mul_right s (show 2≤2*exponent m by omega)
  rw [Nat.mul_add,Nat.mul_one]; omega

theorem absorb_closed (m u : Nat) (hm : 0<m) (hu : 0<u) : H m+H u < H (m+u+2) := by
  rw [h_decomp _ hm,h_decomp _ hu,h_decomp _ (by omega)]
  have p := p_super m u
  have l := exponent_gt m; have r := exponent_gt u
  have q := q_super (exponent m) (exponent u) (by omega) (by omega)
  have k := q_mono (k_pair m u)
  omega

theorem side_strict (n : Nat) (hn : 4≤n) : n*(n+1)<H (n-2) := by
  by_cases h : n<6
  · have cases : n=4 ∨ n=5 := by omega
    rcases cases with rfl|rfl <;> decide +kernel
  · let m:=n-2
    have grow := k_shift 4 (m-4)
    have base : exponent 4 = 7 := by decide +kernel
    rw [base,show 4+(m-4)=m by dsimp [m]; omega] at grow
    have large : n+1 ≤ exponent m := by dsimp [m] at *; omega
    have sq := Nat.mul_le_mul large large
    have gp : n*(n+1)<(n+1)*(n+1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    rw [h_decomp _ (by omega)]
    change n*(n+1) < P m + (exponent m*exponent m + E (exponent m)); omega

end FRGlobal
