import Score

namespace ClosedFR

def sumBelow (n : Nat) (f : Nat → Nat) := ((List.range n).map f).sum

theorem sumBelow_succ (n : Nat) (f : Nat → Nat) :
    sumBelow (n+1) f = f 0 + sumBelow n (fun j => f (j+1)) := by
  simp [sumBelow,List.range_succ_eq_map,List.map_map,Function.comp_def]

theorem sumBelow_congr (n : Nat) {f g : Nat → Nat} (h : ∀ j<n, f j=g j) : sumBelow n f=sumBelow n g := by
  unfold sumBelow
  congr 1
  apply List.map_congr_left
  simpa using h

theorem potential_sum (m n : Nat) :
    potential m n = sumBelow m (fun i => width (n / 3^(i+1))) := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    rw [sumBelow_succ, potential, ih]
    simp only [Nat.zero_add,Nat.pow_one]
    congr 1
    apply sumBelow_congr; intro i _
    rw [Nat.div_div_eq_div_mul,Nat.pow_succ 3 (i+1),Nat.mul_comm 3]

theorem tail_sum (s t : Nat) :
    tail s (3^t) = sumBelow s (fun j => width (2^(s-j)*3^(t+j)-1)) := by
  induction s generalizing t with
  | zero => rfl
  | succ s ih =>
    rw [sumBelow_succ,tail,show 3*3^t=3^(t+1) by rw [Nat.pow_succ,Nat.mul_comm],ih]
    simp only [Nat.add_zero,Nat.sub_zero,Nat.succ_sub_succ_eq_sub]
    congr 1
    apply sumBelow_congr; intro j _
    rw [show t+1+j=t+(j+1) by omega]

/-- The width after removing a suffix of radix a from a k-bit Mersenne word. -/
theorem width_mersenne_div {a k : Nat} (hp : 0<a) (bound : a<2^k) :
    width ((2^k-1)/a) = k-a.log2 := by
  let r:=k-a.log2-1
  have lk : a.log2<k := (Nat.log2_lt (by omega)).2 bound
  have kr : k=r+(a.log2+1) := by dsimp [r]; omega
  have kp : k=r+1+a.log2 := by omega
  have low := Nat.log2_self_le (n:=a) (by omega)
  have high := Nat.lt_log2_self (n:=a)
  have lo : 2^r≤(2^k-1)/a := by
    apply (Nat.le_div_iff_mul_le hp).2
    have h := Nat.mul_lt_mul_of_pos_left high (Nat.two_pow_pos r)
    rw [←Nat.pow_add,←kr] at h; omega
  have hi : (2^k-1)/a < 2^(r+1) := by
    apply (Nat.div_lt_iff_lt_mul hp).2
    have h := Nat.mul_le_mul_left (2^(r+1)) low
    rw [←Nat.pow_add,←kp] at h
    have := Nat.two_pow_pos k; omega
  have p := Nat.two_pow_pos r
  have eq := (Nat.log2_eq_iff (n:=(2^k-1)/a) (by omega)).2 ⟨lo,hi⟩
  unfold width; omega

def floorLogThree (j : Nat) := (3^j).log2
/-- Integer ceiling of log₂(3^j). -/
def ceilLogThree (j : Nat) := if j=0 then 0 else floorLogThree j+1

private theorem three_pow_odd (j : Nat) : 3^j%2=1 := by
  induction j with
  | zero => decide
  | succ j ih => rw [Nat.pow_succ]; omega

private theorem two_pow_lt_three_log (j : Nat) (hj : 0<j) : 2^(floorLogThree j)<3^j := by
  have p := Nat.one_lt_pow (by omega : j≠0) (by decide : 1<3)
  have lo := Nat.log2_self_le (n:=3^j) (by omega)
  have lp : 0<floorLogThree j := (Nat.le_log2 (by omega)).2 (show 2≤3^j by omega)
  have odd := three_pow_odd j
  change 2^(floorLogThree j)≤3^j at lo
  obtain ⟨k,e⟩:=Nat.exists_eq_succ_of_ne_zero (show floorLogThree j≠0 by omega)
  rw [e,Nat.pow_succ] at lo ⊢; omega

theorem width_odd_point (r j : Nat) (hr : 0<r) :
    width (2^r*3^j-1)=r+ceilLogThree j := by
  by_cases zero : j=0
  · subst j; simpa [ceilLogThree] using width_mersenne hr
  · have low := two_pow_lt_three_log j (by omega)
    have high := Nat.lt_log2_self (n:=3^j)
    change 3^j<2^(floorLogThree j+1) at high
    have lo := Nat.mul_lt_mul_of_pos_left low (Nat.two_pow_pos r)
    have hi := Nat.mul_lt_mul_of_pos_left high (Nat.two_pow_pos r)
    rw [←Nat.pow_add] at lo hi
    rw [←Nat.add_assoc] at hi
    have p := Nat.two_pow_pos (r+floorLogThree j)
    have eq := (Nat.log2_eq_iff (n:=2^r*3^j-1) (k:=r+floorLogThree j) (by omega)).2 ⟨by omega,by omega⟩
    simp only [width,eq,ceilLogThree,ite_eq_right zero]; omega

theorem preparation_formula (m : Nat) : prep (starWord m) =
    sumBelow m (fun i => exponent m-floorLogThree (i+1)) := by
  obtain ⟨l,p,v⟩ := star_spec m
  rw [pure_potential _ p,l,v,potential_sum]
  apply sumBelow_congr; intro i hi
  have h := Nat.pow_le_pow_of_le (a:=3) (by decide) (show i+1≤m by omega)
  have b : 3^m<2^(exponent m) := Nat.lt_log2_self
  exact width_mersenne_div (Nat.pow_pos (by decide : 0<3)) (Nat.lt_of_le_of_lt h b)

theorem dynamic_formula (k : Nat) : tail k 1 =
    sumBelow k (fun j => k-j+ceilLogThree j) := by
  have eq := tail_sum k 0
  simp only [Nat.pow_zero,Nat.zero_add] at eq
  rw [eq]; apply sumBelow_congr; intro j hj
  exact width_odd_point _ _ (by omega)

/-- Exact maximum for every nonempty length-m mixed payload after deletion of fR. -/
theorem exact_maximum_formula (m : Nat) (hm : 0<m) : score (starWord m) =
    sumBelow m (fun i => exponent m-floorLogThree (i+1)) +
    sumBelow (exponent m) (fun j => exponent m-j+ceilLogThree j) := by
  rw [champion_score _ hm,preparation_formula,dynamic_formula]

end ClosedFR
