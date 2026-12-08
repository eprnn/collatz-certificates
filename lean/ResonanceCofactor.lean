import ResonanceSchedules

namespace ResonanceCofactor
open ResonanceSchedules
open ResonanceSchedules.Block

private theorem scaleO {n v a} (path : Path (copies O a) n v) :
    2^a*(v+1)=3^a*(n+1) := by
  induction a generalizing n with
  | zero => cases path; simp
  | succ a ih =>
    cases path with
    | odd x h =>
      have q := ih h
      calc
        2^(a+1)*(v+1) = 2*(2^a*(v+1)) := by rw [Nat.pow_succ]; ac_rfl
        _ = 3^a*(2*(3*x+2+1)) := by rw [q]; ac_rfl
        _ = 3^(a+1)*(2*x+1+1) := by rw [show 2*(3*x+2+1)=3*(2*x+1+1) by omega,Nat.pow_succ,Nat.mul_assoc]

private theorem scaleB {v m b} (path : Path (copies B b) v m) :
    8^b*(m+5)=9^b*(v+5) := by
  induction b generalizing v with
  | zero => cases path; simp
  | succ b ih =>
    cases path with
    | bridge x h =>
      have q := ih h
      calc
        8^(b+1)*(m+5) = 8*(8^b*(m+5)) := by rw [Nat.pow_succ]; ac_rfl
        _ = 9^b*(8*(9*x+4+5)) := by rw [q]; ac_rfl
        _ = 9^(b+1)*(8*x+3+5) := by rw [show 8*(9*x+4+5)=9*(8*x+3+5) by omega,Nat.pow_succ,Nat.mul_assoc]

/-- Every passage between O entries satisfies an integer equation involving
only the two cofactors and the three run lengths. n+1=2^(a+2)u at entry and
m+1=2^(a'+2)u' on return. The identity itself holds without assuming u,u' odd. -/
theorem cofactor_return {n m v a b a' u u' : Nat}
    (ho : Path (copies O a) n v) (hb : Path (copies B b) v m)
    (src : n+1=2^(a+2)*u) (dst : m+1=2^(a'+2)*u') :
    2^(a'+3*b)*u'+8^b = 3^(a+2*b)*u+9^b := by
  have H := scaleO ho
  have J := scaleB hb
  have mid : v+1=4*(3^a*u) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2) : 0<2^a)
    calc
      2^a*(v+1)=3^a*(n+1) := H
      _ = 2^a*(4*(3^a*u)) := by rw [src,Nat.pow_add]; change 3^a*(2^a*4*u)=_; ac_rfl
  have end1 : m+5=4*(2^a'*u'+1) := by
    rw [Nat.pow_add] at dst
    change m+1=2^a'*4*u' at dst
    rw [Nat.mul_right_comm (2^a') 4 u'] at dst
    omega
  have mid1 : v+5=4*(3^a*u+1) := by omega
  have K : 8^b*(2^a'*u'+1)=9^b*(3^a*u+1) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<4)
    rw [end1,mid1] at J
    simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using J
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_one] at K
  rw [Nat.pow_add,Nat.pow_add,Nat.pow_mul,Nat.pow_mul]
  change 2^a'*8^b*u'+8^b=3^a*9^b*u+9^b
  simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using K

private theorem runO {n a w : Nat} (h : n+1=2^a*w) :
    ∃ v, Path (copies O a) n v ∧ v+1=3^a*w := by
  induction a generalizing n w with
  | zero => exact ⟨_,.nil _,by simpa using h⟩
  | succ a ih =>
    rw [Nat.pow_succ,Nat.mul_right_comm] at h
    let x := n/2
    have hx : n=2*x+1 := by dsimp [x]; omega
    have term : 3*x+2+1=2^a*(3*w) := by
      rw [Nat.mul_left_comm]; omega
    obtain ⟨v,p,hv⟩ := ih term
    refine ⟨v,?_,?_⟩
    · exact Eq.subst (motive := fun k => Path (copies O (a+1)) k v) hx.symm (.odd x p)
    · rw [hv,Nat.pow_succ,Nat.mul_assoc]

private theorem runB {v b w : Nat} (h : v+5=8^b*w) :
    ∃ m, Path (copies B b) v m ∧ m+5=9^b*w := by
  induction b generalizing v w with
  | zero => exact ⟨_,.nil _,by simpa using h⟩
  | succ b ih =>
    rw [Nat.pow_succ,Nat.mul_right_comm] at h
    let x := v/8
    have hx : v=8*x+3 := by dsimp [x]; omega
    have term : 9*x+4+5=8^b*(9*w) := by
      rw [Nat.mul_left_comm]; omega
    obtain ⟨m,p,hm⟩ := ih term
    refine ⟨m,?_,?_⟩
    · exact Eq.subst (motive := fun k => Path (copies B (b+1)) k m) hx.symm (.bridge x p)
    · rw [hm,Nat.pow_succ,Nat.mul_assoc]

/-- The return equation is sufficient as well as necessary. Positive endpoints
given in cofactor coordinates recover the whole guarded segment. -/
theorem cofactor_return_iff {n m a b a' u u' : Nat}
    (src : n+1=2^(a+2)*u) (dst : m+1=2^(a'+2)*u') :
    (∃ v, Path (copies O a) n v ∧ Path (copies B b) v m) ↔
      2^(a'+3*b)*u'+8^b = 3^(a+2*b)*u+9^b := by
  constructor
  · rintro ⟨v,po,pb⟩
    exact cofactor_return po pb src dst
  · intro eq
    rw [Nat.pow_add,Nat.pow_add,Nat.pow_mul,Nat.pow_mul] at eq
    change 2^a'*8^b*u'+8^b=3^a*9^b*u+9^b at eq
    have K : 8^b*(2^a'*u'+1)=9^b*(3^a*u+1) := by
      simp only [Nat.mul_add,Nat.mul_one]
      simpa only [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using eq
    have cop : Nat.Coprime (8^b) (9^b) := Nat.Coprime.pow b b (by decide)
    obtain ⟨w,hw⟩ := cop.dvd_of_dvd_mul_left ⟨2^a'*u'+1,K.symm⟩
    have endw : 9^b*w=2^a'*u'+1 := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<8) : 0<8^b)
      rw [K,hw,Nat.mul_left_comm]
    have startw : n+1=2^a*(4*u) := by
      simpa only [Nat.pow_add,Nat.mul_assoc] using src
    obtain ⟨v,po,hv⟩ := runO startw
    have vm : v+5=8^b*(4*w) := by
      rw [show 3^a*(4*u)=4*(3^a*u) by ac_rfl] at hv
      rw [Nat.mul_left_comm,←hw]
      omega
    obtain ⟨m',pb,hm'⟩ := runB vm
    have outm : m'=m := by
      rw [show 9^b*(4*w)=4*(9^b*w) by ac_rfl,endw] at hm'
      rw [Nat.pow_add] at dst
      change m+1=2^a'*4*u' at dst
      rw [Nat.mul_right_comm (2^a') 4 u'] at dst
      omega
    exact ⟨v,po,outm ▸ pb⟩

#print axioms cofactor_return_iff
end ResonanceCofactor
