import PowerCliqueLift
import PowerCliquePeriod

namespace SolTPumpLift

open PowerCliqueLift (Parity Follows step)

/- The next three parity lemmas are adapted from PowerCliqueLift. -/
private theorem oddBlock (r x z : Nat) (hx : 1 < x)
    (h : 3 ^ r * (x + 1) = 2 ^ r * (z + 1)) :
    Follows (List.replicate r .odd) x z := by
  induction r generalizing x with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul] at h
    exact ⟨by omega, hx⟩
  | succ r ih =>
    have hpow : 3 ^ (r + 1) % 2 = 1 := by
      simp [Nat.pow_mod]
    have hmod := congrArg (· % 2) h
    rw [Nat.mul_mod (3 ^ (r + 1)), hpow, Nat.one_mul, Nat.mod_mod,
      Nat.pow_succ 2 r, Nat.mul_comm (2 ^ r) 2, Nat.mul_assoc, Nat.mul_mod_right] at hmod
    have hodd : x % 2 = 1 := by omega
    have hstep : step x = (3 * x + 1) / 2 := by
      simp [step, hodd]
    have hnext : 2 * (step x + 1) = 3 * (x + 1) := by
      rw [hstep]
      omega
    have hnextGt : 1 < step x := by rw [hstep]; omega
    have hcancel : 2 * (3 ^ r * (step x + 1)) = 2 * (2 ^ r * (z + 1)) := by
      calc
        _ = 3 ^ r * (2 * (step x + 1)) := Nat.mul_left_comm _ _ _
        _ = 3 ^ (r + 1) * (x + 1) := by rw [hnext, Nat.pow_succ 3 r, Nat.mul_assoc]
        _ = 2 ^ (r + 1) * (z + 1) := h
        _ = _ := by rw [Nat.pow_succ 2 r, Nat.mul_comm (2 ^ r) 2, Nat.mul_assoc]
    exact ⟨hx, hodd, ih (step x) hnextGt (Nat.mul_left_cancel (by decide) hcancel)⟩

private theorem evenBlock (v y : Nat) (hy : 1 < y) :
    Follows (List.replicate v .even) (2 ^ v * y) y := by
  induction v with
  | zero => simpa [Follows] using hy
  | succ v ih =>
    have hpow : 2 ^ (v + 1) * y = 2 * (2 ^ v * y) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ v), Nat.mul_assoc]
    have hsize : y ≤ 2 ^ v * y := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    rw [hpow]
    have hmod := Nat.mul_mod_right 2 (2 ^ v * y)
    have hstep : step (2 * (2 ^ v * y)) = 2 ^ v * y := by
      rw [step, ite_eq_left hmod, Nat.mul_comm 2, Nat.mul_div_left _ (by decide)]
    exact ⟨by omega, hmod, hstep.symm ▸ ih⟩

private theorem followsAppend (u w : List Parity) (x z y : Nat)
    (hu : Follows u x z) (hw : Follows w z y) :
    Follows (u ++ w) x y := by
  induction u generalizing x with
  | nil =>
    obtain ⟨rfl, _⟩ := hu
    exact hw
  | cons p u ih =>
    cases p <;> exact ⟨hu.1, hu.2.1, ih (step x) hu.2.2⟩


/-- The gap above the slope supplies a complemented binary suffix. -/
private theorem liftComplement (A Q R n m S : Nat)
    (hAQ : Q < A) (hRQ : R ≤ Q) (hbase : Q*n = R*m)
    (hgap : Q*m < A*n) (hS : 0 < S) (hm : 0 < m)
    (hlarge : A-R + S*(A*n-Q*m) < S*(A-Q))
    (hperiod : A-Q ∣ S*m-1) :
    ∃ B, B+1 < S ∧ A*(S*(n-1)+B+1) = R+Q*(S*(m-1)+B) := by
  let D := A-Q
  let e := A*n-Q*m
  let C₀ := A-R
  have hD : D+Q = A := Nat.sub_add_cancel (Nat.le_of_lt hAQ)
  have he : e+Q*m = A*n := Nat.sub_add_cancel (Nat.le_of_lt hgap)
  have hepos : 0 < e := Nat.sub_pos_of_lt hgap
  have hC₀ : C₀+R = A := Nat.sub_add_cancel (Nat.le_trans hRQ (Nat.le_of_lt hAQ))
  have hqr : (Q-R)+R = Q := Nat.sub_add_cancel hRQ
  have hC₀' : C₀ = D+(Q-R) := by omega
  have hbalance : e+(Q-R)*m = D*n := by
    have qrm := congrArg (· * m) hqr
    have dn := congrArg (· * n) hD
    simp only [Nat.add_mul] at qrm dn
    omega
  have hSbal : S*e+(Q-R)*(S*m) = D*(S*n) := calc
    _ = S*(e+(Q-R)*m) := by rw [Nat.mul_add]; ac_rfl
    _ = S*(D*n) := by rw [hbalance]
    _ = _ := by ac_rfl
  have hmS : 0 < S*m := Nat.mul_pos hS hm
  have hpred : (Q-R)*(S*m-1)+(Q-R) = (Q-R)*(S*m) := by
    calc
      _ = (Q-R)*((S*m-1)+1) := by simp only [Nat.mul_add, Nat.mul_one]
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ S*m)]
  have hsum : (C₀+S*e)+(Q-R)*(S*m-1) = D*(S*n+1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hdivterm : D ∣ (Q-R)*(S*m-1) := by
    obtain ⟨k, hk⟩ := hperiod
    change S*m-1 = D*k at hk
    refine ⟨(Q-R)*k, ?_⟩
    rw [hk]
    ac_rfl
  have hdivsum : D ∣ (C₀+S*e)+(Q-R)*(S*m-1) :=
    hsum.symm ▸ Nat.dvd_mul_right D (S*n+1)
  have hdiv : D ∣ C₀+S*e := (Nat.dvd_add_iff_left hdivterm).mpr hdivsum
  let C := (C₀+S*e)/D
  have hCD : C*D = C₀+S*e := Nat.div_mul_cancel hdiv
  have hCDlt : C*D < S*D := by
    rw [hCD]
    exact hlarge
  have hC : C < S := Nat.lt_of_mul_lt_mul_right hCDlt
  have hDCD : D < C*D := by
    rw [hCD, hC₀']
    have hp := Nat.mul_pos hS hepos
    omega
  have hOneD : 1*D < C*D := by
    simpa only [Nat.one_mul] using hDCD
  have hC2 : 1 < C := Nat.lt_of_mul_lt_mul_right hOneD
  let B := S-C
  have hBC : B+C = S := Nat.sub_add_cancel (Nat.le_of_lt hC)
  have hB : B+1 < S := by omega
  have hn : 0 < n := by
    by_cases hz : n = 0
    · simp [hz] at hgap
    · omega
  let x := S*(n-1)+B
  let y := S*(m-1)+B
  have hx : x+C = S*n := calc
    _ = S*(n-1)+(B+C) := by simp only [x, Nat.add_assoc]
    _ = S*((n-1)+1) := by simp only [hBC, Nat.mul_add, Nat.mul_one]
    _ = S*n := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hy : y+C = S*m := calc
    _ = S*(m-1)+(B+C) := by simp only [y, Nat.add_assoc]
    _ = S*((m-1)+1) := by simp only [hBC, Nat.mul_add, Nat.mul_one]
    _ = S*m := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have hAx : A*x+A*C = A*(S*n) := by rw [← Nat.mul_add, hx]
  have hQy : Q*y+Q*C = Q*(S*m) := by rw [← Nat.mul_add, hy]
  have hDC : C*D+Q*C = A*C := by rw [Nat.mul_comm C D, ← Nat.add_mul, hD]
  have hSe : S*e+Q*(S*m) = A*(S*n) := calc
    _ = S*(e+Q*m) := by rw [Nat.mul_add]; ac_rfl
    _ = S*(A*n) := by rw [he]
    _ = _ := by ac_rfl
  refine ⟨B,hB,?_⟩
  change A*(x+1) = R+Q*y
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Arbitrarily lift the gap above a power-of-two slope to a guarded trajectory
between two all-ones binary prefixes followed by the same binary suffix. -/
theorem tOrbitFromGaps (i v r : Nat) (hi : 10 ≤ i) (hr : 6 ≤ r) (hv : 0 < v)
    (hd : 2^(r+v)<3^r)
    (he : 0<3^r*2^(i+1)-2^(r+v)*2^(i+v+1))
    (hsmall : 3^r*2^(i+1)-2^(r+v)*2^(i+v+1)<3^r-2^(r+v)) :
    ∃ a B : Nat, r<a ∧ B+1<2^a ∧
      Follows (List.replicate r .odd ++ List.replicate v .even)
        (2^a*(2^(i+1)-1)+B) (2^a*(2^(i+v+1)-1)+B) := by
  let A := 3^r
  let Q := 2^(r+v)
  let R := 2^r
  let D := A-Q
  let e := A*2^(i+1)-Q*2^(i+v+1)
  have hAQ : Q < A := hd
  have hRQ : R ≤ Q := Nat.pow_le_pow_right (by decide) (Nat.le_add_right r v)
  have hgap : Q*2^(i+v+1) < A*2^(i+1) := Nat.lt_of_sub_pos he
  have hbase : Q*2^(i+1)=R*2^(i+v+1) := by
    dsimp [Q,R]
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  obtain ⟨p,hp,hperiod⟩ := PowerCliquePeriod.existsLiftPeriod r v hd
  obtain ⟨a,ha,hbig,hper⟩ := PowerCliqueLift.existsLargeExponent D (A-R+1)
    (D-e) (i+v+1) p r (Nat.sub_pos_of_lt hsmall) hp hperiod
  let S := 2^a
  have hS : 0 < S := Nat.pow_pos (by decide)
  have ha2 : 2 ≤ S := by
    have h : 2^1 ≤ 2^a := Nat.pow_le_pow_right (by decide) (by omega)
    exact h
  have hslt : A-R + S*e < S*D := by
    change A-R+1 ≤ S*(D-e) at hbig
    rw [Nat.mul_sub S D e] at hbig
    omega
  have hper' : D ∣ S*2^(i+v+1)-1 := by
    change D ∣ 2^a*2^(i+v+1)-1
    rw [← Nat.pow_add]
    exact hper
  obtain ⟨B,hB,hEq⟩ := liftComplement A Q R (2^(i+1)) (2^(i+v+1)) S
    hAQ hRQ hbase hgap hS (Nat.pow_pos (by decide)) hslt hper'
  let x := S*(2^(i+1)-1)+B
  let y := S*(2^(i+v+1)-1)+B
  have hn : 0 < 2^(i+1)-1 := by
    have hh : 2^1 ≤ 2^(i+1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hm : 0 < 2^(i+v+1)-1 := by
    have hh : 2^1 ≤ 2^(i+v+1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hx : 1 < x := Nat.le_trans ha2
    (Nat.le_trans (Nat.le_mul_of_pos_right _ hn) (Nat.le_add_right _ _))
  have hy : 1 < y := Nat.le_trans ha2
    (Nat.le_trans (Nat.le_mul_of_pos_right _ hm) (Nat.le_add_right _ _))
  have hOdd : 3^r*(x+1) = 2^r*(2^v*y+1) := by
    rw [Nat.mul_add (2^r), Nat.mul_one, ← Nat.mul_assoc, ← Nat.pow_add,
      Nat.add_comm (2^(r+v)*y)]
    exact hEq
  exact ⟨a,B,ha,hB,followsAppend _ _ _ _ _ (oddBlock r x _ hx hOdd) (evenBlock v y hy)⟩

end SolTPumpLift

#print axioms SolTPumpLift.tOrbitFromGaps
