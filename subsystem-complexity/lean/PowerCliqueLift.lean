namespace PowerCliqueLift

private theorem liftCore (A Q R n m t : Nat)
    (hAQ : Q < A) (hRQ : R ≤ Q) (hbase : Q * n = R * m)
    (hqm : A * n ≤ Q * m) (hm : 0 < t * m)
    (he : Q * m - A * n < A - Q)
    (hlarge : A - R ≤ t * (Q * m - A * n))
    (hperiod : A - Q ∣ t * m - 1) :
    let D := A - Q
    let C := A - R
    let e := Q * m - A * n
    let B := (t * e - C) / D
    D ∣ t * e - C ∧ B < t ∧
      A * ((t * n + B) + 1) = R + Q * (t * m + B) := by
  dsimp only
  let D := A - Q
  let C := A - R
  let e := Q * m - A * n
  let B := (t * e - C) / D
  change D ∣ t * e - C ∧ B < t ∧
    A * ((t * n + B) + 1) = R + Q * (t * m + B)
  change e < D at he
  change C ≤ t * e at hlarge
  change D ∣ t * m - 1 at hperiod
  have hD : D + Q = A := Nat.sub_add_cancel (Nat.le_of_lt hAQ)
  have hC : C + R = A := Nat.sub_add_cancel (Nat.le_trans hRQ (Nat.le_of_lt hAQ))
  have hgap : Q - R + R = Q := Nat.sub_add_cancel hRQ
  have heq : e + A * n = Q * m := Nat.sub_add_cancel hqm
  have hC' : C = D + (Q - R) := by omega
  have hscaled := congrArg (t * ·) heq
  have hscaledBase := congrArg (t * ·) hbase
  have hscaledD := congrArg (· * (t * n)) hD
  have hscaledGap := congrArg (· * (t * m)) hgap
  simp only [Nat.mul_add, Nat.add_mul] at hscaled hscaledD hscaledGap
  rw [← Nat.mul_assoc, Nat.mul_comm t A, Nat.mul_assoc,
    ← Nat.mul_assoc t Q, Nat.mul_comm t Q, Nat.mul_assoc] at hscaled
  rw [← Nat.mul_assoc, Nat.mul_comm t Q, Nat.mul_assoc,
    ← Nat.mul_assoc t R, Nat.mul_comm t R, Nat.mul_assoc] at hscaledBase
  have hbalance : t * e + D * (t * n) = (Q - R) * (t * m) := by omega
  have hpredLe : Q - R ≤ (Q - R) * (t * m) := Nat.le_mul_of_pos_right _ hm
  have hpred := Nat.mul_sub (Q - R) (t * m) 1
  simp only [Nat.mul_one] at hpred
  have hbridge : (t * e - C) + D * (t * n + 1) = (Q - R) * (t * m - 1) := by
    rw [Nat.mul_add, Nat.mul_one, hpred]
    omega
  have hdivR : D ∣ (Q - R) * (t * m - 1) := by
    obtain ⟨k, hk⟩ := hperiod
    refine ⟨(Q - R) * k, ?_⟩
    rw [hk]
    exact Nat.mul_left_comm _ _ _
  have hdiv : D ∣ t * e - C :=
    (Nat.dvd_add_iff_left (Nat.dvd_mul_right D (t * n + 1))).mpr (hbridge ▸ hdivR)
  have hB : B * D = t * e - C := Nat.div_mul_cancel hdiv
  have hlt : t * e < t * D := Nat.mul_lt_mul_of_pos_left he (Nat.pos_of_mul_pos_right hm)
  have hBfull : B * D + C = t * e := hB.symm ▸ Nat.sub_add_cancel hlarge
  have hBLe : B * D ≤ t * e := hB ▸ Nat.sub_le (t * e) C
  have hBD : B * D < t * D := Nat.lt_of_le_of_lt hBLe hlt
  refine ⟨hdiv, Nat.lt_of_mul_lt_mul_right hBD, ?_⟩
  have hscaledB := congrArg (B * ·) hD
  simp only [Nat.mul_add] at hscaledB
  rw [Nat.mul_comm B Q, Nat.mul_comm B A] at hscaledB
  simp only [Nat.mul_add, Nat.mul_one]
  omega

/-- A common binary suffix determined by the congruence and the gap bounds. -/
theorem powerSuffix (i v r a : Nat)
    (hd : 2 ^ (r + v) < 3 ^ r)
    (hePos : 0 < 2 ^ (r + v) * 2 ^ (i + v) - 3 ^ r * 2 ^ i)
    (heLt : 2 ^ (r + v) * 2 ^ (i + v) - 3 ^ r * 2 ^ i < 3 ^ r - 2 ^ (r + v))
    (hlarge : 3 ^ r - 2 ^ r ≤ 2 ^ a * (2 ^ (r + v) * 2 ^ (i + v) - 3 ^ r * 2 ^ i))
    (hperiod : 3 ^ r - 2 ^ (r + v) ∣ 2 ^ (a + (i + v)) - 1) :
    let D := 3 ^ r - 2 ^ (r + v)
    let e := 2 ^ (r + v) * 2 ^ (i + v) - 3 ^ r * 2 ^ i
    let C := 3 ^ r - 2 ^ r
    let B := (2 ^ a * e - C) / D
    D ∣ 2 ^ a * e - C ∧ B < 2 ^ a ∧
      3 ^ r * ((2 ^ a * 2 ^ i + B) + 1) =
        2 ^ r + 2 ^ (r + v) * (2 ^ a * 2 ^ (i + v) + B) := by
  apply liftCore (3 ^ r) (2 ^ (r + v)) (2 ^ r) (2 ^ i) (2 ^ (i + v)) (2 ^ a) hd
  · exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right r v)
  · simp only [Nat.pow_add]
    ac_rfl
  · omega
  · exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  · exact heLt
  · exact hlarge
  · simpa only [Nat.pow_add] using hperiod


/-- One step of the accelerated Collatz map. -/
def step (x : Nat) : Nat :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

inductive Parity where
  | odd
  | even
  deriving DecidableEq

/-- A word of accelerated steps, with all states above 1, including both endpoints. -/
def Follows : List Parity → Nat → Nat → Prop
  | [], x, y => x = y ∧ 1 < x
  | .odd :: rest, x, y => 1 < x ∧ x % 2 = 1 ∧ Follows rest (step x) y
  | .even :: rest, x, y => 1 < x ∧ x % 2 = 0 ∧ Follows rest (step x) y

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

/-- The suffix obeys the required parity word when the common scale exceeds 1. -/
theorem powerOrbit (i v r a : Nat)
    (ha : 0 < a)
    (hd : 2 ^ (r + v) < 3 ^ r)
    (hePos : 0 < 2 ^ (r + v) * 2 ^ (i + v) - 3 ^ r * 2 ^ i)
    (heLt : 2 ^ (r + v) * 2 ^ (i + v) - 3 ^ r * 2 ^ i < 3 ^ r - 2 ^ (r + v))
    (hlarge : 3 ^ r - 2 ^ r ≤ 2 ^ a * (2 ^ (r + v) * 2 ^ (i + v) - 3 ^ r * 2 ^ i))
    (hperiod : 3 ^ r - 2 ^ (r + v) ∣ 2 ^ (a + (i + v)) - 1) :
    let D := 3 ^ r - 2 ^ (r + v)
    let e := 2 ^ (r + v) * 2 ^ (i + v) - 3 ^ r * 2 ^ i
    let C := 3 ^ r - 2 ^ r
    let B := (2 ^ a * e - C) / D
    B < 2 ^ a ∧
      Follows (List.replicate r .odd ++ List.replicate v .even)
        (2 ^ a * 2 ^ i + B) (2 ^ a * 2 ^ (i + v) + B) := by
  obtain ⟨_, hB, hEq⟩ := powerSuffix i v r a hd hePos heLt hlarge hperiod
  dsimp only at hB hEq ⊢
  let B := (2 ^ a * (2 ^ (r + v) * 2 ^ (i + v) - 3 ^ r * 2 ^ i) - (3 ^ r - 2 ^ r)) /
    (3 ^ r - 2 ^ (r + v))
  let x := 2 ^ a * 2 ^ i + B
  let y := 2 ^ a * 2 ^ (i + v) + B
  change B < 2 ^ a ∧ Follows (List.replicate r .odd ++ List.replicate v .even) x y
  change 3 ^ r * (x + 1) = 2 ^ r + 2 ^ (r + v) * y at hEq
  have ha2 : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
  change 2 ≤ 2 ^ a at ha2
  have hx : 1 < x := by
    exact Nat.le_trans ha2 (Nat.le_trans
      (Nat.le_mul_of_pos_right (2 ^ a) (Nat.pow_pos (by decide))) (Nat.le_add_right _ _))
  have hy : 1 < y := by
    exact Nat.le_trans ha2 (Nat.le_trans
      (Nat.le_mul_of_pos_right (2 ^ a) (Nat.pow_pos (by decide))) (Nat.le_add_right _ _))
  have hOdd : 3 ^ r * (x + 1) = 2 ^ r * (2 ^ v * y + 1) := by
    rw [Nat.mul_add (2 ^ r), Nat.mul_one, ← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm (2 ^ (r + v) * y)]
    exact hEq
  exact ⟨hB, followsAppend _ _ _ _ _ (oddBlock r x _ hx hOdd) (evenBlock v y hy)⟩


private theorem dvdPowSubOne (D u k : Nat) (hu : 0 < u) (h : D ∣ u - 1) :
    D ∣ u ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hle : u ≤ u ^ k * u := Nat.le_mul_of_pos_left u (Nat.pow_pos hu)
    have hsum : u ^ (k + 1) - 1 = (u ^ k - 1) * u + (u - 1) := by
      rw [Nat.pow_succ u k, Nat.sub_mul, Nat.one_mul]
      omega
    rw [hsum]
    exact (Nat.dvd_add_iff_left h).mp (Nat.dvd_trans ih (Nat.dvd_mul_right _ _))

/-- A supplied positive period yields a valid exponent above any given lower bound. -/
theorem existsLargeExponent (D C e j p lower : Nat)
    (he : 0 < e) (hp : 0 < p) (hperiod : D ∣ 2 ^ p - 1) :
    ∃ a : Nat, lower < a ∧ C ≤ 2 ^ a * e ∧ D ∣ 2 ^ (a + j) - 1 := by
  let k := C + j + lower + 1
  let a := p * k - j
  have hkEq : k = C + j + lower + 1 := rfl
  have hk : k ≤ p * k := Nat.le_mul_of_pos_left k hp
  have hj : j ≤ p * k := Nat.le_trans (by dsimp only [k]; omega) hk
  have ha : a + j = p * k := Nat.sub_add_cancel hj
  have hC : C ≤ a := by omega
  have hlower : lower < a := by omega
  refine ⟨a, hlower, ?_, ?_⟩
  · exact Nat.le_trans hC (Nat.le_trans
      (Nat.le_of_lt (Nat.lt_pow_self (by decide)))
      (Nat.le_mul_of_pos_right _ he))
  · rw [ha, Nat.pow_mul]
    exact dvdPowSubOne D (2 ^ p) k (Nat.pow_pos (by decide)) hperiod

/-- A supplied positive period gives common-suffix orbits at arbitrarily large widths. -/
theorem powerOrbitFromPeriod (i v r p lower : Nat)
    (hd : 2 ^ (r + v) < 3 ^ r)
    (hePos : 0 < 2 ^ (r + v) * 2 ^ (i + v) - 3 ^ r * 2 ^ i)
    (heLt : 2 ^ (r + v) * 2 ^ (i + v) - 3 ^ r * 2 ^ i < 3 ^ r - 2 ^ (r + v))
    (hp : 0 < p)
    (hperiod : 3 ^ r - 2 ^ (r + v) ∣ 2 ^ p - 1) :
    ∃ a : Nat, lower < a ∧
      let D := 3 ^ r - 2 ^ (r + v)
      let e := 2 ^ (r + v) * 2 ^ (i + v) - 3 ^ r * 2 ^ i
      let C := 3 ^ r - 2 ^ r
      let B := (2 ^ a * e - C) / D
      B < 2 ^ a ∧
        Follows (List.replicate r .odd ++ List.replicate v .even)
          (2 ^ a * 2 ^ i + B) (2 ^ a * 2 ^ (i + v) + B) := by
  obtain ⟨a, ha, hlarge, hpow⟩ := existsLargeExponent _ _ _ (i + v) p lower hePos hp hperiod
  exact ⟨a, ha, powerOrbit i v r a (Nat.zero_lt_of_lt ha) hd hePos heLt hlarge hpow⟩

end PowerCliqueLift
