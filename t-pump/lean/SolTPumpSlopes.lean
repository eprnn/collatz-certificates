import Std

/- The private approximation and growth lemmas through numMul are adapted from
   Astra's PowerCliqueSlopes.lean in eprnn/collatz-certificates v1.1.0.
   The orientation and arithmetic window below use the opposite slope. -/

namespace SolTPumpSlopes
private def numerator (v r : Nat) : Nat := 2 ^ (r + 2 * v)

private theorem numPos (v r : Nat) : 0 < numerator v r := Nat.pow_pos (by decide)

private theorem threePos (r : Nat) : 0 < 3 ^ r := Nat.pow_pos (by decide)

private theorem numAdd (v w r s : Nat) :
    numerator (v + w) (r + s) = numerator v r * numerator w s := by
  unfold numerator
  rw [← Nat.pow_add]
  congr 1
  omega

private theorem numSucc (v r : Nat) : numerator v (r + 1) = 2 * numerator v r := by
  have he : r + 1 + 2 * v = (r + 2 * v) + 1 := by omega
  unfold numerator
  rw [he, Nat.pow_succ, Nat.mul_comm]

private theorem boundary {P : Nat → Prop} [DecidablePred P]
    (hzero : ¬ P 0) (n : Nat) (hn : P n) :
    ∃ k, ¬ P k ∧ P (k + 1) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases h : P n
    · exact ih h
    · exact ⟨n, h, hn⟩

private theorem normalized (v : Nat) :
    ∃ r, 3 ^ r ≤ numerator v r ∧ 2 * numerator v r < 3 * 3 ^ r := by
  let P := fun r => numerator v r < 3 ^ r
  have hzero : ¬ P 0 := by
    have := numPos v 0
    simpa [P] using (show ¬ numerator v 0 < 1 by omega)
  let m := 2 * v + 1
  have hpower : 8 ^ m < 9 ^ m := Nat.pow_lt_pow_left (by decide) (by omega)
  have hend : P (m + m) := by
    change 2 ^ (m + m + 2 * v) < 3 ^ (m + m)
    calc
      _ ≤ 2 ^ (3 * m) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 8 ^ m := Nat.pow_mul 2 3 m
      _ < 9 ^ m := hpower
      _ = _ := by
        change (3 ^ 2) ^ m = _
        rw [← Nat.pow_mul]
        congr 1
        omega
  obtain ⟨r, hr, hrs⟩ := boundary (P := P) hzero _ hend
  change ¬ numerator v r < 3 ^ r at hr
  change numerator v (r + 1) < 3 ^ (r + 1) at hrs
  rw [numSucc, Nat.pow_succ, Nat.mul_comm (3 ^ r)] at hrs
  exact ⟨r, Nat.le_of_not_gt hr, hrs⟩

private theorem normalized_mono {v w r s : Nat} (hvw : v ≤ w)
    (hr : 3 ^ r ≤ numerator v r) (hs : 2 * numerator w s < 3 * 3 ^ s) :
    r ≤ s := by
  by_cases h : r ≤ s
  · exact h
  exfalso
  let t := r - (s + 1)
  have hre : r = (s + 1) + t := by omega
  have hp : numerator v (s + 1) ≤ numerator w (s + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [← numSucc, Nat.mul_comm 3, ← Nat.pow_succ] at hs
  have he : numerator v r = numerator v (s + 1) * 2 ^ t := by
    rw [hre, ← Nat.add_zero v, numAdd]
    rfl
  have hlt : numerator v (s + 1) < 3 ^ (s + 1) := Nat.lt_of_le_of_lt hp hs
  have hpow : 2 ^ t ≤ 3 ^ t := Nat.pow_le_pow_left (by decide) _
  have hbad : numerator v r < 3 ^ r := calc
    _ = _ := he
    _ < 3 ^ (s + 1) * 2 ^ t :=
      Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by decide))
    _ ≤ 3 ^ (s + 1) * 3 ^ t := Nat.mul_le_mul_left _ hpow
    _ = _ := by rw [← Nat.pow_add, ← hre]
  omega

private theorem collision (M : Nat) (f : Nat → Nat) (hf : ∀ k, f k < M) :
    ∃ j k, j < k ∧ k ≤ M ∧ f j = f k := by
  apply Classical.byContradiction
  intro h
  have hnodup : ((List.range (M + 1)).map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro j k hj hk hjk
    intro he
    exact h ⟨j, k, hjk, Nat.le_of_lt_succ (by simpa using hk), by simpa using he⟩
  have hsub : ((List.range (M + 1)).map f) ⊆ List.range M := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (hf k)
  have hlen := hnodup.length_le_of_subset hsub
  simp at hlen
  omega

private theorem binClose (M a b c e : Nat) (hb : 0 < b) (he : 0 < e)
    (hce : e ≤ c) (hbin : M * a / b = M * c / e) :
    M * (a * e) < (M + 1) * (c * b) := by
  let q := M * a / b
  have ha : M * a < (q + 1) * b := (Nat.div_lt_iff_lt_mul hb).mp (by omega)
  have hc : q * e ≤ M * c := (Nat.le_div_iff_mul_le he).mp (by omega)
  calc
    _ = (M * a) * e := by ac_rfl
    _ < ((q + 1) * b) * e := Nat.mul_lt_mul_of_pos_right ha he
    _ = (q * e + e) * b := by simp only [Nat.add_mul, Nat.one_mul]; ac_rfl
    _ ≤ (M * c + c) * b := Nat.mul_le_mul_right _ (Nat.add_le_add hc hce)
    _ = _ := by simp only [Nat.add_mul, Nat.one_mul]; ac_rfl

private theorem normalized_ne (v r : Nat) (hv : 0 < v) : numerator v r ≠ 3 ^ r := by
  have hq : r + 2 * v = (r + 2 * v - 1) + 1 := by omega
  intro h
  have hmod := congrArg (· % 2) h
  change 2 ^ (r + 2 * v) % 2 = 3 ^ r % 2 at hmod
  rw [hq, Nat.pow_succ, Nat.mul_mod_left, Nat.pow_mod, show 3 % 2 = 1 by decide,
    Nat.one_pow] at hmod
  omega

private theorem approximate (M d : Nat) (hM : 0 < M) (hd : 0 < d) :
    ∃ h r : Nat, 8 ≤ h ∧
      let v := h * d
      numerator v r ≠ 3 ^ r ∧
      M * numerator v r < (M + 1) * 3 ^ r ∧
      M * 3 ^ r < (M + 1) * numerator v r := by
  classical
  let v (k : Nat) := (8 * k) * d
  let r (k : Nat) := Classical.choose (normalized (v k))
  let a (k : Nat) := numerator (v k) (r k)
  let b (k : Nat) := 3 ^ r k
  have hab (k : Nat) : b k ≤ a k ∧ 2 * a k < 3 * b k :=
    Classical.choose_spec (normalized (v k))
  have hb (k : Nat) : 0 < b k := threePos _
  let f (k : Nat) := M * a k / b k
  have hf (k : Nat) : f k < 2 * M := by
    apply (Nat.div_lt_iff_lt_mul (hb k)).mpr
    have hlt : a k < 2 * b k := by have := (hab k).2; omega
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      Nat.mul_lt_mul_of_pos_left hlt hM
  obtain ⟨j, k, hjk, _, hh⟩ := collision (2 * M) f hf
  let h := 8 * (k - j)
  let s := r k - r j
  have hh8 : 8 ≤ h := by omega
  have hv : v k = v j + h * d := by
    change (8 * k) * d = (8 * j) * d + h * d
    rw [← Nat.add_mul]
    congr 1
    omega
  have hvs : v j ≤ v k := by omega
  have hrs : r j ≤ r k := normalized_mono hvs (hab j).1 (hab k).2
  have hr : r k = r j + s := by omega
  have ha : a k = a j * numerator (h * d) s := by
    change numerator (v k) (r k) = _
    rw [hv, hr, numAdd]
  have hb' : b k = b j * 3 ^ s := by
    change 3 ^ r k = _
    rw [hr, Nat.pow_add]
  have hclose1 := binClose M (a k) (b k) (a j) (b j) (hb k) (hb j) (hab j).1 hh.symm
  have hclose2 := binClose M (a j) (b j) (a k) (b k) (hb j) (hb k) (hab k).1 hh
  rw [ha, hb'] at hclose1 hclose2
  have hc1 : (a j * b j) * (M * numerator (h * d) s) <
      (a j * b j) * ((M + 1) * 3 ^ s) := by
    calc
      _ = M * ((a j * numerator (h * d) s) * b j) := by ac_rfl
      _ < (M + 1) * (a j * (b j * 3 ^ s)) := hclose1
      _ = _ := by ac_rfl
  have hc2 : (a j * b j) * (M * 3 ^ s) <
      (a j * b j) * ((M + 1) * numerator (h * d) s) := by
    calc
      _ = M * (a j * (b j * 3 ^ s)) := by ac_rfl
      _ < (M + 1) * ((a j * numerator (h * d) s) * b j) := hclose2
      _ = _ := by ac_rfl
  exact ⟨h, s, hh8, normalized_ne _ _ (Nat.mul_pos (by omega) hd),
    Nat.lt_of_mul_lt_mul_left hc1, Nat.lt_of_mul_lt_mul_left hc2⟩


-- A strict integer gap grows at least linearly after dividing out the smaller power.
private theorem powerGap {a b : Nat} (hab : a < b) (n : Nat) :
    (a + n) * a ^ n ≤ a * b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : (a + (n + 1)) * a ≤ (a + n) * b := calc
      _ = (a + n) * a + a := by rw [← Nat.add_assoc, Nat.add_mul, Nat.one_mul]
      _ ≤ (a + n) * a + (a + n) := by omega
      _ = (a + n) * (a + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    calc
      _ = ((a + (n + 1)) * a) * a ^ n := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ ((a + n) * b) * a ^ n := Nat.mul_le_mul_right _ hstep
      _ = ((a + n) * a ^ n) * b := by ac_rfl
      _ ≤ (a * b ^ n) * b := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.pow_succ, Nat.mul_assoc]

private theorem numMul (v r n : Nat) :
    numerator (v * n) (r * n) = (numerator v r) ^ n := by
  unfold numerator
  rw [← Nat.pow_mul]
  congr 1
  grind


/-- Turn either close ratio into a close ratio strictly below one. -/
private theorem orientBelow (M d h r : Nat) (hh : 8 ≤ h)
    (hM : 2 ≤ M)
    (hne : numerator (h * d) r ≠ 3 ^ r)
    (hup : M * numerator (h * d) r < (M + 1) * 3 ^ r)
    (hdown : M * 3 ^ r < (M + 1) * numerator (h * d) r) :
    ∃ h' r' : Nat, 8 ≤ h' ∧ numerator (h' * d) r' < 3 ^ r' ∧
      M * 3 ^ r' < (M + 1) * numerator (h' * d) r' := by
  let a := numerator (h * d) r
  let b := 3 ^ r
  by_cases hab : b < a
  · have hb : 0 < b := threePos _
    let P (n : Nat) := 3 * b ^ n ≤ 2 * a ^ n
    have hP0 : ¬ P 0 := by simp [P]
    have hP1 : ¬ P 1 := by
      intro hp
      have hp' : 3 * b ≤ 2 * a := by simpa [P] using hp
      have hMul := Nat.mul_le_mul_left M hp'
      have hUp := Nat.mul_lt_mul_of_pos_left hup (show 0 < 2 by decide)
      change 2 * (M * a) < 2 * ((M + 1) * b) at hUp
      have hMb : 2 * b ≤ M * b := Nat.mul_le_mul_right b hM
      have hm : 2 * ((M + 1) * b) ≤ M * (3 * b) := by
        calc
          _ = 2 * (M * b) + 2 * b := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
          _ ≤ 3 * (M * b) := by omega
          _ = _ := by ac_rfl
      rw [show M * (2 * a) = 2 * (M * a) by ac_rfl] at hMul
      omega
    have hEnd : P b := by
      have hg := powerGap hab b
      have h2 : b * (2 * b ^ b) ≤ b * a ^ b := by
        simpa only [Nat.two_mul, Nat.mul_add, Nat.add_mul] using hg
      have hn := Nat.le_of_mul_le_mul_left h2 hb
      change 3 * b ^ b ≤ 2 * a ^ b
      omega
    obtain ⟨n, hn, hns⟩ := boundary (P := P) hP0 b hEnd
    have hn0 : 0 < n := by
      by_cases hn0 : n = 0
      · rw [hn0] at hns
        exact False.elim (hP1 hns)
      · omega
    let h' := h * n
    let r' := r * n + 1
    have hhe : h' * d = (h * d) * n := by dsimp [h']; ac_rfl
    have hnum : numerator (h' * d) r' = 2 * a ^ n := by
      change numerator (h' * d) (r * n + 1) = _
      rw [numSucc, hhe, numMul]
    have hden : 3 ^ r' = 3 * b ^ n := by
      dsimp [r', b]
      rw [Nat.pow_succ, Nat.pow_mul, Nat.mul_comm]
    have hPos : 2 * a ^ n < 3 * b ^ n := Nat.lt_of_not_ge hn
    have hCross : 3 * (b ^ n * b) ≤ 2 * (a ^ n * a) := by
      simpa only [P, Nat.pow_succ] using hns
    have hClose : M * (3 * b ^ n) < (M + 1) * (2 * a ^ n) := by
      apply Nat.lt_of_mul_lt_mul_left (a := b)
      calc
        _ = M * (3 * (b ^ n * b)) := by ac_rfl
        _ ≤ M * (2 * (a ^ n * a)) := Nat.mul_le_mul_left _ hCross
        _ = (2 * a ^ n) * (M * a) := by ac_rfl
        _ < (2 * a ^ n) * ((M + 1) * b) :=
          Nat.mul_lt_mul_of_pos_left hup (Nat.mul_pos (by decide)
            (Nat.pow_pos (numPos _ _)))
        _ = _ := by ac_rfl
    have hh' : 8 ≤ h' := calc
      _ ≤ h := hh
      _ = h * 1 := by simp
      _ ≤ h' := Nat.mul_le_mul_left h hn0
    exact ⟨h', r', hh', by rwa [hnum, hden], by rwa [hnum, hden]⟩
  · exact ⟨h, r, hh, by omega, hdown⟩

/-- A positive multiple of the stride gives the required upper approach to the slope. -/
theorem slopeGapsAbove (i d : Nat) (hi : 10 ≤ i) (hd : 0 < d) :
    ∃ h r : Nat, 0 < h ∧ 6 ≤ r ∧
      let v := h * d
      2 ^ (r + v) < 3 ^ r ∧
      0 < 3 ^ r * 2 ^ (i + 1) - 2 ^ (r + v) * 2 ^ (i + v + 1) ∧
      3 ^ r * 2 ^ (i + 1) - 2 ^ (r + v) * 2 ^ (i + v + 1) <
        3 ^ r - 2 ^ (r + v) := by
  let halfWindow := 2 ^ (i + 1)
  let M := 4 * halfWindow
  have hW : 4 ≤ halfWindow := calc
    _ = 2 ^ 2 := by decide
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hM : 2 ≤ M := by dsimp [M]; omega
  obtain ⟨h, r, hh, hne, hup, hdown⟩ := approximate M d (by omega) hd
  obtain ⟨h', r', hh', hn, hclose⟩ := orientBelow M d h r hh hM hne hup hdown
  let v := h' * d
  let A := 3 ^ r'
  let P := numerator v r'
  let Q := 2 ^ (r' + v)
  have hv : 8 ≤ v := calc
    _ ≤ h' := hh'
    _ = h' * 1 := by simp
    _ ≤ _ := Nat.mul_le_mul_left _ hd
  have hr' : 6 ≤ r' := by
    apply Nat.le_of_not_gt
    intro hr
    have h3 : A ≤ 3 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ 8 ≤ P := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show (3 : Nat) ^ 5 = 243 by decide] at h3
    rw [show (2 : Nat) ^ 8 = 256 by decide] at h2
    change P < A at hn
    omega
  have hP : P = Q * 2 ^ v := by
    dsimp [P, Q, numerator]
    rw [← Nat.pow_add]
    congr 1
    omega
  have hQ4 : 4 * Q ≤ P := by
    have h4 : 4 ≤ 2 ^ v := calc
      _ = 2 ^ 2 := by decide
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    rw [hP, Nat.mul_comm 4 Q]
    exact Nat.mul_le_mul_left _ h4
  let e := halfWindow * (A - P)
  have hAP : P < A := hn
  have hsmall : 4 * e < P := by
    change M * A < (M + 1) * P at hclose
    rw [Nat.add_mul, Nat.one_mul] at hclose
    have heM : 4 * e = M * (A - P) := by dsimp [e, M]; ac_rfl
    have hsum : M * (A - P) + M * P = M * A := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hAP)]
    omega
  have hpos : 0 < e := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have hGap : e < A - Q := by omega
  have hQ : Q < A := by omega
  have hmul : Q * 2 ^ (i + v + 1) = halfWindow * P := by
    rw [show i + v + 1 = i + 1 + v by omega, Nat.pow_add, hP]
    dsimp [halfWindow]
    ac_rfl
  have he : A * 2 ^ (i + 1) - Q * 2 ^ (i + v + 1) = e := by
    change A * halfWindow - Q * 2 ^ (i + v + 1) = e
    rw [hmul, Nat.mul_comm A halfWindow, ← Nat.mul_sub_left_distrib]
  refine ⟨h', r', by omega, hr', hQ, ?_, ?_⟩
  · change 0 < A * 2 ^ (i + 1) - Q * 2 ^ (i + v + 1)
    rwa [he]
  · change A * 2 ^ (i + 1) - Q * 2 ^ (i + v + 1) < A - Q
    rwa [he]

#print axioms slopeGapsAbove

end SolTPumpSlopes
