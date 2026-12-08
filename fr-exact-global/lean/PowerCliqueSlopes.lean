import PowerCliqueWindow
import Std

namespace PowerCliqueSlopes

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

/-- Turn a close ratio below one into a close ratio above one. -/
private theorem orient (M d h r : Nat) (hh : 8 ≤ h)
    (hM : 2 ≤ M)
    (hne : numerator (h * d) r ≠ 3 ^ r)
    (hup : M * numerator (h * d) r < (M + 1) * 3 ^ r)
    (hdown : M * 3 ^ r < (M + 1) * numerator (h * d) r) :
    ∃ h' r' : Nat, 8 ≤ h' ∧ 3 ^ r' < numerator (h' * d) r' ∧
      M * numerator (h' * d) r' < (M + 1) * 3 ^ r' := by
  let a := numerator (h * d) r
  let b := 3 ^ r
  by_cases hab : a < b
  · have ha : 0 < a := numPos _ _
    have hr : 0 < r := by
      by_cases h0 : r = 0
      · have hb : b = 1 := by simp [b, h0]
        omega
      · omega
    let P (n : Nat) := 3 * a ^ n ≤ 2 * b ^ n
    have hP0 : ¬ P 0 := by simp [P]
    have hP1 : ¬ P 1 := by
      intro hp
      have hp' : 3 * a ≤ 2 * b := by simpa [P] using hp
      have hMul := Nat.mul_le_mul_left M hp'
      have hDown := Nat.mul_lt_mul_of_pos_left hdown (show 0 < 2 by decide)
      change 2 * (M * b) < 2 * ((M + 1) * a) at hDown
      have hMa : 2 * a ≤ M * a := Nat.mul_le_mul_right a hM
      have hm : 2 * ((M + 1) * a) ≤ M * (3 * a) := by
        calc
          _ = 2 * (M * a) + 2 * a := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
          _ ≤ 3 * (M * a) := by omega
          _ = _ := by ac_rfl
      rw [show M * (2 * b) = 2 * (M * b) by ac_rfl] at hMul
      omega
    have hEnd : P a := by
      have hg := powerGap hab a
      have h2 : a * (2 * a ^ a) ≤ a * b ^ a := by
        simpa only [Nat.two_mul, Nat.mul_add, Nat.add_mul] using hg
      have hn := Nat.le_of_mul_le_mul_left h2 ha
      change 3 * a ^ a ≤ 2 * b ^ a
      omega
    obtain ⟨n, hn, hns⟩ := boundary (P := P) hP0 a hEnd
    have hn0 : 0 < n := by
      by_cases hn0 : n = 0
      · rw [hn0] at hns
        exact False.elim (hP1 hns)
      · omega
    let h' := h * n
    let r' := r * n - 1
    have hre : r * n = r' + 1 := by
      have := Nat.mul_pos hr hn0
      omega
    have hhe : h' * d = (h * d) * n := by dsimp [h']; ac_rfl
    have hnum : a ^ n = 2 * numerator (h' * d) r' := by
      rw [← numMul, ← hhe, hre, numSucc]
    have hden : b ^ n = 3 * 3 ^ r' := by
      dsimp [b]
      rw [← Nat.pow_mul, hre, Nat.pow_succ, Nat.mul_comm]
    have hPos : 2 * b ^ n < 3 * a ^ n := Nat.lt_of_not_ge hn
    have hCross : 3 * (a ^ n * a) ≤ 2 * (b ^ n * b) := by
      simpa only [P, Nat.pow_succ] using hns
    have hClose : M * (3 * a ^ n) < (M + 1) * (2 * b ^ n) := by
      apply Nat.lt_of_mul_lt_mul_left (a := a)
      calc
        _ = M * (3 * (a ^ n * a)) := by ac_rfl
        _ ≤ M * (2 * (b ^ n * b)) := Nat.mul_le_mul_left _ hCross
        _ = (2 * b ^ n) * (M * b) := by ac_rfl
        _ < (2 * b ^ n) * ((M + 1) * a) :=
          Nat.mul_lt_mul_of_pos_left hdown (Nat.mul_pos (by decide)
            (Nat.pow_pos (threePos r)))
        _ = _ := by ac_rfl
    rw [hnum, hden] at hPos hClose
    have hPos' : 6 * 3 ^ r' < 6 * numerator (h' * d) r' := by
      simpa only [← Nat.mul_assoc] using hPos
    have hClose' : 6 * (M * numerator (h' * d) r') <
        6 * ((M + 1) * 3 ^ r') := by
      calc
        _ = M * (3 * (2 * numerator (h' * d) r')) := by
          rw [show (6 : Nat) = 3 * 2 by decide]
          ac_rfl
        _ < (M + 1) * (2 * (3 * 3 ^ r')) := hClose
        _ = _ := by
          rw [show (6 : Nat) = 2 * 3 by decide]
          ac_rfl
    have hh' : 8 ≤ h' := calc
      _ ≤ h := hh
      _ = h * 1 := by simp
      _ ≤ h' := Nat.mul_le_mul_left h hn0
    exact ⟨h', r', hh', Nat.lt_of_mul_lt_mul_left hPos',
      Nat.lt_of_mul_lt_mul_left hClose'⟩
  · exact ⟨h, r, hh, by omega, hup⟩


/-- The arithmetic window used to select a positive multiple of the stride. -/
theorem slopeGaps (i d : Nat) (_hi : 10 ≤ i) (hd : 0 < d) :
    ∃ h r : Nat, 0 < h ∧ 6 ≤ r ∧
      let v := h * d
      let e := 2 ^ (r + v) * 2 ^ (i + v) - 3 ^ r * 2 ^ i
      2 ^ (r + v) < 3 ^ r ∧ 0 < e ∧ e < 3 ^ r - 2 ^ (r + v) := by
  let M := 2 ^ (i + 2)
  have hM : 2 ≤ M := calc
    _ ≤ 2 ^ 2 := by decide
    _ ≤ M := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨h, r, h8, hne, hup, hdown⟩ := approximate M d (by omega) hd
  obtain ⟨h', r', h8', hlt, hclose⟩ := orient M d h r h8 hM hne hup hdown
  have hv : 2 ≤ h' * d := calc
    _ ≤ h' := by omega
    _ = h' * 1 := by simp
    _ ≤ h' * d := Nat.mul_le_mul_left h' hd
  obtain ⟨hr, hgap, hepos, helt⟩ :=
    PowerCliqueWindow.approximationWindow i (h' * d) r' hv hlt hclose
  exact ⟨h', r', by omega, hr, hgap, hepos, helt⟩

end PowerCliqueSlopes
