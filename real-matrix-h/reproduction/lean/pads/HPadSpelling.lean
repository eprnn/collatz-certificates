import HPadWords

/-! Arithmetic of fixed-width binary and ternary spellings. -/

namespace CollatzH.Pad

@[simp] theorem bitsOf_length (width x : Nat) : (bitsOf width x).length = width := by
  induction width generalizing x with
  | zero => rfl
  | succ width ih => simp only [bitsOf, List.length_cons, ih]

@[simp] theorem tritsOf_length (width x : Nat) : (tritsOf width x).length = width := by
  induction width generalizing x with
  | zero => rfl
  | succ width ih => simp only [tritsOf, List.length_cons, ih]

theorem offsetBits_bitsOf (width x : Nat) (hx : x < 2 ^ width) :
    offsetBits (bitsOf width x) = x := by
  induction width generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simpa [bitsOf, offsetBits] using this.symm
  | succ width ih =>
    have hpos : 0 < 2 ^ width := Nat.pow_pos (by decide)
    have hdiv : x / 2 ^ width < 2 :=
      (Nat.div_lt_iff_lt_mul hpos).2 (by simpa only [Nat.pow_succ'] using hx)
    have hdigit : bitValue (decide (x / 2 ^ width = 1)) = x / 2 ^ width := by
      by_cases h : x / 2 ^ width = 1
      · simp [bitValue, h]
      · have : x / 2 ^ width = 0 :=
          Nat.lt_one_iff.mp (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hdiv) h)
        simp [bitValue, this]
    simpa only [bitsOf, offsetBits, bitsOf_length, ih _ (Nat.mod_lt _ hpos), hdigit]
      using Nat.div_add_mod' x (2 ^ width)

theorem offsetTrits_tritsOf (width x : Nat) (hx : x < 3 ^ width) :
    offsetTrits (tritsOf width x) = x := by
  induction width generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simpa [tritsOf, offsetTrits] using this.symm
  | succ width ih =>
    have hpos : 0 < 3 ^ width := Nat.pow_pos (by decide)
    have hdiv : x / 3 ^ width < 3 :=
      (Nat.div_lt_iff_lt_mul hpos).2 (by simpa only [Nat.pow_succ'] using hx)
    simpa only [tritsOf, offsetTrits, tritsOf_length, Fin.val_mk,
      Nat.mod_eq_of_lt hdiv, ih _ (Nat.mod_lt _ hpos)]
      using Nat.div_add_mod' x (3 ^ width)

private theorem digitOffset_lt {digit radix tail place : Nat}
    (hdigit : digit < radix) (htail : tail < place) :
    digit * place + tail < radix * place :=
  calc
    digit * place + tail < digit * place + place := Nat.add_lt_add_left htail _
    _ = (digit + 1) * place := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ radix * place := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hdigit)

theorem offsetBits_lt (bs : List Bool) : offsetBits bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    have hdigit : bitValue b < 2 := by cases b <;> decide
    simpa only [offsetBits, List.length_cons, Nat.pow_succ'] using digitOffset_lt hdigit ih

theorem offsetTrits_lt (ds : List (Fin 3)) : offsetTrits ds < 3 ^ ds.length := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    simpa only [offsetTrits, List.length_cons, Nat.pow_succ'] using digitOffset_lt d.isLt ih

theorem offsetBits_append (xs ys : List Bool) :
    offsetBits (xs ++ ys) = offsetBits xs * 2 ^ ys.length + offsetBits ys := by
  induction xs with
  | nil => simp [offsetBits]
  | cons b xs ih =>
    simp only [List.cons_append, List.length_append, offsetBits, Nat.pow_add, ih,
      Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem offsetTrits_append (xs ys : List (Fin 3)) :
    offsetTrits (xs ++ ys) = offsetTrits xs * 3 ^ ys.length + offsetTrits ys := by
  induction xs with
  | nil => simp [offsetTrits]
  | cons d xs ih =>
    simp only [List.cons_append, List.length_append, offsetTrits, Nat.pow_add, ih,
      Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

private theorem splitOffset {place x y a b : Nat}
    (ha : a < place) (hb : b < place) (h : x * place + a = y * place + b) :
    x = y ∧ a = b := by
  have hp := Nat.zero_lt_of_lt ha
  have hdiv := congrArg (· / place) h
  have hmod := congrArg (· % place) h
  rw [Nat.mul_comm x place, Nat.mul_comm y place, Nat.mul_add_div hp,
    Nat.mul_add_div hp, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb,
    Nat.add_zero, Nat.add_zero] at hdiv
  rw [Nat.mul_add_mod_of_lt ha, Nat.mul_add_mod_of_lt hb] at hmod
  exact ⟨hdiv, hmod⟩

theorem offsetTrits_injective_of_length {xs ys : List (Fin 3)}
    (hlen : xs.length = ys.length) (hoff : offsetTrits xs = offsetTrits ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' := Nat.succ.inj hlen
      simp only [offsetTrits, hlen'] at hoff
      have ⟨hdigit, htail⟩ :=
        splitOffset (by simpa only [hlen'] using offsetTrits_lt xs) (offsetTrits_lt ys) hoff
      rw [Fin.ext hdigit, ih hlen' htail]

theorem offsetBits_injective_of_length {xs ys : List Bool}
    (hlen : xs.length = ys.length) (hoff : offsetBits xs = offsetBits ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' := Nat.succ.inj hlen
      simp only [offsetBits, hlen'] at hoff
      have ⟨hdigit, htail⟩ :=
        splitOffset (by simpa only [hlen'] using offsetBits_lt xs) (offsetBits_lt ys) hoff
      have hbit : x = y := by cases x <;> cases y <;> simp_all [bitValue]
      rw [hbit, ih hlen' htail]

@[simp] theorem repeatWord_length {α : Type} (n : Nat) (w : List α) :
    (repeatWord n w).length = n * w.length := by
  induction n with
  | zero => simp [repeatWord]
  | succ n ih =>
    simp only [repeatWord, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

@[simp] theorem repeatWord_map {α β : Type} (f : α → β) (n : Nat) (w : List α) :
    (repeatWord n w).map f = repeatWord n (w.map f) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [repeatWord, List.map_append, ih]

end CollatzH.Pad
