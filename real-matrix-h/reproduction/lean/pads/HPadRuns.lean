import HPadBounds
import HPadSpec
import HPadRewrite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Legal arithmetic histories for the block consisting of one a and q b's.
Translation by 1 turns a guarded b into multiplication by 9/8. -/

namespace CollatzH.Pad

private theorem runs_append {a b : List Branch} {x y z : ℕ}
    (h : Runs a x y) (k : Runs b y z) : Runs (a ++ b) x z := by
  induction h with
  | nil => exact k
  | cons guard _ ih => exact Runs.cons guard (ih k)

private theorem runs_bs {r p s : ℕ} (h : p+1 = 8^r*s) :
    ∃ z, Runs (List.replicate r .b) p z ∧ z+1 = 9^r*s := by
  induction r generalizing p s with
  | zero => exact ⟨p, .nil _, by simpa using h⟩
  | succ r ih =>
    have hp : p+1 = 8*(8^r*s) := by rw [h, pow_succ]; ring
    have hg : Branch.b.guard p := by change p % 8 = 7; omega
    have hd : p/8+1 = 8^r*s := by omega
    have hn : Branch.b.next p + 1 = 8^r*(9*s) := by
      change 9*(p/8)+8+1 = _
      calc
        _ = 9*(p/8+1) := by omega
        _ = _ := by rw [hd]; ring
    obtain ⟨z,hr,hz⟩ := ih hn
    refine ⟨z, ?_, ?_⟩
    · rw [List.replicate_succ]
      exact .cons hg hr
    · rw [hz, pow_succ]; ring

/-- One complete block transfers the factor from binary to ternary and realizes
each of its right-end guards. -/
theorem runs_cycle {q x k : ℕ} (hq : 3 ≤ q)
    (hx : denom q*x + num q = 2^(beta q)*k) :
    ∃ z, Runs (.a :: List.replicate q .b) x z ∧
      denom q*z + num q = 3^(tau q)*k := by
  have ht : 3^tau q = 3*9^q := by
    rw [tau, Nat.pow_add, Nat.pow_mul, Nat.mul_comm]
  have hb : 2^beta q = 4*8^q := by
    rw [beta, Nat.pow_add, Nat.pow_mul, Nat.mul_comm]
  rw [hb] at hx
  have hD := denom_add_pow hq
  rw [ht, hb] at hD
  have hn := num_eq hq
  have h2 : (2 : ℕ).Coprime (denom q) :=
    (denom_coprime_six hq).symm.coprime_dvd_left (by decide)
  have h4 : 4 ∣ x := by
    apply (h2.pow_left 2).dvd_of_dvd_mul_left
    apply (Nat.dvd_add_iff_left (n := num q) (Nat.dvd_mul_right 4 _)).2
    exact ⟨8^q*k, by rw [hx]; ring⟩
  obtain ⟨v,rfl⟩ := h4
  -- With x = 4v, the first branch gives 3v. Its translated value is divisible by 8^q.
  have he : denom q*(3*v+1)+8^q = 8^q*(3*k) := by
    nlinarith only [hx,hD,hn]
  have hcop : (8^q).Coprime (denom q) := (h2.pow_left 3).pow_left q
  have hdvd : 8^q ∣ 3*v+1 := by
    apply hcop.dvd_of_dvd_mul_left
    apply (Nat.dvd_add_iff_left (Nat.dvd_refl (8^q))).2
    exact ⟨3*k, he⟩
  obtain ⟨s,hs⟩ := hdvd
  have hsD : denom q*s+1 = 3*k := by
    apply Nat.mul_left_cancel (n := 8^q) (by positivity)
    rw [hs] at he
    calc
      _ = denom q*(8^q*s)+8^q := by ring
      _ = _ := he
  obtain ⟨z,hr,hz⟩ := runs_bs hs
  refine ⟨z, .cons ?_ ?_, ?_⟩
  · change (4*v)%4 = 0
    omega
  · change Runs _ (3*(4*v/4)) z
    simpa using hr
  · rw [ht]
    have h1 := congrArg (fun t => denom q*t) hz
    have h2' := congrArg (fun t => 9^q*t) hsD
    nlinarith only [h1,h2',hn]

/-- The two affine endpoint identities certify the actual guarded trajectory
through n copies of the block, including all intermediate offsets. -/
theorem runs_cycles {q n x y u : ℕ} (hq : 3 ≤ q)
    (hx : denom q*x + num q = 2^(n*beta q)*u)
    (hy : denom q*y + num q = 3^(n*tau q)*u) :
    Runs (repeatWord n (.a :: List.replicate q .b)) x y := by
  induction n generalizing x y u with
  | zero =>
    simp only [Nat.zero_mul, pow_zero, one_mul] at hx hy
    have hxy : x = y := Nat.mul_left_cancel (by
      have := denom_large (N := 0) hq (Nat.zero_le q)
      omega) (Nat.add_right_cancel (hx.trans hy.symm))
    subst y
    exact .nil _
  | succ n ih =>
    rw [Nat.succ_mul, pow_add] at hx hy
    obtain ⟨z,hxz,hz⟩ := runs_cycle (k := 2^(n*beta q)*u) hq (by
      rw [hx]; ring)
    have hzy := ih (x := z) (y := y) (u := 3^(tau q)*u) (by rw [hz]; ring)
      (by rw [hy]; ring)
    exact runs_append hxz hzy

theorem bitWidth_cycles (n q : ℕ) :
    bitWidth (repeatWord n (cycleHistory q)) = n*beta q := by
  rw [bitWidth_repeatWord]
  exact congrArg (n * ·) (cycleWidthsCounts q).1

theorem tritWidth_cycles (n q : ℕ) :
    tritWidth (repeatWord n (cycleHistory q)) = n*tau q := by
  rw [tritWidth_repeatWord]
  exact congrArg (n * ·) (cycleWidthsCounts q).2.1

theorem count_a_cycles (n q : ℕ) :
    (repeatWord n (cycleHistory q)).count .a = n := by
  rw [count_repeatWord, cycleHistory, (cycleWidthsCounts q).2.2.1, Nat.mul_one]

theorem count_b_cycles (n q : ℕ) :
    (repeatWord n (cycleHistory q)).count .b = n*q := by
  rw [count_repeatWord, cycleHistory, (cycleWidthsCounts q).2.2.2]

end CollatzH.Pad
