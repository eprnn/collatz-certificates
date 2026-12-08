import ResonancePolynomialShell

namespace ResonanceSignedSwitch
open ResonancePolynomialShell

private theorem finite (x : Int) (hx : x ≠ 0) : ∃ k, HasOrder x k := by
  rcases shell [x] with hz | ⟨e,t,H,f⟩
  · have := hz 0; simp [eval] at this; contradiction
  · have h : HasOrder ((2:Int)^H) H := ⟨1,by decide,by simp⟩
    exact ⟨_,by simpa [eval] using f H (Nat.le_refl _) _ h⟩

private theorem nonzero {x : Int} {u} (h : HasOrder x u) : x ≠ 0 := by
  obtain ⟨v,hv,rfl⟩ := h
  exact Int.mul_ne_zero (Int.ne_of_gt (Int.pow_pos (by decide))) (by omega)

private theorem incompatible {x : Int} {u s : Nat} (h : HasOrder x u)
    (g : HasOrder x s) (lt : u < s) : False := by
  obtain ⟨v,hv,hv'⟩ := h
  obtain ⟨w,_,hw'⟩ := g
  let d := s-(u+1)
  have he : s = u+(d+1) := by dsimp [d]; omega
  rw [he,Int.pow_add,Int.mul_assoc] at hw'
  have hvw := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Int.pow_pos (by decide : (0:Int)<2)))
    (hv'.symm.trans hw')
  rw [Int.pow_succ,Int.mul_comm _ 2,Int.mul_assoc] at hvw
  omega

theorem unique {x : Int} {u s} (h : HasOrder x u) (g : HasOrder x s) : u = s := by
  by_cases hu : u < s
  · exact False.elim (incompatible h g hu)
  by_cases hs : s < u
  · exact False.elim (incompatible g h hs)
  omega

private theorem odd_mul {x y : Int} {t} (hx : x%2=1) (hy : HasOrder y t) :
    HasOrder (x*y) t := by
  have h : HasOrder x 0 := ⟨x,hx,by simp⟩
  simpa only [Nat.zero_add] using mul_order h hy

private theorem odd_cancel {x y : Int} {t} (hx : x%2=1) (h : HasOrder (x*y) t) :
    HasOrder y t := by
  have hne : y ≠ 0 := by intro he; rw [he,Int.mul_zero] at h; exact nonzero h rfl
  obtain ⟨s,hs⟩ := finite _ hne
  rw [← unique (odd_mul hx hs) h]
  exact hs

def Outcome (z : Int) (r s : Nat) : Prop :=
  (r < s → HasOrder z r) ∧ (s < r → HasOrder z s) ∧
  (r = s → z = 0 ∨ ∃ h, s < h ∧ HasOrder z h)

theorem signed_sum {x y : Int} {r s : Nat} (hx : HasOrder x r) (hy : HasOrder y s) :
    Outcome (x+y) r s := by
  refine ⟨fun h => ?_,fun h => ?_,?_⟩
  · simpa only [Int.mul_one] using stable hx hy h 1
  · simpa only [Int.mul_one,Int.add_comm y x] using stable hy hx h 1
  · rintro rfl
    obtain ⟨v,hv,rfl⟩ := hx
    obtain ⟨w,hw,rfl⟩ := hy
    rw [← Int.mul_add]
    by_cases hz : v+w=0
    · exact Or.inl (by rw [hz,Int.mul_zero])
    · let d := (v+w)/2
      have hd : v+w=2*d := by dsimp [d]; omega
      obtain ⟨k,t,ht,hk⟩ := finite d (by omega)
      refine Or.inr ⟨r+(k+1),by omega,t,ht,?_⟩
      rw [hd,hk,Int.pow_add,Int.pow_succ]
      ac_rfl

/-- Cleared signed identity, with source order u and offset order s.
Dividing by the power of two reduces the source order to u-k. -/
theorem cleared_switch {D E A src dst delta : Int} {k u s : Nat}
    (hD : D%2=1) (hE : E%2=1) (hA : A%2=1) (hk : k≤u)
    (hs : HasOrder src u) (hc : HasOrder delta s)
    (identity : D*2^k*dst = E*A*src + 2^k*delta) : Outcome dst (u-k) s := by
  obtain ⟨v,hv,he⟩ := hs
  have fact : u = k+(u-k) := by omega
  let y := (2:Int)^(u-k)*v
  have hy : HasOrder y (u-k) := ⟨v,hv,rfl⟩
  have hs' : src=2^k*y := by
    calc
      src = 2^u*v := he
      _ = 2^k*(2^(u-k)*v) := by rw [← Int.mul_assoc,← Int.pow_add,← fact]
  have hid : D*dst = E*A*y + delta := by
    apply Int.eq_of_mul_eq_mul_left (a:=(2:Int)^k) (Int.ne_of_gt (Int.pow_pos (by decide)))
    calc
      2^k*(D*dst) = D*2^k*dst := by ac_rfl
      _ = E*A*src+2^k*delta := identity
      _ = 2^k*(E*A*y+delta) := by rw [hs',Int.mul_add]; ac_rfl
  have hm : (E*A)%2=1 := by rw [Int.mul_emod,hE,hA]; decide
  obtain ⟨lo,hi,eq⟩ := signed_sum (odd_mul hm hy) hc
  rw [← hid] at lo hi eq
  refine ⟨fun h => odd_cancel hD (lo h),fun h => odd_cancel hD (hi h),?_⟩
  intro h
  rcases eq h with h | ⟨j,hj,h⟩
  · left
    by_cases he : dst=0
    · exact he
    · exact False.elim ((Int.mul_ne_zero (by omega : D ≠ 0) he) h)
  · exact Or.inr ⟨j,hj,odd_cancel hD h⟩

private theorem same_center {A src dst : Int} {k u : Nat} (ha : A%2=1)
    (source : HasOrder src u) (step : (2:Int)^k*dst=A*src) :
    k ≤ u ∧ HasOrder dst (u-k) := by
  have hr := odd_mul ha source
  have hd : dst ≠ 0 := by
    intro he
    rw [he,Int.mul_zero] at step
    exact nonzero hr step.symm
  obtain ⟨j,hj⟩ := finite _ hd
  have powOrd : HasOrder ((2:Int)^k) k := ⟨1,by decide,by simp⟩
  have total := mul_order powOrd hj
  rw [step] at total
  have eq := unique total hr
  exact ⟨by omega,by simpa only [show u-k=j by omega] using hj⟩

private theorem identity {Di Dj A Bi Bj n m : Int} {k : Nat}
    (step : (2:Int)^k*(Di*m+Bi) = A*(Di*n+Bi)) :
    Di*2^k*(Dj*m+Bj) = Dj*A*(Di*n+Bi) + 2^k*(Di*Bj-Dj*Bi) := by
  calc
    Di*2^k*(Dj*m+Bj) =
        Dj*(2^k*(Di*m+Bi)) + 2^k*(Di*Bj-Dj*Bi) := by grind
    _ = Dj*A*(Di*n+Bi) + 2^k*(Di*Bj-Dj*Bi) := by rw [step,Int.mul_assoc Dj A]

/-- The determinant is signed. Both residuals use the convention E_i(n)=D_i*n+B_i. -/
theorem affine_switch {Di Dj A Bi Bj n m : Int} {k u s : Nat}
    (hi : Di%2=1) (hj : Dj%2=1) (ha : A%2=1)
    (source : HasOrder (Di*n+Bi) u) (offset : HasOrder (Di*Bj-Dj*Bi) s)
    (step : (2:Int)^k*(Di*m+Bi) = A*(Di*n+Bi)) :
    Outcome (Dj*m+Bj) (u-k) s := by
  exact cleared_switch hi hj ha (same_center ha source step).1 source offset (identity step)

/-- Coincident centres have zero determinant and no finite offset order.
Here the destination order is exactly the reduced source order. -/
theorem affine_zero_offset {Di Dj A Bi Bj n m : Int} {k u : Nat}
    (hi : Di%2=1) (hj : Dj%2=1) (ha : A%2=1)
    (source : HasOrder (Di*n+Bi) u) (zero : Di*Bj-Dj*Bi=0)
    (step : (2:Int)^k*(Di*m+Bi) = A*(Di*n+Bi)) :
    HasOrder (Dj*m+Bj) (u-k) := by
  have idn := identity (Dj:=Dj) (Bj:=Bj) step
  rw [zero,Int.mul_zero,Int.add_zero] at idn
  have re : (2:Int)^k*(Di*(Dj*m+Bj)) = (Dj*A)*(Di*n+Bi) := by
    rw [← idn]
    ac_rfl
  have hm : (Dj*A)%2=1 := by rw [Int.mul_emod,hj,ha]; decide
  exact odd_cancel hi (same_center hm source re).2

end ResonanceSignedSwitch
