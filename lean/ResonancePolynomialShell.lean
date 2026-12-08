/- Exact valuations of integer polynomials on positive-depth 2-adic shells
about -1. Coefficients are listed in increasing powers of the variable n+1. -/
namespace ResonancePolynomialShell

/-- An exact finite 2-adic valuation, including negative integers. -/
def HasOrder (z : Int) (k : Nat) : Prop :=
  ∃ u : Int, u % 2 = 1 ∧ z = 2^k * u

theorem mul_order {x y : Int} {i j : Nat} (hx : HasOrder x i) (hy : HasOrder y j) :
    HasOrder (x*y) (i+j) := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  exact ⟨u*v, by rw [Int.mul_emod,hu,hv]; decide, by
    rw [Int.pow_add]; ac_rfl⟩

private theorem finite_order (z : Int) (hz : z ≠ 0) : ∃ t, HasOrder z t := by
  have aux (b : Nat) : ∀ a : Int, a.natAbs=b → a≠0 → ∃ t, HasOrder a t := by
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro a hb ha
      by_cases he : a%2=0
      · have hb' : (a/2).natAbs < b := by omega
        have hne : a/2≠0 := by omega
        obtain ⟨s,u,hu,hs⟩ := ih _ hb' _ rfl hne
        refine ⟨s+1,u,hu,?_⟩
        calc
          a = 2*(a/2) := by omega
          _ = 2*(2^s*u) := by rw [hs]
          _ = 2^(s+1)*u := by rw [Int.pow_succ]; ac_rfl
      · exact ⟨0,a,by omega,by simp⟩
  exact aux z.natAbs z rfl hz

/-- Adding a multiple of a more highly divisible argument preserves the exact order. -/
theorem stable {a z : Int} {t h : Nat} (ha : HasOrder a t)
    (hz : HasOrder z h) (hh : t<h) (b : Int) : HasOrder (a+z*b) t := by
  obtain ⟨u,hu,rfl⟩ := ha
  obtain ⟨v,_,rfl⟩ := hz
  obtain ⟨j,hj⟩ : ∃ j, h=t+1+j := ⟨h-(t+1),by omega⟩
  subst h
  refine ⟨u+2*(2^j*v*b),by omega,?_⟩
  rw [Int.pow_add,Int.pow_succ,Int.mul_add]
  ac_rfl

def eval : List Int → Int → Int
  | [], _ => 0
  | a::cs, z => a + z*eval cs z

/-- On every sufficiently deep shell, the order is affine in the shell depth.
The other branch consists exactly of zero polynomials. -/
theorem shell (cs : List Int) :
    (∀ z, eval cs z=0) ∨ ∃ e t H : Nat, ∀ h, H≤h → ∀ z, HasOrder z h →
       HasOrder (eval cs z) (e*h+t) := by
  induction cs with
  | nil => exact Or.inl (fun _ => rfl)
  | cons a cs ih =>
    by_cases ha : a=0
    · subst a
      rcases ih with h | ⟨e,t,H,h⟩
      · exact Or.inl (fun z => by simp [eval,h])
      · refine Or.inr ⟨e+1,t,H,?_⟩
        intro k hk z hz
        have hprod := mul_order hz (h k hk z hz)
        simpa only [eval,Int.zero_add,Nat.add_mul,Nat.one_mul,Nat.add_assoc,
          Nat.add_comm,Nat.add_left_comm] using hprod
    · obtain ⟨t,ht⟩ := finite_order a ha
      refine Or.inr ⟨0,t,t+1,?_⟩
      intro k hk z hz
      simpa only [eval,Nat.zero_mul,Nat.zero_add] using stable ht hz (by omega) (eval cs z)

/-- A finite collection shares one threshold. Equal-depth evaluations are
simultaneously zero, or have the same finite valuation for each polynomial. -/
theorem finite_shell (fs : List (List Int)) :
    ∃ H, ∀ h, H≤h → ∀ x y, HasOrder x h → HasOrder y h →
      ∀ cs ∈ fs, (eval cs x=0 ∧ eval cs y=0) ∨
      ∃ k, HasOrder (eval cs x) k ∧ HasOrder (eval cs y) k := by
  induction fs with
  | nil => exact ⟨0, by simp⟩
  | cons f fs ih =>
    obtain ⟨H,rest⟩ := ih
    rcases shell f with zero | ⟨e,t,Hf,r⟩
    · refine ⟨H,?_⟩
      intro h hh x y hx hy cs hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Or.inl ⟨zero _,zero _⟩
      · exact rest h hh x y hx hy cs hc
    · refine ⟨max H Hf,?_⟩
      intro h hh x y hx hy cs hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Or.inr ⟨_, r h (by omega) x hx,r h (by omega) y hy⟩
      · exact rest h (by omega) x y hx hy cs hc

#print axioms finite_shell
end ResonancePolynomialShell
