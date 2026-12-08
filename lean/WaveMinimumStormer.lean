/- A reduction of Verger-Gaugry's Conjecture 3.2 (2026) to the classical
Størmer finiteness theorem. Størmer's theorem is an explicit hypothesis.
The consecutive-pair proof previously appeared in Lyapunov Weaver,
rStation Paper 138, v1 (2026-11-13), following Corollary 6. -/
namespace WaveMinimumStormer

def T (n : Nat) := if n%2=0 then n/2 else (3*n+1)/2

/-- For M>0, all prime factors of n divide M exactly when n divides a power of M. -/
def Smooth (M n : Nat) := ∃ k : Nat, n ∣ M^k

/-- The uniform-in-value bound form of Størmer's theorem for one fixed support. -/
def Stormer :=
  ∀ M : Nat, 0<M → ∃ B, ∀ t : Nat, 0<t → Smooth M t → Smooth M (t+1) → t≤B

theorem neighbors {M n : Nat} (h3 : 3 ∣ M) (ho : n%2=1) (hs : Smooth M (n+1)) :
    Smooth M (T n+1) := by
  obtain ⟨k,hk⟩ := hs
  have E : 2*(T n+1)=3*(n+1) := by unfold T; split <;> omega
  have dv : T n+1 ∣ 3*(n+1) := ⟨2,by omega⟩
  refine ⟨k+1,Nat.dvd_trans dv ?_⟩
  rw [Nat.pow_succ,Nat.mul_comm (M^k) M]
  exact Nat.mul_dvd_mul h3 hk

/-- Only finitely many positive odd candidates can have their n+1 and first
shortcut successor both supported by one fixed integer containing prime 3. -/
theorem finite_wave_candidates (h : Stormer) (M : Nat) (hM : 0<M) (h3 : 3 ∣ M) :
    ∃ B, ∀ n : Nat, n%2=1 → Smooth M (n+1) → Smooth M (T n) → n≤B := by
  obtain ⟨B,hB⟩ := h M hM
  refine ⟨B,?_⟩
  intro n odd h₁ h₂
  have greater : n ≤ T n := by unfold T; split <;> omega
  exact Nat.le_trans greater (hB _ (by omega) h₂ (neighbors h3 odd h₁))

/-- Theorem 1.2(ii) of the cited paper supplies infinitely many wave minima
on a divergent orbit. A deterministic divergent orbit cannot repeat a state,
so their values are unbounded. Here that premise and Størmer are explicit. -/
theorem no_finite_wave_support (h : Stormer) (wave : Nat → Nat)
    (odd : ∀ i, wave i%2=1) (unbounded : ∀ B, ∃ i, B<wave i) :
    ¬ ∃ M, 0<M ∧ 3 ∣ M ∧ ∀ i, Smooth M (wave i+1) ∧ Smooth M (T (wave i)) := by
  rintro ⟨M,hM,h3,all⟩
  obtain ⟨B,hB⟩ := finite_wave_candidates h M hM h3
  obtain ⟨i,hi⟩ := unbounded B
  exact Nat.not_lt_of_ge (hB _ (odd i) (all i).1 (all i).2) hi

#print axioms no_finite_wave_support
end WaveMinimumStormer
