import BasinCanonical
import BasinSeed

namespace GapBasin
open GapArithmetic

def increment (s : Joint) : Nat :=
  #[1,1,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0][s]

private theorem atFour : ∀ s : Joint, tally s (4+6) = tally s 4 + increment s := by
  intro s
  rw [tally_seed _ (by decide), tally_seed _ (by decide)]
  exact (by decide +kernel : ∀ s : Joint, seed 10 s = seed 4 s + increment s) s
private theorem stable : ∀ s : Joint,
    increment s = increment (jointEdge s false) + increment (jointEdge s true) := by decide +kernel

theorem tally_stride (k : Nat) (s : Joint) :
    tally s (4+k+6) = tally s (4+k) + increment s := by
  induction k generalizing s with
  | zero => exact atFour s
  | succ k ih =>
    rw [show 4+(k+1)+6 = (4+k+6)+1 by omega]
    change tally (jointEdge s false) (4+k+6) + tally (jointEdge s true) (4+k+6) = _
    rw [ih,ih]
    change _ = (tally (jointEdge s false) (4+k) + tally (jointEdge s true) (4+k)) + increment s
    rw [stable s]
    omega

theorem count_formula (k : Nat) : tally 0 (3+k) = 5+(k+4)/6 := by
  by_cases small : k<6
  · have e : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases e with h|h|h|h|h|h <;> subst k <;> rw [tally_seed _ (by decide)] <;> decide +kernel
  · let j := k-6
    have prev := count_formula j
    have step : tally 0 (3+j+6) = tally 0 (3+j)+1 := by
      by_cases hj : j=0
      · rw [hj, tally_seed _ (by decide), tally_seed _ (by decide)]; decide +kernel
      · have rs := tally_stride (j-1) 0
        rw [show 4+(j-1)=3+j by omega, show increment 0=1 by rfl] at rs
        exact rs
    rw [show 3+k=3+j+6 by dsimp [j]; omega, step, prev]
    dsimp [j]
    omega
termination_by k

def words : Nat → List Gap.Word
  | 0 => [[]]
  | k+1 => (words k).map (false :: ·) ++ (words k).map (true :: ·)

theorem words_spec (k : Nat) (w : Gap.Word) : w ∈ words k ↔ w.length=k := by
  induction k generalizing w with
  | zero => simp [words]
  | succ k ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words,ih]

theorem words_nodup (k : Nat) : (words k).Nodup := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    apply List.nodup_append.mpr
    refine ⟨List.Pairwise.map _ (fun _ _ h e => h (List.cons.inj e).2) ih,
      List.Pairwise.map _ (fun _ _ h e => h (List.cons.inj e).2) ih, ?_⟩
    intro x hx y hy eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact Bool.noConfusion (List.cons.inj eq).1

private theorem run_app (s : Joint) (a b : Gap.Word) :
    jointRun s (a++b) = jointRun (jointRun s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons d a ih => exact ih _

theorem tally_eq (s : Joint) (k : Nat) :
    (words k).countP (fun w => acceptEnd (jointRun s w)) = tally s k := by
  induction k generalizing s with
  | zero =>
    simp only [words,List.countP_cons,List.countP_nil,jointRun,tally]
    exact (by decide : ∀ b : Bool, (0 + if b then 1 else 0) = b.toNat) _
  | succ k ih =>
    simp only [words,List.countP_append,List.countP_map,tally]
    simp only [Function.comp_def,jointRun]
    rw [ih, ih]

def highValue : Gap.Word → Nat
  | [] => 1
  | b::w => 2 * highValue w + Gap.digit b

private theorem high_pos (w : Gap.Word) : 0 < highValue w := by
  induction w with
  | nil => decide
  | cons b w ih => simp only [highValue]; omega

theorem high_bits (w : Gap.Word) : Gap.bits (highValue w) = w ++ [true] := by
  induction w with
  | nil => decide +kernel
  | cons b w ih =>
    cases b
    · change Gap.bits (2*highValue w+0) = _
      rw [Nat.add_zero,bits_double (high_pos _),ih]; rfl
    · change Gap.bits (2*highValue w+1) = _
      rw [bits_double_add_one,ih]; rfl

def oddInput (w : Gap.Word) := 2*highValue w+1
def oddShell (k : Nat) := (words k).map oddInput

theorem shell_nodup (k : Nat) : (oddShell k).Nodup := by
  apply List.Pairwise.map _ _ (words_nodup k)
  intro x y h e
  have eh : highValue x = highValue y := by unfold oddInput at e; omega
  have eh' := congrArg Gap.bits eh
  rw [high_bits,high_bits] at eh'
  exact h (List.append_cancel_right eh')

private theorem high_range (w : Gap.Word) :
    2^w.length ≤ highValue w ∧ highValue w < 2^(w.length+1) := by
  induction w with
  | nil => decide
  | cons b w ih =>
    simp only [List.length_cons, Nat.pow_succ, highValue] at *
    cases b <;> simp only [Gap.digit, Bool.false_eq_true, ite_false, ite_true] <;> omega

private theorem represent (k x : Nat) (lo : 2^k ≤ x) (hi : x < 2^(k+1)) :
    ∃ w, w.length=k ∧ highValue w=x := by
  induction k generalizing x with
  | zero =>
    have e : x=1 := by simp at lo hi; omega
    exact ⟨[],rfl,e.symm⟩
  | succ k ih =>
    have ll : 2^k ≤ x/2 := by rw [Nat.pow_succ] at lo; omega
    have hh : x/2 < 2^(k+1) := by rw [Nat.pow_succ] at hi; omega
    obtain ⟨w,sz,eq⟩ := ih (x/2) ll hh
    exact ⟨Gap.oddBit x :: w,by simp [sz],by simp [highValue,eq,digit_oddBit]; omega⟩

theorem shell_spec (k n : Nat) :
    n ∈ oddShell k ↔ n%2=1 ∧ 2^(k+1) ≤ n ∧ n < 2^(k+2) := by
  constructor
  · intro hn
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hn
    have len := (words_spec k w).mp hw
    have range := high_range w
    rw [len] at range
    simp only [oddInput,Nat.pow_succ] at *
    omega
  · rintro ⟨ho,lo,hi⟩
    rw [Nat.pow_succ] at lo
    rw [show k+2=k+1+1 by omega, Nat.pow_succ] at hi
    obtain ⟨w,len,eq⟩ := represent k (n/2) (by omega) (by omega)
    exact List.mem_map.mpr ⟨w,(words_spec k w).mpr len,by unfold oddInput; omega⟩

noncomputable def exceptional (n : Nat) : Bool := by
  classical
  exact decide (∃ r : Fin 9, Omitted r n)

theorem accepts_input (w : Gap.Word) :
    exceptional (oddInput w) = true ↔ acceptEnd (jointRun 0 w) = true := by
  classical
  have hw : Gap.strip (Gap.bits (oddInput w)) = w++[true] :=
    (strip_bits_odd _).trans (high_bits w)
  rw [exceptional,decide_eq_true_eq,whole_trajectory _ (by unfold oddInput; omega)]
  simp only [omitted_iff_stops _ _ (show 0<oddInput w by unfold oddInput; omega), hw]
  rw [← flag_stops (3 : Fin 9), ← flag_stops (6 : Fin 9)]
  rw [run_app]
  simp only [jointRun,acceptEnd,Bool.or_eq_true]

theorem tally_shell (k : Nat) : (oddShell k).countP exceptional = tally 0 k := by
  rw [oddShell,List.countP_map,← tally_eq]
  exact List.countP_congr (fun w _ => accepts_input w)

/-- For every bit length ℓ ≥ 5, represented by ℓ=k+5, the shell is precisely
the distinct odd inputs of length ℓ and the count equals 5 + floor((ℓ−1)/6). -/
theorem whole_count (k : Nat) :
    (oddShell (3+k)).countP exceptional = 5+(k+4)/6 := (tally_shell _).trans (count_formula k)

/-- Odd inputs of bit length ℓ. -/
def oddsAtLength : Nat → List Nat
  | 0 => []
  | 1 => [1]
  | k+2 => oddShell k

theorem oddsAtLength_spec (ℓ n : Nat) :
    n ∈ oddsAtLength ℓ ↔ n%2=1 ∧ 2^(ℓ-1) ≤ n ∧ n < 2^ℓ := by
  cases ℓ with
  | zero => simp [oddsAtLength]; omega
  | succ k =>
    cases k with
    | zero => simp [oddsAtLength]; omega
    | succ k => exact shell_spec k n

theorem oddsAtLength_nodup (ℓ : Nat) : (oddsAtLength ℓ).Nodup := by
  cases ℓ with
  | zero => decide +kernel
  | succ k => cases k with
    | zero => decide +kernel
    | succ k => exact shell_nodup k

/-- All bit lengths, including the vacuous trajectory of the input 1. -/
theorem whole_count_by_length (ℓ : Nat) :
    (oddsAtLength ℓ).countP exceptional =
      match ℓ with
      | 0 => 0
      | 1 => 1
      | 2 => 1
      | 3 => 2
      | 4 => 4
      | k+5 => 5+(k+4)/6 := by
  match ℓ with
  | 0 => rfl
  | 1 =>
    have acc : exceptional 1 = true := by
      classical
      rw [exceptional,decide_eq_true_eq]
      refine ⟨0,(omitted_iff_stops _ 1 (by decide)).mpr ?_⟩
      rw [show Gap.strip (Gap.bits 1) = [] by decide +kernel]
      exact Stops.one
    simp [oddsAtLength, acc]
  | 2 => exact (tally_shell 0).trans (by rw [tally_seed _ (by decide)]; decide +kernel)
  | 3 => exact (tally_shell 1).trans (by rw [tally_seed _ (by decide)]; decide +kernel)
  | 4 => exact (tally_shell 2).trans (by rw [tally_seed _ (by decide)]; decide +kernel)
  | k+5 =>
    change (oddShell (k+3)).countP exceptional = _
    simpa only [Nat.add_comm 3 k] using whole_count k

end GapBasin
