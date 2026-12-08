import HWBasinProbe

/-! A finite-depth first-hit clock on the shifted positive payload. -/
namespace HWShiftedBasin
open HWBasinProbe
open HWBasinProbe.Sym

def clock : Nat → Nat → Nat
  | 0, _ => 0
  | h+1, n => if n = 1 then 0 else clock h (T n)+1

theorem bounded (h n : Nat) : clock h n ≤ h := by
  induction h generalizing n with
  | zero => exact Nat.le_refl _
  | succ h ih =>
    simp only [clock]
    split <;> first | exact Nat.zero_le _ | exact Nat.succ_le_succ (ih _)

theorem one_more (h n : Nat) : clock (h+1) n ≤ clock h n + 1 := by
  induction h generalizing n with
  | zero => exact bounded 1 n
  | succ h ih =>
    by_cases hn : n = 1
    · simp [clock,hn]
    · simpa [clock,hn] using ih (T n)

theorem edge (h n : Nat) (hn : n ≠ 1) : clock h (T n) ≤ clock h n := by
  cases h with
  | zero => exact Nat.le_refl _
  | succ h => simpa [clock,hn] using one_more h (T n)

inductive FirstHit : Nat → Nat → Prop
  | one : FirstHit 1 0
  | step {n j} (hn : n ≠ 1) (tail : FirstHit (T n) j) : FirstHit n (j+1)

theorem clock_firstHit {n d : Nat} (hit : FirstHit n d) (h : Nat) :
    clock h n = min h d := by
  induction hit generalizing h with
  | one => cases h <;> simp [clock]
  | step hn _ ih =>
    cases h with
    | zero => simp [clock]
    | succ h => simp [clock,hn,ih]

theorem strict_edge {n d : Nat} (hit : FirstHit n d) (hn : n ≠ 1) (h : Nat) (hd : d ≤ h) :
    clock h (T n) < clock h n := by
  cases hit with
  | one => contradiction
  | step hne tail =>
    rw [clock_firstHit (.step hne tail),clock_firstHit tail]
    omega

theorem hit_of_lt {h n : Nat} (hl : clock h n < h) : ∃ d, d < h ∧ FirstHit n d := by
  induction h generalizing n with
  | zero => omega
  | succ h ih =>
    by_cases hn : n = 1
    · subst n
      exact ⟨0,Nat.zero_lt_succ _,.one⟩
    · have htail : clock h (T n) < h := by simpa [clock,hn] using hl
      obtain ⟨d,hd,hit⟩ := ih htail
      exact ⟨d+1,by omega,.step hn hit⟩

theorem full_iff_no_earlier_hit (h n : Nat) :
    clock h n = h ↔ ∀ d, d < h → ¬ FirstHit n d := by
  constructor
  · intro full d hd hit
    have := clock_firstHit hit h
    omega
  · intro nohit
    have hb := bounded h n
    by_cases hl : clock h n < h
    · obtain ⟨d,hd,hit⟩ := hit_of_lt hl
      exact False.elim (nohit d hd hit)
    · omega

theorem strict_iff_firstHit (h n : Nat) (hn : n ≠ 1) :
    clock h (T n) < clock h n ↔ ∃ d, FirstHit n d ∧ d ≤ h := by
  constructor
  · intro he
    have hb := bounded h n
    obtain ⟨d,hd,hit⟩ := hit_of_lt (Nat.lt_of_lt_of_le he hb)
    exact ⟨d+1,.step hn hit,by omega⟩
  · rintro ⟨d,hit,hd⟩
    exact strict_edge hit hn h hd

private theorem double_step (n : Nat) : n ≤ 2*T n := by
  unfold T
  split <;> omega

theorem flat_above (h n : Nat) (hn : 2^h < n) : clock h n = h := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih =>
    rw [Nat.pow_succ] at hn
    have hp : 0 < 2^h := Nat.pow_pos (by decide)
    have hne : n ≠ 1 := by omega
    have he := double_step n
    have ht : 2^h < T n := by omega
    simp [clock,hne,ih _ ht]

def overflow (h : Nat) := 2^h
def readout (h z : Nat) := clock h (z+1)

theorem capped (h z : Nat) : readout h (min z (overflow h)) = readout h z := by
  by_cases hz : z ≤ overflow h
  · rw [Nat.min_eq_left hz]
  · have hh : overflow h ≤ z := by omega
    rw [Nat.min_eq_right hh]
    unfold readout overflow at *
    rw [flat_above _ _ (by omega),flat_above _ _ (by omega)]

theorem active (h : Nat) (p : Hidden) :
    theta (overflow h) (readout h) h p ≤ theta (overflow h) (readout h) h (alpha (overflow h) 2 1 p) ∧
    theta (overflow h) (readout h) h (alpha (overflow h) 3 4 p) ≤
      theta (overflow h) (readout h) h (alpha (overflow h) 2 2 p) := by
  have hm : 0 < overflow h := Nat.pow_pos (by decide)
  simp only [theta,alpha,retract hm]
  cases dec (overflow h) p with
  | low => simp [action,weight]
  | high => simp [action,weight]
  | atom i =>
    simp only [action,weight,ix]
    rw [capped,capped,capped]
    unfold readout
    have he := edge h (2*(i.val+1)) (by omega)
    rw [T_even] at he
    have ho := edge h (2*(i.val+1)+1) (by omega)
    rw [T_odd] at ho
    simpa only [Nat.mul_add,Nat.mul_one,Nat.add_assoc] using And.intro he ho

theorem six_middle {m : Nat} (hm : 0 < m) (p : Hidden) :
    alpha m 3 2 (alpha m 2 1 p) = alpha m 2 1 (alpha m 3 2 p) ∧
    alpha m 3 3 (alpha m 2 1 p) = alpha m 2 2 (alpha m 3 2 p) ∧
    alpha m 3 4 (alpha m 2 1 p) = alpha m 2 1 (alpha m 3 3 p) ∧
    alpha m 3 2 (alpha m 2 2 p) = alpha m 2 2 (alpha m 3 3 p) ∧
    alpha m 3 3 (alpha m 2 2 p) = alpha m 2 1 (alpha m 3 4 p) ∧
    alpha m 3 4 (alpha m 2 2 p) = alpha m 2 2 (alpha m 3 4 p) := by
  repeat' apply And.intro
  all_goals exact composition hm (by decide) (by decide) (by decide) (by decide) (fun n => by omega) p

theorem three_left {m : Nat} (hm : 0 < m) :
    alpha m 3 2 (mark m 0) = alpha m 2 2 (mark m 0) ∧
    alpha m 3 3 (mark m 0) = alpha m 2 1 (alpha m 2 1 (mark m 0)) ∧
    alpha m 3 4 (mark m 0) = alpha m 2 2 (alpha m 2 1 (mark m 0)) := by
  simp only [alpha_mark hm _ _ _ (by decide : 0 < 2), alpha_mark hm _ _ _ (by decide : 0 < 3)]
  decide +revert


def interp (m : Nat) (r : Nat → Nat) (M : Nat) : Sym → Point → Point
  | f, (x,p) => (x,alpha m 2 1 p)
  | t, (x,p) => (x,alpha m 2 2 p)
  | d0, (x,p) => (x,alpha m 3 2 p)
  | d1, (x,p) => (x,alpha m 3 3 p)
  | d2, (x,p) => (x,alpha m 3 4 p)
  | L, (x,_) => (x,mark m 0)
  | R, (x,p) => (x + theta m r M p,(0,0))

def eval (m : Nat) (r : Nat → Nat) (M : Nat) : List Sym → Point → Point
  | [], p => p
  | s::w, p => eval m r M w (interp m r M s p)

private theorem hidden_refl (p : Hidden) : LEh p p := ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem weak_mono (h : Nat) (s : Sym) {p q : Point} (hp : weak p q) :
    weak (interp (overflow h) (readout h) h s p) (interp (overflow h) (readout h) h s q) := by
  cases s <;> first | exact ⟨hp.1,alpha_mono hp.2⟩ | exact ⟨hp.1,hidden_refl _⟩ |
    exact ⟨Nat.add_le_add hp.1 (theta_mono (fun z => bounded h (z+1)) hp.2),hidden_refl _⟩

theorem strict_mono (h : Nat) (s : Sym) {p q : Point} (hp : strict p q) :
    strict (interp (overflow h) (readout h) h s p) (interp (overflow h) (readout h) h s q) := by
  cases s <;> first | exact ⟨hp.1,alpha_mono hp.2⟩ | exact ⟨hp.1,hidden_refl _⟩ |
    exact ⟨Nat.add_lt_add_of_lt_of_le hp.1 (theta_mono (fun z => bounded h (z+1)) hp.2),hidden_refl _⟩

theorem all_eleven_weak (h : Nat)
    (u : List Sym × List Sym) (hu : u ∈ rules) (p : Point) :
    weak (eval (overflow h) (readout h) h u.2 p) (eval (overflow h) (readout h) h u.1 p) := by
  rcases p with ⟨x,p⟩
  have hm : 0 < overflow h := Nat.pow_pos (by decide)
  obtain ⟨ha,hb⟩ := active h p
  obtain ⟨m₀,m₁,m₂,m₃,m₄,m₅⟩ := six_middle hm p
  obtain ⟨l₀,l₁,l₂⟩ := three_left hm
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨Nat.add_le_add_left ha x,hidden_refl _⟩
  · exact ⟨Nat.add_le_add_left hb x,hidden_refl _⟩
  all_goals
    simp only [eval,interp]
    first | rw [m₀] | rw [m₁] | rw [m₂] | rw [m₃] | rw [m₄] | rw [m₅] |
      rw [l₀] | rw [l₁] | rw [l₂]
    exact ⟨Nat.le_refl _,hidden_refl _⟩

theorem score_mark (h z : Nat) :
    theta (overflow h) (readout h) h (mark (overflow h) z) = clock h (z+1) := by
  have hm : 0 < overflow h := Nat.pow_pos (by decide)
  simp only [theta,mark,retract hm,weight,ix]
  exact capped h z

private theorem digit_mark {m} (hm : 0 < m) (r M) (d : Digit) (x n : Nat) (hn : 0 < n) :
    interp m r M (symbol d) (x, mark m (n-1)) = (x, mark m (advance d n-1)) := by
  cases d <;> simp only [interp,symbol,advance,alpha_mark hm 2 _ _ (by decide),
    alpha_mark hm 3 _ _ (by decide)]
  all_goals congr 2 <;> omega

theorem word_readout (h : Nat) (w : List Digit) (x n : Nat) (hn : 0 < n) :
    eval (overflow h) (readout h) h (w.map symbol ++ [R]) (x, mark (overflow h) (n-1)) =
    (x + clock h (value w n),(0,0)) := by
  have hm : 0 < overflow h := Nat.pow_pos (by decide)
  induction w generalizing n with
  | nil => simp [eval,interp,value,score_mark,Nat.sub_add_cancel hn]
  | cons d w ih =>
    have hp : 0 < advance d n := by cases d <;> simp [advance] <;> omega
    simp only [List.map_cons,List.cons_append,eval,digit_mark hm _ _ _ _ _ hn,value,ih _ hp]

theorem canonical_readout (h : Nat) (w : List Digit) (p : Point) :
    eval (overflow h) (readout h) h (L :: w.map symbol ++ [R]) p =
    (p.1 + clock h (value w 1),(0,0)) := word_readout h w p.1 1 (by decide)

theorem canonical_step_strict (h : Nat) (u v : List Digit) {d : Nat} (hit : FirstHit (value u 1) d)
    (hu : value u 1 ≠ 1) (hd : d ≤ h) (hv : value v 1 = T (value u 1)) (p : Point) :
    strict (eval (overflow h) (readout h) h (L :: v.map symbol ++ [R]) p)
      (eval (overflow h) (readout h) h (L :: u.map symbol ++ [R]) p) := by
  rw [canonical_readout,canonical_readout,hv]
  exact ⟨Nat.add_lt_add_left (strict_edge hit hu h hd) _,hidden_refl _⟩

theorem strict_two_to_one {h : Nat} (hh : 1 ≤ h) (p : Point) :
    strict (eval (overflow h) (readout h) h [L,R] p)
      (eval (overflow h) (readout h) h [L,f,R] p) :=
  canonical_step_strict h [Digit.f] [] (.step (by decide) .one)
    (by decide) hh (by decide) p

end HWShiftedBasin
