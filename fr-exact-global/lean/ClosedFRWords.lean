import ClosedFRHeight

namespace ClosedFRSimulation
open PowerCliqueWQO PowerCliqueWQO.Sym
open ClosedFR (Digit)

/-- Enclosed raw payloads consist solely of the two binary and three ternary digits. -/
def Digits (w : Word) : Prop := L ∉ w ∧ R ∉ w

private def readSymbol : Sym → Digit
  | f => .bin 0 | t => .bin 1
  | d0 => .ter 0 | d1 => .ter 1 | d2 => .ter 2
  | _ => .bin 0

def decode (w : Word) : List Digit := (w.map readSymbol).reverse

private theorem left_inv (d : Digit) : readSymbol (symbol d) = d := by
  cases d with
  | bin d => exact (by decide +kernel : ∀ i : Fin 2, readSymbol (symbol (.bin i)) = .bin i) d
  | ter d => exact (by decide +kernel : ∀ i : Fin 3, readSymbol (symbol (.ter i)) = .ter i) d

private theorem right_inv (s : Sym) (l : s≠L) (r : s≠R) : symbol (readSymbol s) = s := by
  cases s <;> first | rfl | contradiction

theorem decode_render (ds : List Digit) : decode (render ds)=ds := by
  simp only [decode,render,List.map_reverse,List.reverse_reverse]
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [List.map_cons,left_inv,ih]

theorem render_decode (w : Word) (hw : Digits w) : render (decode w)=w := by
  simp only [decode,render,List.map_reverse,List.reverse_reverse]
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨hl,hr⟩ := hw
    simp only [List.mem_cons,not_or] at hl hr
    rw [List.map_cons,List.map_cons,right_inv _ (Ne.symm hl.1) (Ne.symm hr.1),ih ⟨hl.2,hr.2⟩]

theorem render_clean (ds : List Digit) : Digits (render ds) := by
  have clean (d : Digit) : symbol d ≠ L ∧ symbol d ≠ R := by
    cases d with
    | bin d => exact (by decide +kernel : ∀ i : Fin 2, symbol (.bin i) ≠ L ∧ symbol (.bin i) ≠ R) d
    | ter d => exact (by decide +kernel : ∀ i : Fin 3, symbol (.ter i) ≠ L ∧ symbol (.ter i) ≠ R) d
  constructor
  · intro l
    obtain ⟨d,_,eq⟩ := List.mem_map.mp (List.mem_reverse.mp l)
    exact (clean d).1 eq
  · intro r
    obtain ⟨d,_,eq⟩ := List.mem_map.mp (List.mem_reverse.mp r)
    exact (clean d).2 eq

theorem all_closed (w : Word) (hw : Digits w) :
    IsHeight (closeWord w) (ClosedFR.score (decode w)) := by
  simpa only [input,render_decode w hw] using score_height (decode w)

/-- The literal winner and the size of the winning chamber, including both markers. -/
theorem winner (m : Nat) :
    Digits (render (ClosedFR.starWord m)) ∧ (input (ClosedFR.starWord m)).length=m+2 ∧
    IsHeight (input (ClosedFR.starWord m)) (ClosedFR.score (ClosedFR.starWord m)) := by
  refine ⟨render_clean _,?_,score_height _⟩
  simp [input,closeWord,render_length,(ClosedFR.star_spec m).1]

/-- Every m-letter mixed payload is included, in the ordinary left-to-right
literal encoding. Equality with the winning height characterizes the raw word. -/
theorem all_closed_champion (w : Word) (hw : Digits w) (m : Nat) (len : w.length=m)
    (hm : 0<m) {h : Nat} (hgt : IsHeight (closeWord w) h) :
    h ≤ ClosedFR.score (ClosedFR.starWord m) ∧
      (h=ClosedFR.score (ClosedFR.starWord m) ↔ w=render (ClosedFR.starWord m)) := by
  have n : (decode w).length=m := by simp [decode,len]
  have source : input (decode w) = closeWord w := congrArg closeWord (render_decode w hw)
  obtain ⟨bound,iff⟩ := exact_champion m hm (decode w) n (source ▸ hgt)
  refine ⟨bound,iff.trans ⟨fun eq => ?_,fun eq => ?_⟩⟩
  · exact (render_decode w hw).symm.trans (congrArg render eq)
  · exact (congrArg decode eq).trans (decode_render _)

theorem empty_height : IsHeight (closeWord []) 0 :=
  height ([] : List Digit) (.stop (.inl (by decide)))

#print axioms all_closed
#print axioms all_closed_champion
#print axioms winner
#print axioms normal_length

end ClosedFRSimulation
