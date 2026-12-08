import ClosedFRLiteral
import Score

namespace ClosedFRSimulation
open PowerCliqueWQO PowerCliqueWQO.Sym PowerCliqueCoverage
open ClosedFR (Digit)

def bin (d : Fin 2) : Bool := d.val==1
def carry (d : Fin 3) : Carry := #[.zero,.one,.two][d]
def symbol : Digit → Sym
  | .bin d => bit (bin d)
  | .ter d => (carry d).sym

/-- Arithmetic stores least-significant digits first. Literal words read left to right. -/
def render (ds : List Digit) : Word := (ds.map symbol).reverse
def closeWord (w : Word) : Word := L :: (w ++ [R])
def input (ds : List Digit) : Word := closeWord (render ds)

theorem render_length (ds : List Digit) : (render ds).length=ds.length := by simp [render]

private theorem prefix_value_positive (ds : List Digit) : 0<ClosedFR.value ds :=
  Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (ClosedFR.value_bounds ds).1

private theorem bin_val : ∀ d : Fin 2, (bin d).toNat=d.val := by decide +kernel
private theorem carry_val : ∀ d : Fin 3, (carry d).val=d.val := by decide +kernel

/-- Process the payload left to right, retaining the implicit leading binary one. -/
theorem prepare (ds : List Digit) :
    ∃ qs, qs.length=ClosedFR.prep ds ∧ Path (L::render ds) qs
      (binaryPrefix (encode (ClosedFR.value ds))) := by
  induction ds with
  | nil =>
    refine ⟨[],rfl,?_⟩
    change Path [L] [] (binaryPrefix (encode 1))
    rw [show encode 1=[] by decide +kernel]
    exact .nil _
  | cons d ds ih =>
    obtain ⟨qs,len,p⟩ := ih
    have pos := prefix_value_positive ds
    have source : L::render (d::ds) = (L::render ds)++[symbol d] := by simp [render]
    rw [source]
    cases d with
    | bin d =>
      refine ⟨qs,len,?_⟩
      have enc := append_bit (ClosedFR.value ds) pos (bin d)
      rw [bin_val] at enc
      change Path _ qs (binaryPrefix (encode (2*ClosedFR.value ds+d.val)))
      rw [enc]
      simpa only [symbol,binaryPrefix,List.map_append,List.map_cons,List.map_nil,List.cons_append]
        using p.suffix [bit (bin d)]
    | ter d =>
      obtain ⟨ls,sz,conv⟩ := one_conversion _ pos (carry d)
      rw [carry_val] at conv
      exact ⟨qs++ls,by simp [sz,len,ClosedFR.prep,Nat.add_comm], (p.suffix [(carry d).sym]).trans conv⟩

/-- IsHeight records an attained normalizing schedule and bounds every unfinished or
complete schedule from the same source. -/
def IsHeight (w : Word) (h : Nat) : Prop :=
  (∃ (labels : List Rule) (z : Word), labels.length=h ∧ Path w labels z ∧ Normal z) ∧
  ∀ (labels : List Rule) (z : Word), Path w labels z → labels.length ≤ h

theorem height (ds : List Digit) {c : Nat} (hc : ClosedFR.OddCost (ClosedFR.value ds) c) :
    IsHeight (input ds) (ClosedFR.prep ds+c) := by
  obtain ⟨qs,len,prep⟩ := prepare ds
  obtain ⟨ts,sz,zlen,tail,norm⟩ := odd_normalizes hc (prefix_value_positive ds)
  have both : Path (input ds) (qs++ts) sz := (prep.suffix [R]).trans tail
  have length : (qs++ts).length = ClosedFR.prep ds+c := by simp [len,zlen]
  exact ⟨⟨_,_,length,both,norm⟩,fun rs _ p => length ▸ DeletedDiamond.prefix_length both norm p⟩

theorem score_height (ds : List Digit) : IsHeight (input ds) (ClosedFR.score ds) :=
  height ds (ClosedFR.oddScore_spec _)

theorem height_unique {w : Word} {a b : Nat} (p : IsHeight w a) (q : IsHeight w b) : a=b := by
  obtain ⟨⟨ls,x,len,left,_⟩,aMax⟩ := p
  obtain ⟨⟨rs,y,sz,right,_⟩,bMax⟩ := q
  exact Nat.le_antisymm (len ▸ bMax ls x left) (sz ▸ aMax rs y right)

theorem normal_length {ds : List Digit} {rs z} (p : Path (input ds) rs z) (norm : Normal z) :
    rs.length=ClosedFR.score ds := by
  obtain ⟨⟨ls,y,len,q,normal⟩,_⟩ := score_height ds
  exact (LabelledDiamond.unique (DeletedDiamond.diamond _) p q norm normal).2.length_eq.trans len

/-- Among closed words with a nonempty payload of fixed size m, the starred
payload uniquely attains the largest literal derivation height. -/
theorem exact_champion (m : Nat) (hm : 0<m) (ds : List Digit) (len : ds.length=m) {h : Nat}
    (heightDs : IsHeight (input ds) h) :
    h ≤ ClosedFR.score (ClosedFR.starWord m) ∧
    (h = ClosedFR.score (ClosedFR.starWord m) ↔ ds=ClosedFR.starWord m) := by
  rw [height_unique heightDs (score_height ds)]
  exact ClosedFR.unique_maximum m hm ds len

end ClosedFRSimulation
