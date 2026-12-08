import Chambers

namespace ChamberPrep
open PowerCliqueWQO PowerCliqueWQO.Sym PowerCliqueCoverage
open DeletedDiamond (Allow lookup)
abbrev WordPath := DeletedDiamond.Path

abbrev Digits := Chambers.Digits
def chamber (ds : Word) : Word := L :: (ds ++ [R])

/-- The two free words on the sides of the forbidden pair each lack an active end. -/
def Wall (allow : Allow) (w : Word) : Prop :=
  ∃ (pre : Word) (a b : Sym) (out post : Word), lookup a b = some out ∧
    ¬ allow ([a,b],out) ∧ w = pre ++ a::b::post ∧ R ∉ pre ∧ L ∉ post

private def mass (ds : Word) : Nat := ds.length + OneSidedCost.ters ds

private theorem binary_digits (bs : Bits) : Digits (bs.map bit) := by
  induction bs with
  | nil => simp [Digits,Chambers.Digits]
  | cons b bs ih =>
    cases b <;> simp [Digits,Chambers.Digits,bit,ih.1,ih.2]

private theorem first_tern (ds : Word) (ok : Digits ds) :
    (∃ bs : Bits, ds = bs.map bit) ∨
    ∃ (bs : Bits) (c : Carry) (tail : Word), ds = bs.map bit ++ c.sym::tail ∧ Digits tail := by
  induction ds with
  | nil => exact .inl ⟨[],rfl⟩
  | cons s ds ih =>
    have hd : Digits ds := ⟨fun h => ok.1 (.tail _ h), fun h => ok.2 (.tail _ h)⟩
    have front (b : Bool) : (∃ bs : Bits, bit b::ds = bs.map bit) ∨
        ∃ (bs : Bits) (c : Carry) (tail : Word), bit b::ds=bs.map bit ++ c.sym::tail ∧ Digits tail := by
      rcases ih hd with ⟨bs,rfl⟩|⟨bs,c,t,rfl,h⟩
      · exact .inl ⟨b::bs,rfl⟩
      · exact .inr ⟨b::bs,c,t,rfl,h⟩
    cases s with
    | f => exact front false
    | t => exact front true
    | d0 => exact .inr ⟨[],.zero,ds,rfl,hd⟩
    | d1 => exact .inr ⟨[],.one,ds,rfl,hd⟩
    | d2 => exact .inr ⟨[],.two,ds,rfl,hd⟩
    | L => exact False.elim (ok.1 (.head _))
    | R => exact False.elim (ok.2 (.head _))

private def Finished (allow : Allow) (ds : Word) : Prop :=
  (∃ bs : Bits, ds = bs.map bit) ∨ Wall allow (chamber ds)

private def Advance (allow : Allow) (ds : Word) : Prop :=
  ∃ (q : Rule) (next : Word), DeletedDiamond.Step allow (chamber ds) q (chamber next) ∧
    R ∉ q.1 ∧ Digits next ∧ mass next ≤ mass ds

/-- At the leftmost ternary, exactly the left discharge or its last preceding
binary digit is tested. The right boundary is left untouched. -/
private theorem find_move (allow : Allow) (ds : Word) (ok : Digits ds) :
    Finished allow ds ∨ Advance allow ds := by
  classical
  rcases first_tern ds ok with pure | ⟨bs,c,tail,rfl,hd⟩
  · exact .inl (.inl pure)
  rcases (show bs=[] ∨ ∃ u b, bs=u++[b] by
    simpa only [List.concat_eq_append] using List.eq_nil_or_concat bs) with rfl | ⟨u,b,rfl⟩
  · let out := binaryPrefix c.head
    have found : lookup L c.sym = some out := by cases c <;> rfl
    by_cases h : allow ([L,c.sym],out)
    · refine .inr ⟨([L,c.sym],out),c.head.map bit ++ tail,?_,?_,?_,?_⟩
      · simpa [chamber,out,binaryPrefix,List.append_assoc] using
          (DeletedDiamond.Step.here (s := tail++[R]) found h)
      · cases c <;> decide
      · have hb := binary_digits c.head
        exact ⟨fun h => (List.mem_append.mp h).elim hb.1 hd.1,
          fun h => (List.mem_append.mp h).elim hb.2 hd.2⟩
      · cases c <;> simp [mass, Carry.head,Carry.sym,bit,OneSidedCost.ters,OneSidedCost.isTer] <;> omega
    · exact .inl (.inr ⟨[],L,c.sym,out,tail++[R],found,h,rfl,by simp,
        by simpa using hd.1⟩)
  · let out := [(push b c).1.sym,bit (push b c).2]
    have found : lookup (bit b) c.sym = some out := by cases b <;> cases c <;> rfl
    by_cases h : allow ([bit b,c.sym],out)
    · refine .inr ⟨([bit b,c.sym],out),u.map bit ++ out ++ tail,?_,?_,?_,?_⟩
      · simpa [chamber,List.map_append,List.append_assoc] using
          (DeletedDiamond.Step.here (s := tail++[R]) found h).prefix (L::u.map bit)
      · cases b <;> cases c <;> decide
      · have hu := binary_digits u
        cases b <;> cases c <;> simp_all [out,Digits,Chambers.Digits,bit,push,Carry.sym]
      · cases b <;> cases c <;> simp [mass,out,bit,push,Carry.sym,
          OneSidedCost.ters,OneSidedCost.isTer,List.map_append] <;> omega
    · refine .inl (.inr ⟨L::u.map bit,bit b,c.sym,out,tail++[R],found,h,?_,?_,?_⟩)
      · simp [chamber,List.map_append,List.append_assoc]
      · simpa using (binary_digits u).2
      · simpa using hd.1

private theorem run (allow : Allow) (ds : Word) (ok : Digits ds) :
    ∃ rs ws, WordPath allow (chamber ds) rs (chamber ws) ∧ (∀ r ∈ rs, R ∉ r.1) ∧
      mass ws ≤ mass ds ∧ Digits ws ∧ Finished allow ws := by
  rcases find_move allow ds ok with done | ⟨r,next,hstep,hno,hd,hm⟩
  · exact ⟨[],ds,.nil _,by simp,Nat.le_refl _,ok,done⟩
  · have tr := hstep.traced.1
    have dec := OneSidedCost.left_run tr (by simpa using hno)
    have hlt : OneSidedCost.leftCost (chamber next) < OneSidedCost.leftCost (chamber ds) := by
      simp only [List.length_singleton] at dec
      omega
    obtain ⟨rs,ws,path,noR,massBound,hws,endState⟩ := run allow next hd
    exact ⟨r::rs,ws,.cons hstep path, by simpa using And.intro hno noR,
      Nat.le_trans massBound hm,hws,endState⟩
termination_by OneSidedCost.leftCost (chamber ds)

/-- Preparation costs one one-sided path. The endpoint is binary, or displays
a permanent forbidden pair with a one-sided word on each side. -/
theorem prepare (allow : Allow) (ds : Word) (ok : Digits ds) :
    ∃ rs ws, WordPath allow (chamber ds) rs (chamber ws) ∧ (∀ r ∈ rs, R ∉ r.1) ∧
      ws.length ≤ 2*ds.length ∧ Digits ws ∧
      ((∃ bs : Bits, ws = bs.map bit) ∨ Wall allow (chamber ws)) := by
  obtain ⟨rs,ws,path,noR,m,hws,done⟩ := run allow ds ok
  have count := OneSidedCost.count_le ds
  unfold mass at m
  exact ⟨rs,ws,path,noR,by omega,hws,done⟩

/-- After a forbidden pair is reached, every possible continuation has a
quadratic bound in the combined free length (the two wall symbols excluded). -/
theorem wall_cleanup_bound {allow : Allow} {a b out pre post}
    (found : lookup a b = some out) (ban : ¬ allow ([a,b],out))
    (noR : R ∉ pre) (noL : L ∉ post) {rs y}
    (path : WordPath allow (pre ++ a::b::post) rs y) :
    rs.length ≤ (pre.length+post.length)*(pre.length+post.length+1) := by
  have cost := DeletedDiamond.wall_bound found ban (fun p => Chambers.one_sided p (Or.inr noR))
    (fun p => Chambers.one_sided p (Or.inl noL)) path
  have l := Nat.mul_le_mul_left pre.length (by omega : pre.length+1 ≤ pre.length+post.length+1)
  have r := Nat.mul_le_mul_left post.length (by omega : post.length+1 ≤ pre.length+post.length+1)
  rw [Nat.add_mul]
  omega

theorem wall_cleanup {allow : Allow} {a b out pre post}
    (found : lookup a b = some out) (ban : ¬ allow ([a,b],out))
    (noR : R ∉ pre) (noL : L ∉ post) :
    ∃ rs v, WordPath allow (pre ++ a::b::post) rs v ∧ DeletedDiamond.Normal allow v ∧
      rs.length ≤ (pre.length+post.length)*(pre.length+post.length+1) :=
  DeletedDiamond.normalizer (fun path => wall_cleanup_bound found ban noR noL path)

theorem wall_length_bound {allow : Allow} {w rs z} (wall : Wall allow w)
    (p : WordPath allow w rs z) : rs.length ≤ w.length*(w.length+1) := by
  obtain ⟨pre,a,b,out,post,found,ban,rfl,hl,hr⟩ := wall
  have bound := wall_cleanup_bound found ban hl hr p
  apply Nat.le_trans bound
  simp only [List.length_append,List.length_cons]
  apply Nat.mul_le_mul <;> omega

private inductive Scan where | start | inner | stop | dead
  deriving DecidableEq

private def scanStep : Scan → Sym → Scan
  | .start,.L => .inner
  | .inner,.R => .stop
  | .inner,.f | .inner,.t | .inner,.d0 | .inner,.d1 | .inner,.d2 => .inner
  | _,_ => .dead

private abbrev readWord (s : Scan) (w : Word) := w.foldl scanStep s

private theorem dead_reads (w : Word) : readWord .dead w = .dead := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

private theorem inner_digits (ds : Word) (hd : Digits ds) : readWord .inner ds = .inner := by
  induction ds with
  | nil => rfl
  | cons a ds ih =>
    have h := ih (show Digits ds from ⟨fun h => hd.1 (.tail _ h),fun h => hd.2 (.tail _ h)⟩)
    cases a with
    | f | t | d0 | d1 | d2 => exact h
    | L => exact False.elim (hd.1 (.head _))
    | R => exact False.elim (hd.2 (.head _))

private theorem rule_scan {lhs rhs : Word} (h : (lhs,rhs) ∈ rules) (s : Scan) :
    readWord s lhs = readWord s rhs := by
  rcases DeletedDiamond.rules_lookup h with ⟨a,b,rfl,look⟩
  cases a <;> cases b <;> simp only [lookup,Option.some.injEq] at look <;>
    first | contradiction | subst rhs; cases s <;> rfl

private theorem path_scan {rs u v} (h : Traced rs u v) (s : Scan) :
    readWord s u = readWord s v := by
  induction h with
  | nil => rfl
  | @snoc rs x pre post lhs rhs h rule ih =>
    rw [ih]
    simp only [readWord,List.foldl_append]
    exact congrArg (fun q => readWord q post) (rule_scan rule (readWord s pre))

private theorem inner_stop {w : Word} (h : readWord .inner w = .stop) :
    ∃ ds, w = ds++[R] ∧ Digits ds := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    have prepend (sym : Sym) (digit : Digits [sym]) (h : readWord .inner w = .stop) :
        ∃ ds, sym::w=ds++[R] ∧ Digits ds := by
      obtain ⟨ds,rfl,hd⟩ := ih h
      exact ⟨sym::ds,rfl,by simpa [Digits,Chambers.Digits] using
        (show (L ≠ sym ∧ L ∉ ds) ∧ (R ≠ sym ∧ R ∉ ds) from
          ⟨⟨fun e => digit.1 (by simp [e]),hd.1⟩,⟨fun e => digit.2 (by simp [e]),hd.2⟩⟩)⟩
    cases a with
    | f | t | d0 | d1 | d2 => exact prepend _ (by simp [Digits,Chambers.Digits]) h
    | L =>
      change readWord .dead w = .stop at h
      rw [dead_reads] at h; contradiction
    | R =>
      cases w with
      | nil => exact ⟨[],rfl,by simp [Digits,Chambers.Digits]⟩
      | cons a w =>
        change readWord .dead w = .stop at h
        rw [dead_reads] at h; contradiction

private theorem stop_means_chamber {w : Word} (h : readWord .start w = .stop) :
    ∃ ds, w = chamber ds ∧ Digits ds := by
  cases w with
  | nil => contradiction
  | cons a w =>
    cases a with
    | L =>
      obtain ⟨ds,rfl,hd⟩ := inner_stop h
      exact ⟨ds,rfl,hd⟩
    | f | t | d0 | d1 | d2 | R =>
      change readWord .dead w = .stop at h
      rw [dead_reads] at h; contradiction

theorem traced_chamber {ds w : Word} {rs} (hd : Digits ds) (h : Traced rs (chamber ds) w) :
    ∃ ws, w = chamber ws ∧ Digits ws := by
  apply stop_means_chamber
  rw [← path_scan h Scan.start]
  change readWord .inner (ds++[R]) = .stop
  simp only [readWord,List.foldl_append]
  exact congrArg (fun q => readWord q [R]) (inner_digits ds hd)

/-- The subwords outside any adjacent pair in a proper closed chamber have
no usable right and left boundary, respectively. -/
theorem chamber_context {ds pre post : Word} {a b : Sym} (hd : Digits ds)
    (eq : chamber ds = pre ++ a::b::post) : R ∉ pre ∧ L ∉ post := by
  constructor
  · have ed := congrArg List.dropLast eq
    change ((L::ds) ++ [R]).dropLast = _ at ed
    rw [List.dropLast_append_cons,List.dropLast_singleton,List.append_nil,
      List.dropLast_append_cons] at ed
    intro mem
    have occurs : R ∈ L::ds := ed.symm ▸ List.mem_append_left _ mem
    exact hd.2 ((List.mem_cons.mp occurs).resolve_left (by decide))
  · have et := congrArg List.tail eq
    change ds ++ [R] = _ at et
    intro mem
    have occurs : L ∈ (pre ++ a::b::post).tail := by
      cases pre with
      | nil => exact .tail _ mem
      | cons q qs => exact List.mem_append_right _ (.tail _ (.tail _ mem))
    rw [← et] at occurs
    rcases List.mem_append.mp occurs with h|h
    · exact hd.1 h
    · simp at h

theorem wall_of_chamber_context {allow : Allow} {ds pre post : Word} {a b : Sym} {out : Word}
    (hd : Digits ds) (eq : chamber ds = pre ++ a::b::post)
    (found : lookup a b = some out) (ban : ¬ allow ([a,b],out)) : Wall allow (chamber ds) := by
  obtain ⟨hl,hr⟩ := chamber_context hd eq
  exact ⟨pre,a,b,out,post,found,ban,eq,hl,hr⟩

end ChamberPrep
