import DigitQuotientCycles

namespace DigitQuotientCycles

/-- A marked replay step has its original rule ID, with the quotient applied only
to the two literal sides. The context is supplied by the replay position. -/
theorem replay_has_original_edge {pair : Pair} {src dst : Word} {step : Step}
    (h : replayStep pair src step = some dst) :
    ∃ lhs rhs : String, originalRules[step.1]? = some (lhs, rhs) ∧
      src = src.take step.2 ++ lhs.toList.map (quotientDigit pair) ++
        src.drop (step.2 + lhs.toList.length) ∧
      dst = src.take step.2 ++ rhs.toList.map (quotientDigit pair) ++
        src.drop (step.2 + lhs.toList.length) := by
  unfold replayStep at h
  cases hr : originalRules[step.1]? with
  | none => simp [hr] at h
  | some sides =>
    rcases sides with ⟨lhs, rhs⟩
    simp only [hr, Bind.bind, Option.bind, List.length_map] at h
    split at h
    · simp at h
    · rename_i hmatch
      split at h
      · simp only [Option.some.injEq] at h
        refine ⟨lhs, rhs, rfl, ?_, ?_⟩
        · have hs : (src.drop step.2).take lhs.toList.length =
              lhs.toList.map (quotientDigit pair) := by
            simp at hmatch
            exact hmatch.2
          calc
            src = src.take step.2 ++ src.drop step.2 := (List.take_append_drop ..).symm
            _ = src.take step.2 ++
                ((src.drop step.2).take lhs.toList.length ++
                  (src.drop step.2).drop lhs.toList.length) := by
                    simp only [List.take_append_drop]
            _ = _ := by rw [hs, List.drop_drop, List.append_assoc]
        · simpa using h.symm
      · simp at h

/-- A decreasing score has an equal-score occurrence of every label in a
closed successful replay. Labels are original rule IDs, even when quotient
rules coincide. -/
theorem closedReplayEquality {α : Type} [LE α]
    (refl : ∀ a : α, a ≤ a)
    (trans : ∀ {a b c : α}, a ≤ b → b ≤ c → a ≤ c)
    (antisymm : ∀ {a b : α}, a ≤ b → b ≤ a → a = b)
    (score : Word → α) (pair : Pair)
    (weak : ∀ {src dst step}, replayStep pair src step = some dst →
      score dst ≤ score src)
    {steps : List Step} {start : Word}
    (closed : steps.foldlM (replayStep pair) start = some start)
    {marked : Nat} (occurs : steps.any (fun step => step.1 == marked) = true) :
    ∃ src dst step, step ∈ steps ∧ step.1 = marked ∧
      replayStep pair src step = some dst ∧ score src = score dst := by
  have aux : ∀ (ss : List Step) (x y : Word),
      ss.foldlM (replayStep pair) x = some y → score x ≤ score y →
      ss.any (fun step => step.1 == marked) = true →
      ∃ src dst step, step ∈ ss ∧ step.1 = marked ∧
        replayStep pair src step = some dst ∧ score src = score dst := by
    intro ss
    induction ss with
    | nil => simp
    | cons hd tl ih =>
      intro x y he hxy hmark
      simp only [List.foldlM_cons] at he
      cases ht : replayStep pair x hd with
      | none => simp [ht] at he
      | some z =>
        simp only [ht] at he
        have hz : score z ≤ score x := weak ht
        by_cases hm : hd.1 = marked
        · have bound : ∀ (ss : List Step) (a b : Word),
            ss.foldlM (replayStep pair) a = some b → score b ≤ score a := by
            intro ss
            induction ss with
            | nil =>
              intro a b hab
              simp at hab
              subst b
              exact refl _
            | cons s rest ind =>
              intro a b hab
              simp only [List.foldlM_cons] at hab
              cases hh : replayStep pair a s with
              | none => simp [hh] at hab
              | some c =>
                simp only [hh] at hab
                exact trans (ind c b hab) (weak hh)
          exact ⟨x, z, hd, by simp, hm, ht, antisymm (trans hxy (bound tl z y he)) hz⟩
        · have hm' : tl.any (fun step => step.1 == marked) = true := by
            simpa [List.any_cons, hm] using hmark
          obtain ⟨a, b, step, hmem, hlabel, hedge, hscore⟩ :=
            ih z y he (trans hz hxy) hm'
          exact ⟨a, b, step, by simp [hmem], hlabel, hedge, hscore⟩
  exact aux steps start start closed (refl _) occurs

/-- The assumptions concern original rule labels and a common context for
both quotient sides. A successful concrete certificate gives a marked
equality instance with those same original sides. -/
theorem certificateEquality {α : Type} [LE α]
    (refl : ∀ a : α, a ≤ a)
    (trans : ∀ {a b c : α}, a ≤ b → b ≤ c → a ≤ c)
    (antisymm : ∀ {a b : α}, a ≤ b → b ≤ a → a = b)
    (score : Word → α) (pair : Pair)
    (weak : ∀ (pre post : Word) (id : Nat) (lhs rhs : String),
      originalRules[id]? = some (lhs, rhs) →
      score (pre ++ rhs.toList.map (quotientDigit pair) ++ post) ≤
        score (pre ++ lhs.toList.map (quotientDigit pair) ++ post))
    (cert : Certificate) (marked : Nat) (checked : check pair marked cert = true) :
    ∃ (pre post : Word) (lhs rhs : String),
      originalRules[marked]? = some (lhs, rhs) ∧
      score (pre ++ lhs.toList.map (quotientDigit pair) ++ post) =
        score (pre ++ rhs.toList.map (quotientDigit pair) ++ post) := by
  have hedge : ∀ {src dst step}, replayStep pair src step = some dst →
      score dst ≤ score src := by
    intro src dst step h
    obtain ⟨lhs, rhs, hid, hsrc, hdst⟩ := replay_has_original_edge h
    calc
      score dst = _ := congrArg score hdst
      _ ≤ _ := weak _ _ _ _ _ hid
      _ = score src := (congrArg score hsrc).symm
  simp only [check, Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨src, dst, step, _, hm, hstep, hscore⟩ :=
    closedReplayEquality refl trans antisymm score pair hedge checked.2 checked.1.2
  obtain ⟨lhs, rhs, hid, hsrc, hdst⟩ := replay_has_original_edge hstep
  exact ⟨_, _, lhs, rhs, hm ▸ hid,
    (congrArg score hsrc).symm.trans (hscore.trans (congrArg score hdst))⟩

#print axioms certificateEquality


theorem quotient_preserves_frame (pair : Pair)
    (hfirst : digits.contains pair.1 = true)
    (hsecond : digits.contains pair.2 = true) (word : Word) :
    framed (word.map (quotientDigit pair)) = framed word := by
  have hc : ∀ c : Char, digits.contains (quotientDigit pair c) = digits.contains c := by
    intro c
    by_cases h : c = pair.2
    · simpa only [quotientDigit, beq_iff_eq, h, ite_eq_left] using hfirst.trans hsecond.symm
    · simp [quotientDigit, h]
  have ha (a : Char) (hne : pair.2 ≠ a) (hne' : pair.1 ≠ a) :
      ∀ o : Option Char, (o.map (quotientDigit pair) == some a) = (o == some a) := by
    intro o
    cases o with
    | none => rfl
    | some c =>
      by_cases h : c = pair.2
      · simpa [quotientDigit, h] using (beq_eq_false_iff_ne.mpr hne').trans (beq_eq_false_iff_ne.mpr hne).symm
      · simp [quotientDigit, h]
  have hfL : pair.1 ≠ 'L' := by intro h; simp [h, digits] at hfirst
  have hsL : pair.2 ≠ 'L' := by intro h; simp [h, digits] at hsecond
  have hfR : pair.1 ≠ 'R' := by intro h; simp [h, digits] at hfirst
  have hsR : pair.2 ≠ 'R' := by intro h; simp [h, digits] at hsecond
  simp only [framed, List.length_map, List.head?_map, List.getLast?_map, ← List.map_drop, ← List.map_take,
    List.all_map, Function.comp_def, hc, ha 'L' hsL hfL, ha 'R' hsR hfR]

theorem replay_target_valid {pair : Pair} {src dst : Word} {step : Step}
    (h : replayStep pair src step = some dst) : validWord pair dst = true := by
  unfold replayStep at h
  cases hr : originalRules[step.1]? with
  | none => simp [hr] at h
  | some sides =>
    rcases sides with ⟨lhs, rhs⟩
    simp only [hr, Bind.bind, Option.bind, List.length_map] at h
    split at h
    · simp at h
    · split at h
      · rename_i hvalid
        simp only [Option.some.injEq] at h
        rw [← h]
        exact hvalid
      · simp at h


theorem replay_lifts {pair : Pair}
    (hfirst : digits.contains pair.1 = true)
    (hsecond : digits.contains pair.2 = true)
    {src dst : Word} {step : Step}
    (hv : validWord pair src = true)
    (he : replayStep pair src step = some dst) :
    ∃ (pre post : Word) (lhs rhs : String),
      originalRules[step.1]? = some (lhs, rhs) ∧
      let x := pre ++ lhs.toList ++ post
      let y := pre ++ rhs.toList ++ post
      framed x = true ∧ framed y = true ∧
      x.map (quotientDigit pair) = src ∧ y.map (quotientDigit pair) = dst := by
  obtain ⟨lhs, rhs, hid, hsrc, hdst⟩ := replay_has_original_edge he
  let pre := src.take step.2
  let post := src.drop (step.2 + lhs.toList.length)
  have vf := hv
  have vd := replay_target_valid he
  simp only [validWord, Bool.and_eq_true, Bool.not_eq_true'] at vf vd
  have hf : ∀ c ∈ src, quotientDigit pair c = c := by
    intro c hc
    have hn : c ≠ pair.2 := by
      intro h
      subst c
      exact (by simpa using vf.2 : pair.2 ∉ src) hc
    simp [quotientDigit, hn]
  have hm : src.map (quotientDigit pair) = src := by
    calc
      _ = src.map id := List.map_congr_left hf
      _ = src := List.map_id _
  have hpre : pre.map (quotientDigit pair) = pre := by
    simp only [pre, List.map_take, hm]
  have hpost : post.map (quotientDigit pair) = post := by
    simp only [post, List.map_drop, hm]
  have hx : (pre ++ lhs.toList ++ post).map (quotientDigit pair) = src := by
    simpa only [List.map_append, hpre, hpost] using hsrc.symm
  have hy : (pre ++ rhs.toList ++ post).map (quotientDigit pair) = dst := by
    simpa only [List.map_append, hpre, hpost] using hdst.symm
  refine ⟨pre, post, lhs, rhs, hid, ?_, ?_, hx, hy⟩
  · rw [← quotient_preserves_frame pair hfirst hsecond, hx]
    exact vf.1.1
  · rw [← quotient_preserves_frame pair hfirst hsecond, hy]
    exact vd.1.1

theorem closedValidReplayEquality {α : Type} [LE α]
    (refl : ∀ a : α, a ≤ a)
    (trans : ∀ {a b c : α}, a ≤ b → b ≤ c → a ≤ c)
    (antisymm : ∀ {a b : α}, a ≤ b → b ≤ a → a = b)
    (score : Word → α) (pair : Pair)
    (weak : ∀ {src dst step}, validWord pair src = true →
      replayStep pair src step = some dst → score dst ≤ score src)
    {steps : List Step} {start : Word}
    (validStart : validWord pair start = true)
    (closed : steps.foldlM (replayStep pair) start = some start)
    {marked : Nat} (occurs : steps.any (fun step => step.1 == marked) = true) :
    ∃ src dst step, step ∈ steps ∧ step.1 = marked ∧ validWord pair src = true ∧
      replayStep pair src step = some dst ∧ score src = score dst := by
  have aux : ∀ (ss : List Step) (x y : Word),
      validWord pair x = true →
      ss.foldlM (replayStep pair) x = some y → score x ≤ score y →
      ss.any (fun step => step.1 == marked) = true →
      ∃ src dst step, step ∈ ss ∧ step.1 = marked ∧ validWord pair src = true ∧
        replayStep pair src step = some dst ∧ score src = score dst := by
    intro ss
    induction ss with
    | nil => simp
    | cons hd tl ih =>
      intro x y hv he hxy hmark
      simp only [List.foldlM_cons] at he
      cases ht : replayStep pair x hd with
      | none => simp [ht] at he
      | some z =>
        simp only [ht] at he
        have hz : score z ≤ score x := weak hv ht
        by_cases hm : hd.1 = marked
        · have bound : ∀ (ss : List Step) (a b : Word),
            validWord pair a = true →
            ss.foldlM (replayStep pair) a = some b → score b ≤ score a := by
            intro ss
            induction ss with
            | nil =>
              intro a b _ hab
              simp at hab
              subst b
              exact refl _
            | cons s rest ind =>
              intro a b ha hab
              simp only [List.foldlM_cons] at hab
              cases hh : replayStep pair a s with
              | none => simp [hh] at hab
              | some c =>
                simp only [hh] at hab
                exact trans (ind c b (replay_target_valid hh) hab) (weak ha hh)
          exact ⟨x, z, hd, by simp, hm, hv, ht, antisymm (trans hxy (bound tl z y (replay_target_valid ht) he)) hz⟩
        · have hm' : tl.any (fun step => step.1 == marked) = true := by
            simpa [List.any_cons, hm] using hmark
          obtain ⟨a, b, step, hmem, hlabel, hvalid, hedge, hscore⟩ :=
            ih z y (replay_target_valid ht) he (trans hz hxy) hm'
          exact ⟨a, b, step, by simp [hmem], hlabel, hvalid, hedge, hscore⟩
  exact aux steps start start validStart closed (refl _) occurs


/-- Framed-only weakness and quotient invariance suffice for a literal
equal-score instance of the marked original rule. -/
theorem framedCertificateEquality {α : Type} [LE α]
    (refl : ∀ a : α, a ≤ a)
    (trans : ∀ {a b c : α}, a ≤ b → b ≤ c → a ≤ c)
    (antisymm : ∀ {a b : α}, a ≤ b → b ≤ a → a = b)
    (score : Word → α) (pair : Pair)
    (hfirst : digits.contains pair.1 = true)
    (hsecond : digits.contains pair.2 = true)
    (invariant : ∀ w : Word, framed w = true →
      score (w.map (quotientDigit pair)) = score w)
    (weak : ∀ (pre post : Word) (id : Nat) (lhs rhs : String),
      originalRules[id]? = some (lhs, rhs) →
      framed (pre ++ lhs.toList ++ post) = true →
      framed (pre ++ rhs.toList ++ post) = true →
      score (pre ++ rhs.toList ++ post) ≤ score (pre ++ lhs.toList ++ post))
    (cert : Certificate) (marked : Nat) (checked : check pair marked cert = true) :
    ∃ (pre post : Word) (lhs rhs : String),
      originalRules[marked]? = some (lhs, rhs) ∧
      framed (pre ++ lhs.toList ++ post) = true ∧
      framed (pre ++ rhs.toList ++ post) = true ∧
      score (pre ++ lhs.toList ++ post) = score (pre ++ rhs.toList ++ post) := by
  have hedge : ∀ {src dst step}, validWord pair src = true →
      replayStep pair src step = some dst → score dst ≤ score src := by
    intro src dst step hv he
    obtain ⟨pre, post, lhs, rhs, hid, hf, hg, hx, hy⟩ :=
      replay_lifts hfirst hsecond hv he
    have sx : score src = score (pre ++ lhs.toList ++ post) :=
      (congrArg score hx).symm.trans (invariant _ hf)
    have sy : score dst = score (pre ++ rhs.toList ++ post) :=
      (congrArg score hy).symm.trans (invariant _ hg)
    rw [sx, sy]
    exact weak pre post step.1 lhs rhs hid hf hg
  simp only [check, Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨src, dst, step, _, hm, hv, he, hs⟩ :=
    closedValidReplayEquality refl trans antisymm score pair hedge
      checked.1.1 checked.2 checked.1.2
  obtain ⟨pre, post, lhs, rhs, hid, hf, hg, hx, hy⟩ :=
    replay_lifts hfirst hsecond hv he
  refine ⟨pre, post, lhs, rhs, hm ▸ hid, hf, hg, ?_⟩
  rw [← invariant _ hf, ← invariant _ hg, hx, hy]
  exact hs

#print axioms framedCertificateEquality

/-- The kernel-checked table supplies a certificate at each original label
for each pair in the systematic unordered-pair enumeration. -/
theorem checkedCase {pair : Pair} (hp : pair ∈ unorderedPairs)
    {marked : Nat} (hm : marked < originalRules.length) :
    ∃ cert : Certificate, check pair marked cert = true := by
  have hall := allTenPairsAllElevenOriginalLabels
  change (coverage && allCyclesValid) = true at hall
  simp only [Bool.and_eq_true] at hall
  obtain ⟨hc, hv⟩ := hall
  simp only [coverage, Bool.and_eq_true, beq_iff_eq] at hc
  have hmap : certificates.map Prod.fst = unorderedPairs := hc.1.2
  rw [← hmap] at hp
  obtain ⟨⟨p, cases⟩, hrow, hp⟩ := List.mem_map.mp hp
  change p = pair at hp
  subst p
  have hlen : cases.length = originalRules.length :=
    beq_iff_eq.mp (List.all_eq_true.mp hc.2 (pair, cases) hrow)
  have hi : marked < cases.length := hlen ▸ hm
  let cert := cases[marked]
  have hcert : (cert, marked) ∈ cases.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
  have hchecks := List.all_eq_true.mp hv (pair, cases) hrow
  exact ⟨cert, List.all_eq_true.mp hchecks (cert, marked) hcert⟩

#print axioms checkedCase

theorem allEnumeratedFramedRulesHaveEquality {α : Type} [LE α]
    (refl : ∀ a : α, a ≤ a)
    (trans : ∀ {a b c : α}, a ≤ b → b ≤ c → a ≤ c)
    (antisymm : ∀ {a b : α}, a ≤ b → b ≤ a → a = b)
    (score : Word → α) (pair : Pair)
    (hp : pair ∈ unorderedPairs)
    (invariant : ∀ w : Word, framed w = true →
      score (w.map (quotientDigit pair)) = score w)
    (weak : ∀ (pre post : Word) (id : Nat) (lhs rhs : String),
      originalRules[id]? = some (lhs, rhs) →
      framed (pre ++ lhs.toList ++ post) = true →
      framed (pre ++ rhs.toList ++ post) = true →
      score (pre ++ rhs.toList ++ post) ≤ score (pre ++ lhs.toList ++ post))
    (marked : Nat) (hm : marked < originalRules.length) :
    ∃ (pre post : Word) (lhs rhs : String),
      originalRules[marked]? = some (lhs, rhs) ∧
      framed (pre ++ lhs.toList ++ post) = true ∧
      framed (pre ++ rhs.toList ++ post) = true ∧
      score (pre ++ lhs.toList ++ post) = score (pre ++ rhs.toList ++ post) := by
  obtain ⟨cert, hc⟩ := checkedCase hp hm
  have hp' := hp
  unfold unorderedPairs at hp'
  obtain ⟨⟨first, index⟩, hfirst, hsecond⟩ := List.mem_flatMap.mp hp'
  obtain ⟨second, hs, he⟩ := List.mem_map.mp hsecond
  subst pair
  have hf : digits.contains first = true := by
    simpa using List.fst_mem_of_mem_zipIdx hfirst
  have hg : digits.contains second = true := by
    simpa using List.mem_of_mem_drop hs
  exact framedCertificateEquality refl trans antisymm score (first, second)
    hf hg invariant weak cert marked hc

#print axioms allEnumeratedFramedRulesHaveEquality

end DigitQuotientCycles
