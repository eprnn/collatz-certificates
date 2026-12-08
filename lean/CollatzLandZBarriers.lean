/-
  Universal Combinatorial Walk-Pumping Theorem (Zero-Import Lean 4)
  Replaces Berstel's theorem with an explicit period `d!` and threshold `k ≥ d`
  uniformly for BOTH natural matrices over `(Nat, +, *)` and arctic natural
  matrices over `(Option Nat, max, +)`!

  Zero imports, zero `sorry`, compatible with Lean 4.24 / 4.31 / 4.36.
-/

namespace WalkPumping

-- ── Factorial & Divisibility ─────────────────────────────────────────────────

def fact : Nat → Nat
  | 0     => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 1 ≤ fact n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [fact]
    have h1 : 1 ≤ n + 1 := by omega
    exact Nat.le_trans ih (Nat.le_mul_of_pos_left _ h1)

theorem dvd_fact {d l : Nat} (hl1 : 1 ≤ l) (hld : l ≤ d) :
    ∃ r, 1 ≤ r ∧ r * l = fact d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases heq : l = d + 1
    · refine ⟨fact d, fact_pos d, ?_⟩
      rw [heq, fact, Nat.mul_comm]
    · obtain ⟨r, hr1, hmul⟩ := ih (by omega)
      refine ⟨(d + 1) * r, ?_, ?_⟩
      · have h1 : 1 ≤ d + 1 := by omega
        exact Nat.le_trans hr1 (Nat.le_mul_of_pos_left _ h1)
      · rw [Nat.mul_assoc, hmul, fact]

-- ── Self-Contained NoDup & Pigeonhole ────────────────────────────────────────

def NoDup {α : Type} : List α → Prop
  | []      => True
  | x :: xs => x ∉ xs ∧ NoDup xs

def eraseAll {α : Type} [DecidableEq α] (x : α) : List α → List α
  | []      => []
  | a :: as => if a = x then eraseAll x as else a :: eraseAll x as

private theorem mem_eraseAll {α : Type} [DecidableEq α] {x y : α} {L : List α} :
    y ∈ eraseAll x L ↔ y ∈ L ∧ y ≠ x := by
  induction L with
  | nil => simp [eraseAll]
  | cons a as ih =>
    by_cases hax : a = x
    · subst hax
      simp only [eraseAll, ↓reduceIte, ih, List.mem_cons]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · intro ⟨h1, h2⟩
        rcases h1 with rfl | h1'
        · exact False.elim (h2 rfl)
        · exact ⟨h1', h2⟩
    · simp only [eraseAll, hax, ↓reduceIte, List.mem_cons, ih]
      constructor
      · intro h
        rcases h with rfl | ⟨h1, h2⟩
        · exact ⟨Or.inl rfl, hax⟩
        · exact ⟨Or.inr h1, h2⟩
      · intro ⟨h1, h2⟩
        rcases h1 with rfl | h1'
        · exact Or.inl rfl
        · exact Or.inr ⟨h1', h2⟩

private theorem eraseAll_length_le {α : Type} [DecidableEq α] (x : α) (U : List α) :
    (eraseAll x U).length ≤ U.length := by
  induction U with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    by_cases hax : a = x
    · simp only [eraseAll, hax, ↓reduceIte, List.length_cons]; omega
    · simp only [eraseAll, hax, ↓reduceIte, List.length_cons]; omega

private theorem eraseAll_length_lt {α : Type} [DecidableEq α] {x : α} {U : List α}
    (hx : x ∈ U) : (eraseAll x U).length < U.length := by
  induction U with
  | nil => cases hx
  | cons a as ih =>
    by_cases hax : a = x
    · subst hax
      simp only [eraseAll, ↓reduceIte, List.length_cons]
      have hle := eraseAll_length_le a as
      omega
    · have hx' : x ∈ as := by
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact False.elim (hax rfl)
        · exact hmem
      simp only [eraseAll, hax, ↓reduceIte, List.length_cons]
      have hlt := ih hx'
      omega

theorem nodup_pigeonhole {α : Type} [DecidableEq α] :
    ∀ (L U : List α), NoDup L → (∀ x ∈ L, x ∈ U) → L.length ≤ U.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, U, ⟨hx_not, hnd⟩, hsub => by
    have hxU : x ∈ U := hsub x (List.mem_cons_self ..)
    have hsub' : ∀ y ∈ xs, y ∈ eraseAll x U := by
      intro y hy
      rw [mem_eraseAll]
      refine ⟨hsub y (List.mem_cons_of_mem x hy), ?_⟩
      intro heq
      subst heq
      exact hx_not hy
    have hih := nodup_pigeonhole xs (eraseAll x U) hnd hsub'
    have hlt := eraseAll_length_lt hxU
    simp only [List.length_cons]
    omega

-- ── Enumeration of `Fin d` and `k`-Tuples ────────────────────────────────────

def finListAux (d : Nat) : (n : Nat) → n ≤ d → List (Fin d)
  | 0,     _ => []
  | n + 1, h => finListAux d n (by omega) ++ [⟨n, h⟩]

def allFin (d : Nat) : List (Fin d) :=
  finListAux d d (Nat.le_refl d)

private theorem finListAux_length (d n : Nat) (h : n ≤ d) :
    (finListAux d n h).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finListAux, List.length_append, List.length_singleton]
    rw [ih (by omega)]

theorem allFin_length (d : Nat) : (allFin d).length = d :=
  finListAux_length d d (Nat.le_refl d)

private theorem mem_finListAux {d n : Nat} (h : n ≤ d) (x : Fin d) :
    x ∈ finListAux d n h ↔ x.val < n := by
  induction n with
  | zero => simp [finListAux]
  | succ n ih =>
    simp only [finListAux, List.mem_append, List.mem_singleton, ih (by omega)]
    constructor
    · intro h1
      rcases h1 with hlt | heq
      · omega
      · subst heq; exact Nat.lt_succ_self n
    · intro hlt
      by_cases hlt' : x.val < n
      · exact Or.inl hlt'
      · right
        apply Fin.ext
        show x.val = n
        omega

theorem mem_allFin {d : Nat} (x : Fin d) : x ∈ allFin d :=
  (mem_finListAux (Nat.le_refl d) x).mpr x.isLt

private theorem nodup_append_singleton {α : Type} {xs : List α} {y : α}
    (hnd : NoDup xs) (hy : y ∉ xs) : NoDup (xs ++ [y]) := by
  induction xs with
  | nil => exact ⟨by simp, trivial⟩
  | cons a as ih =>
    rcases hnd with ⟨ha, hnd_as⟩
    refine ⟨?_, ih hnd_as (fun h => hy (List.mem_cons_of_mem a h))⟩
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact ha h1
    · simp only [List.mem_singleton] at h2
      subst h2
      exact hy (List.mem_cons_self ..)

private theorem finListAux_nodup (d n : Nat) (h : n ≤ d) : NoDup (finListAux d n h) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    apply nodup_append_singleton (ih (by omega))
    rw [mem_finListAux]
    exact Nat.lt_irrefl n

theorem allFin_nodup (d : Nat) : NoDup (allFin d) :=
  finListAux_nodup d d (Nat.le_refl d)

def allTuples (d : Nat) : Nat → List (List (Fin d))
  | 0     => [[]]
  | k + 1 => (allFin d).flatMap (fun x => (allTuples d k).map (fun t => x :: t))

theorem mem_allTuples {d k : Nat} {t : List (Fin d)} :
    t ∈ allTuples d k ↔ t.length = k := by
  induction k generalizing t with
  | zero =>
    simp [allTuples]
  | succ k ih =>
    simp only [allTuples, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, _, t', ht', rfl⟩
      simp [ih.mp ht']
    · intro hlen
      cases t with
      | nil => simp at hlen
      | cons x ts =>
        refine ⟨x, mem_allFin x, ts, ih.mpr (by simp at hlen; exact hlen), rfl⟩

private theorem nodup_map_inj {α β : Type} {f : α → β} {L : List α}
    (hnd : NoDup L) (hinj : ∀ a b, f a = f b → a = b) : NoDup (L.map f) := by
  induction L with
  | nil => trivial
  | cons x xs ih =>
    rcases hnd with ⟨hx, hnd'⟩
    refine ⟨?_, ih hnd'⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, heq⟩
    have hxy := hinj y x heq
    subst hxy
    exact hx hy

private theorem nodup_append {α : Type} {L₁ L₂ : List α}
    (h1 : NoDup L₁) (h2 : NoDup L₂) (hdisj : ∀ x ∈ L₁, x ∉ L₂) : NoDup (L₁ ++ L₂) := by
  induction L₁ with
  | nil => exact h2
  | cons a as ih =>
    rcases h1 with ⟨ha, h1'⟩
    refine ⟨?_, ih h1' (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
    intro hmem
    rcases List.mem_append.mp hmem with hm1 | hm2
    · exact ha hm1
    · exact hdisj a (List.mem_cons_self ..) hm2

theorem allTuples_nodup (d k : Nat) : NoDup (allTuples d k) := by
  induction k with
  | zero => exact ⟨by simp, trivial⟩
  | succ k ih =>
    change NoDup ((allFin d).flatMap (fun x => (allTuples d k).map (fun t => x :: t)))
    have hgen : ∀ (xs : List (Fin d)), NoDup xs →
        NoDup (xs.flatMap (fun x => (allTuples d k).map (fun t => x :: t))) := by
      intro xs hxs
      induction xs with
      | nil => trivial
      | cons x xs' ihx =>
        rcases hxs with ⟨hxnot, hxs'⟩
        simp only [List.flatMap_cons]
        apply nodup_append
        · exact nodup_map_inj ih (fun a b h => List.cons.inj h |>.2)
        · exact ihx hxs'
        · intro w hw1 hw2
          rcases List.mem_map.mp hw1 with ⟨t1, _, rfl⟩
          rcases List.mem_flatMap.mp hw2 with ⟨y, hy, hw2'⟩
          rcases List.mem_map.mp hw2' with ⟨t2, _, heq⟩
          have hxy : y = x := (List.cons.inj heq).1
          subst hxy
          exact hxnot hy
    exact hgen (allFin d) (allFin_nodup d)

-- ── List Sum & Injective Dominance ───────────────────────────────────────────

def listSum : List Nat → Nat
  | []      => 0
  | x :: xs => x + listSum xs

theorem listSum_append (xs ys : List Nat) :
    listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, Nat.add_assoc]

theorem listSum_flatMap {α β : Type} (L : List α) (f : α → List β) (g : β → Nat) :
    listSum ((L.flatMap f).map g) = listSum (L.map (fun x => listSum ((f x).map g))) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, listSum_append, List.map_cons, listSum, ih]

theorem listSum_mul_left (c : Nat) (L : List Nat) :
    c * listSum L = listSum (L.map (fun x => c * x)) := by
  induction L with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [listSum, List.map_cons, Nat.mul_add, ih]

theorem listSum_mul_right (L : List Nat) (c : Nat) :
    listSum L * c = listSum (L.map (fun x => x * c)) := by
  induction L with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [listSum, List.map_cons, Nat.add_mul, ih]

private theorem eraseAll_of_not_mem {α : Type} [DecidableEq α] {x : α} {L : List α}
    (hx : x ∉ L) : eraseAll x L = L := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    have hax : a ≠ x := fun h => hx (h ▸ List.mem_cons_self ..)
    have hx' : x ∉ as := fun h => hx (List.mem_cons_of_mem a h)
    simp only [eraseAll, hax, ↓reduceIte, ih hx']

private theorem listSum_eraseAll_split {α : Type} [DecidableEq α] (L : List α) (y : α) (g : α → Nat)
    (hnd : NoDup L) (hy : y ∈ L) :
    listSum (L.map g) = g y + listSum ((eraseAll y L).map g) := by
  induction L with
  | nil => cases hy
  | cons a as ih =>
    rcases hnd with ⟨ha_not, hnd_as⟩
    by_cases hay : a = y
    · subst hay
      simp only [eraseAll, ↓reduceIte, List.map_cons, listSum, eraseAll_of_not_mem ha_not]
    · have hy' : y ∈ as := by
        rcases List.mem_cons.mp hy with rfl | hmem
        · exact False.elim (hay rfl)
        · exact hmem
      simp only [eraseAll, hay, ↓reduceIte, List.map_cons, listSum]
      rw [ih hnd_as hy']
      omega

private theorem nodup_eraseAll {α : Type} [DecidableEq α] (x : α) {L : List α} (hnd : NoDup L) :
    NoDup (eraseAll x L) := by
  induction L with
  | nil => trivial
  | cons a as ih =>
    rcases hnd with ⟨ha, hnd_as⟩
    by_cases hax : a = x
    · simp only [eraseAll, hax, ↓reduceIte]
      exact ih hnd_as
    · simp only [eraseAll, hax, ↓reduceIte]
      refine ⟨?_, ih hnd_as⟩
      intro hmem
      exact ha (mem_eraseAll.mp hmem).1

theorem listSum_le_of_inj {α β : Type} [DecidableEq β]
    (L₁ : List α) (L₂ : List β) (f : α → β) (g₁ : α → Nat) (g₂ : β → Nat)
    (hnd₁ : NoDup L₁) (hnd₂ : NoDup L₂)
    (hinj : ∀ x ∈ L₁, ∀ y ∈ L₁, f x = f y → x = y)
    (hmem : ∀ x ∈ L₁, f x ∈ L₂)
    (hle : ∀ x ∈ L₁, g₁ x ≤ g₂ (f x)) :
    listSum (L₁.map g₁) ≤ listSum (L₂.map g₂) := by
  induction L₁ generalizing L₂ with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rcases hnd₁ with ⟨hx_not, hnd_xs⟩
    have hfx : f x ∈ L₂ := hmem x (List.mem_cons_self ..)
    have hsplit := listSum_eraseAll_split L₂ (f x) g₂ hnd₂ hfx
    have hnd₂' : NoDup (eraseAll (f x) L₂) := nodup_eraseAll _ hnd₂
    have hsub' : ∀ y ∈ xs, f y ∈ eraseAll (f x) L₂ := by
      intro y hy
      rw [mem_eraseAll]
      refine ⟨hmem y (List.mem_cons_of_mem x hy), ?_⟩
      intro heq
      have hyx := hinj y (List.mem_cons_of_mem x hy) x (List.mem_cons_self ..) heq
      subst hyx
      exact hx_not hy
    have hih := ih (eraseAll (f x) L₂) hnd_xs hnd₂'
      (fun a ha b hb h => hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) h)
      hsub'
      (fun a ha => hle a (List.mem_cons_of_mem x ha))
    have hgx := hle x (List.mem_cons_self ..)
    simp only [List.map_cons, listSum]
    rw [hsplit]
    omega

-- ── Arctic Natural Semiring `(Option Nat, max, +)` ───────────────────────────

def aAdd : Option Nat → Option Nat → Option Nat
  | none,   y      => y
  | x,      none   => x
  | some a, some b => some (max a b)

def aMul : Option Nat → Option Nat → Option Nat
  | some a, some b => some (a + b)
  | _,      _      => none

def aLe : Option Nat → Option Nat → Prop
  | none,   _      => True
  | some _, none   => False
  | some a, some b => a ≤ b

theorem aLe_refl (x : Option Nat) : aLe x x := by
  cases x <;> simp [aLe]

theorem aLe_trans {x y z : Option Nat} (h1 : aLe x y) (h2 : aLe y z) : aLe x z := by
  cases x <;> cases y <;> cases z <;> simp [aLe] at h1 h2 ⊢ <;> omega

theorem aAdd_le_left (x y : Option Nat) : aLe x (aAdd x y) := by
  cases x <;> cases y <;> simp [aAdd, aLe] <;> omega

theorem aAdd_le_right (x y : Option Nat) : aLe y (aAdd x y) := by
  cases x <;> cases y <;> simp [aAdd, aLe] <;> omega

theorem aAdd_lub {x y z : Option Nat} (h1 : aLe x z) (h2 : aLe y z) : aLe (aAdd x y) z := by
  cases x <;> cases y <;> cases z <;> simp [aAdd, aLe] at h1 h2 ⊢ <;> omega

theorem aAdd_assoc (x y z : Option Nat) : aAdd (aAdd x y) z = aAdd x (aAdd y z) := by
  cases x <;> cases y <;> cases z <;> simp [aAdd] <;> omega

theorem aAdd_none_right (x : Option Nat) : aAdd x none = x := by
  cases x <;> rfl

theorem aMul_assoc (x y z : Option Nat) : aMul (aMul x y) z = aMul x (aMul y z) := by
  cases x <;> cases y <;> cases z <;> simp [aMul, Nat.add_assoc]

theorem aMul_aAdd_left (c x y : Option Nat) : aMul c (aAdd x y) = aAdd (aMul c x) (aMul c y) := by
  cases c <;> cases x <;> cases y <;> simp [aMul, aAdd] <;> omega

theorem aMul_aAdd_right (x y c : Option Nat) : aMul (aAdd x y) c = aAdd (aMul x c) (aMul y c) := by
  cases c <;> cases x <;> cases y <;> simp [aMul, aAdd] <;> omega

theorem aMul_le_aMul {a b c d : Option Nat} (h1 : aLe a b) (h2 : aLe c d) :
    aLe (aMul a c) (aMul b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [aMul, aLe] at h1 h2 ⊢ <;> omega

def listMax : List (Option Nat) → Option Nat
  | []      => none
  | x :: xs => aAdd x (listMax xs)

theorem listMax_append (xs ys : List (Option Nat)) :
    listMax (xs ++ ys) = aAdd (listMax xs) (listMax ys) := by
  induction xs with
  | nil => simp [listMax, aAdd]
  | cons x xs ih => simp [listMax, ih, aAdd_assoc]

theorem listMax_flatMap {α β : Type} (L : List α) (f : α → List β) (g : β → Option Nat) :
    listMax ((L.flatMap f).map g) = listMax (L.map (fun x => listMax ((f x).map g))) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, listMax_append, List.map_cons, listMax, ih]

theorem listMax_aMul_left (c : Option Nat) (L : List (Option Nat)) :
    aMul c (listMax L) = listMax (L.map (fun x => aMul c x)) := by
  induction L with
  | nil => cases c <;> rfl
  | cons x xs ih =>
    simp only [listMax, List.map_cons, aMul_aAdd_left, ih]

theorem listMax_aMul_right (L : List (Option Nat)) (c : Option Nat) :
    aMul (listMax L) c = listMax (L.map (fun x => aMul x c)) := by
  induction L with
  | nil => cases c <;> rfl
  | cons x xs ih =>
    simp only [listMax, List.map_cons, aMul_aAdd_right, ih]

theorem le_listMax_of_mem {α : Type} {x : α} {L : List α} (g : α → Option Nat) (hx : x ∈ L) :
    aLe (g x) (listMax (L.map g)) := by
  induction L with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.map_cons, listMax]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact aAdd_le_left _ _
    · exact aLe_trans (ih hmem) (aAdd_le_right _ _)

theorem listMax_le_of_map {α β : Type} (L₁ : List α) (L₂ : List β) (f : α → β)
    (g₁ : α → Option Nat) (g₂ : β → Option Nat)
    (hmem : ∀ x ∈ L₁, f x ∈ L₂)
    (hle : ∀ x ∈ L₁, aLe (g₁ x) (g₂ (f x))) :
    aLe (listMax (L₁.map g₁)) (listMax (L₂.map g₂)) := by
  induction L₁ with
  | nil => trivial
  | cons x xs ih =>
    simp only [List.map_cons, listMax]
    apply aAdd_lub
    · exact aLe_trans (hle x (List.mem_cons_self ..)) (le_listMax_of_mem g₂ (hmem x (List.mem_cons_self ..)))
    · exact ih (fun y hy => hmem y (List.mem_cons_of_mem x hy))
               (fun y hy => hle y (List.mem_cons_of_mem x hy))

-- ── Structural First-Repeat Decomposition & Cycle Pumping ────────────────────

def repeatList {α : Type} : Nat → List α → List α
  | 0,     _  => []
  | r + 1, xs => xs ++ repeatList r xs

theorem repeatList_length {α : Type} (r : Nat) (xs : List α) :
    (repeatList r xs).length = r * xs.length := by
  induction r with
  | zero => simp [repeatList]
  | succ r ih =>
    simp only [repeatList, List.length_append, ih, Nat.succ_mul]
    omega

/-- Scan left-to-right maintaining distinct prefix `acc` in original order.
    Returns `some (pre, c, cyc, suf)` on the VERY FIRST repeated element `c`. -/
def splitBefore {α : Type} [DecidableEq α] (c : α) : List α → List α × List α
  | [] => ([], [])
  | x :: xs =>
    if x = c then ([], xs)
    else let (p, q) := splitBefore c xs; (x :: p, q)

private theorem splitBefore_spec {α : Type} [DecidableEq α] {c : α} {xs : List α}
    (hc : c ∈ xs) :
    let pq := splitBefore c xs
    xs = pq.1 ++ [c] ++ pq.2 ∧ c ∉ pq.1 := by
  induction xs with
  | nil => cases hc
  | cons x xs ih =>
    by_cases hxc : x = c
    · subst hxc
      simp [splitBefore]
    · have hc' : c ∈ xs := by
        rcases List.mem_cons.mp hc with rfl | hm
        · exact False.elim (hxc rfl)
        · exact hm
      obtain ⟨heq, hnot⟩ := ih hc'
      simp only [splitBefore, hxc, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · simp only [List.cons_append]
        exact congrArg (x :: ·) heq
      · intro hmem
        rcases List.mem_cons.mp hmem with rfl | hm
        · exact hxc rfl
        · exact hnot hm

private theorem splitBefore_unique {α : Type} [DecidableEq α] {c : α} {p q : List α}
    (hp : c ∉ p) : splitBefore c (p ++ [c] ++ q) = (p, q) := by
  induction p with
  | nil => simp [splitBefore]
  | cons x xs ih =>
    have hxc : x ≠ c := fun h => hp (h ▸ List.mem_cons_self ..)
    have hnot : c ∉ xs := fun h => hp (List.mem_cons_of_mem x h)
    simp only [List.cons_append, splitBefore, hxc, ↓reduceIte]
    rw [ih hnot]

def findFirstRepeatAux {α : Type} [DecidableEq α] (acc : List α) :
    List α → Option (List α × α × List α × List α)
  | [] => none
  | x :: xs =>
    if x ∈ acc then
      let (pre, cyc) := splitBefore x acc
      some (pre, x, cyc, xs)
    else
      findFirstRepeatAux (acc ++ [x]) xs

def findFirstRepeat {α : Type} [DecidableEq α] (w : List α) :
    Option (List α × α × List α × List α) :=
  findFirstRepeatAux [] w

private theorem findFirstRepeatAux_none_imp_nodup {α : Type} [DecidableEq α] :
    ∀ (acc rest : List α), NoDup acc → findFirstRepeatAux acc rest = none → NoDup (acc ++ rest)
  | acc, [], hacc, _ => by simpa using hacc
  | acc, x :: xs, hacc, hnone => by
    simp only [findFirstRepeatAux] at hnone
    by_cases hmem : x ∈ acc
    · simp [hmem] at hnone
    · simp [hmem] at hnone
      have hacc' : NoDup (acc ++ [x]) := nodup_append_singleton hacc hmem
      have hih := findFirstRepeatAux_none_imp_nodup (acc ++ [x]) xs hacc' hnone
      simpa [List.append_assoc] using hih

private theorem findFirstRepeatAux_spec {α : Type} [DecidableEq α] :
    ∀ (acc rest : List α) {pre cyc suf : List α} {c : α},
      NoDup acc →
      findFirstRepeatAux acc rest = some (pre, c, cyc, suf) →
      acc ++ rest = pre ++ [c] ++ cyc ++ [c] ++ suf ∧ NoDup (pre ++ [c] ++ cyc)
  | acc, [], _, _, _, _, _, h => by simp [findFirstRepeatAux] at h
  | acc, x :: xs, pre, cyc, suf, c, hacc, h => by
    simp only [findFirstRepeatAux] at h
    by_cases hmem : x ∈ acc
    · simp only [hmem, ↓reduceIte] at h
      have hsb := splitBefore_spec hmem
      rcases hsb with ⟨heq_acc, _⟩
      generalize hpq : splitBefore x acc = pq at h heq_acc
      injection h with htuple
      cases htuple
      refine ⟨?_, ?_⟩
      · rw [heq_acc]
        simp [List.append_assoc]
      · rw [← heq_acc]
        exact hacc
    · simp only [hmem, ↓reduceIte] at h
      have hacc' : NoDup (acc ++ [x]) := nodup_append_singleton hacc hmem
      have hih := findFirstRepeatAux_spec (acc ++ [x]) xs hacc' h
      simpa [List.append_assoc] using hih

private theorem not_mem_left_of_nodup_append {α : Type} :
    ∀ (xs ys : List α) (c : α), NoDup (xs ++ c :: ys) → c ∉ xs
  | [], _, _, _ => by simp
  | a :: as, ys, c, hnd => by
    simp only [List.cons_append] at hnd
    rcases hnd with ⟨ha, hnd'⟩
    intro hmem
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact ha (by simp)
    · exact not_mem_left_of_nodup_append as ys c hnd' hmem'

private theorem findFirstRepeatAux_exact {α : Type} [DecidableEq α] :
    ∀ (acc rem : List α) (pre cyc suf : List α) (c : α),
      acc ++ rem = pre ++ [c] ++ cyc →
      NoDup (pre ++ [c] ++ cyc) →
      findFirstRepeatAux acc (rem ++ [c] ++ suf) = some (pre, c, cyc, suf)
  | acc, [], pre, cyc, suf, c, heq, hnd => by
    have hacc : acc = pre ++ [c] ++ cyc := by simpa using heq
    subst hacc
    have hc_in : c ∈ pre ++ [c] ++ cyc := by simp
    have hc_not_pre : c ∉ pre :=
      not_mem_left_of_nodup_append pre cyc c (by simpa [List.append_assoc] using hnd)
    simp only [List.nil_append, List.cons_append, findFirstRepeatAux, hc_in, ↓reduceIte]
    rw [splitBefore_unique hc_not_pre]
  | acc, x :: xs, pre, cyc, suf, c, heq, hnd => by
    have hnd_accx : NoDup (acc ++ x :: xs) := by rw [heq]; exact hnd
    have hx_not_acc : x ∉ acc := not_mem_left_of_nodup_append acc xs x hnd_accx
    simp only [List.cons_append, findFirstRepeatAux, hx_not_acc, ↓reduceIte]
    have heq' : (acc ++ [x]) ++ xs = pre ++ [c] ++ cyc := by
      simpa [List.append_assoc] using heq
    exact findFirstRepeatAux_exact (acc ++ [x]) xs pre cyc suf c heq' hnd

theorem findFirstRepeat_exact {α : Type} [DecidableEq α]
    (pre cyc suf : List α) (c : α) (hnd : NoDup (pre ++ [c] ++ cyc)) :
    findFirstRepeat (pre ++ [c] ++ cyc ++ [c] ++ suf) = some (pre, c, cyc, suf) := by
  have h := findFirstRepeatAux_exact [] (pre ++ [c] ++ cyc) pre cyc suf c rfl hnd
  simpa [findFirstRepeat, List.append_assoc] using h

theorem findFirstRepeat_some_of_len_gt {d : Nat} (w : List (Fin d)) (hlen : d < w.length) :
    ∃ pre c cyc suf, findFirstRepeat w = some (pre, c, cyc, suf) ∧
      w = pre ++ [c] ++ cyc ++ [c] ++ suf ∧
      NoDup (pre ++ [c] ++ cyc) ∧
      cyc.length + 1 ≤ d := by
  cases hfr : findFirstRepeat w with
  | none =>
    have hnd : NoDup w := by
      have h := findFirstRepeatAux_none_imp_nodup [] w trivial hfr
      simpa using h
    have hle := nodup_pigeonhole w (allFin d) hnd (fun x _ => mem_allFin x)
    rw [allFin_length] at hle
    omega
  | some res =>
    rcases res with ⟨pre, c, cyc, suf⟩
    have ⟨heq, hnd⟩ := findFirstRepeatAux_spec [] w trivial hfr
    simp only [List.nil_append] at heq
    have hle := nodup_pigeonhole (pre ++ [c] ++ cyc) (allFin d) hnd (fun x _ => mem_allFin x)
    rw [allFin_length] at hle
    simp only [List.length_append, List.length_singleton] at hle
    exact ⟨pre, c, cyc, suf, rfl, heq, hnd, by omega⟩

-- ── Cycle-Pumping Map on Walks (Injective + Length `k + d!`) ─────────────────

def pumpWalk (d : Nat) (w : List (Fin d)) : List (Fin d) :=
  match findFirstRepeat w with
  | none => w
  | some (pre, c, cyc, suf) =>
    let l := cyc.length + 1
    let r := fact d / l
    pre ++ [c] ++ cyc ++ [c] ++ repeatList r (cyc ++ [c]) ++ suf

theorem pumpWalk_spec {d : Nat} (w : List (Fin d)) (hlen : d < w.length) :
    ∃ pre c cyc suf r,
      w = pre ++ [c] ++ cyc ++ [c] ++ suf ∧
      NoDup (pre ++ [c] ++ cyc) ∧
      1 ≤ r ∧ r * (cyc.length + 1) = fact d ∧
      pumpWalk d w = pre ++ [c] ++ cyc ++ [c] ++ repeatList r (cyc ++ [c]) ++ suf := by
  obtain ⟨pre, c, cyc, suf, hfr, heq, hnd, hcyc⟩ := findFirstRepeat_some_of_len_gt w hlen
  obtain ⟨r, hr1, hrmul⟩ := dvd_fact (d := d) (l := cyc.length + 1) (by omega) hcyc
  have hdiv : fact d / (cyc.length + 1) = r := by
    rw [← hrmul]
    exact Nat.mul_div_cancel r (by omega)
  refine ⟨pre, c, cyc, suf, r, heq, hnd, hr1, hrmul, ?_⟩
  simp only [pumpWalk, hfr, hdiv]

theorem pumpWalk_length {d : Nat} (w : List (Fin d)) (hlen : d < w.length) :
    (pumpWalk d w).length = w.length + fact d := by
  obtain ⟨pre, c, cyc, suf, r, heq, _, _, hrmul, hpump⟩ := pumpWalk_spec w hlen
  rw [hpump, heq]
  simp only [List.length_append, List.length_singleton, repeatList_length]
  omega

theorem pumpWalk_inj {d : Nat} {w₁ w₂ : List (Fin d)}
    (h1 : d < w₁.length) (h2 : d < w₂.length)
    (heq : pumpWalk d w₁ = pumpWalk d w₂) : w₁ = w₂ := by
  obtain ⟨p1, c1, cyc1, s1, r1, hw1, hnd1, _, _, hp1⟩ := pumpWalk_spec w₁ h1
  obtain ⟨p2, c2, cyc2, s2, r2, hw2, hnd2, _, _, hp2⟩ := pumpWalk_spec w₂ h2
  have hf1 : findFirstRepeat (pumpWalk d w₁) =
      some (p1, c1, cyc1, repeatList r1 (cyc1 ++ [c1]) ++ s1) := by
    rw [hp1]
    simpa [List.append_assoc] using
      findFirstRepeat_exact p1 cyc1 (repeatList r1 (cyc1 ++ [c1]) ++ s1) c1 hnd1
  have hf2 : findFirstRepeat (pumpWalk d w₂) =
      some (p2, c2, cyc2, repeatList r2 (cyc2 ++ [c2]) ++ s2) := by
    rw [hp2]
    simpa [List.append_assoc] using
      findFirstRepeat_exact p2 cyc2 (repeatList r2 (cyc2 ++ [c2]) ++ s2) c2 hnd2
  rw [heq] at hf1
  rw [hf1] at hf2
  injection hf2 with ht
  have hp_eq : p1 = p2 := (Prod.mk.inj ht).1
  have ht2 := (Prod.mk.inj ht).2
  have hc_eq : c1 = c2 := (Prod.mk.inj ht2).1
  have ht3 := (Prod.mk.inj ht2).2
  have hcyc_eq : cyc1 = cyc2 := (Prod.mk.inj ht3).1
  have hs_eq : repeatList r1 (cyc1 ++ [c1]) ++ s1 = repeatList r2 (cyc2 ++ [c2]) ++ s2 := (Prod.mk.inj ht3).2
  subst hp_eq hc_eq hcyc_eq
  have hr_eq : r1 = r2 := by
    obtain ⟨_, _, _, _, _, _, _, _, hrm1, _⟩ := pumpWalk_spec w₁ h1
    have h1' : findFirstRepeat w₁ = some (p1, c1, cyc1, s1) := by
      rw [hw1]; exact findFirstRepeat_exact p1 cyc1 s1 c1 hnd1
    have h2' : findFirstRepeat w₂ = some (p1, c1, cyc1, s2) := by
      rw [hw2]; exact findFirstRepeat_exact p1 cyc1 s2 c1 hnd2
    have hmul1 : r1 * (cyc1.length + 1) = fact d := by
      have hp1' : (pumpWalk d w₁).length = w₁.length + fact d := pumpWalk_length w₁ h1
      rw [hp1, hw1] at hp1'
      simp only [List.length_append, List.length_singleton, repeatList_length] at hp1'
      omega
    have hmul2 : r2 * (cyc1.length + 1) = fact d := by
      have hp2' : (pumpWalk d w₂).length = w₂.length + fact d := pumpWalk_length w₂ h2
      rw [hp2, hw2] at hp2'
      simp only [List.length_append, List.length_singleton, repeatList_length] at hp2'
      omega
    have hpos : 0 < cyc1.length + 1 := by omega
    exact Nat.eq_of_mul_eq_mul_right hpos (hmul1.trans hmul2.symm)
  subst hr_eq
  have hs : s1 = s2 := List.append_cancel_left hs_eq
  rw [hw1, hw2, hs]

-- ── Matrix Powers = Walk Sums (Natural) and Walk Maxima (Arctic) ─────────────

abbrev Mat (d : Nat) := Fin d → Fin d → Nat
abbrev AMat (d : Nat) := Fin d → Fin d → Option Nat

def finSum {d : Nat} (f : Fin d → Nat) : Nat :=
  listSum ((allFin d).map f)

def matMul {d : Nat} (A B : Mat d) : Mat d :=
  fun i j => finSum (fun k => A i k * B k j)

def matId {d : Nat} : Mat d :=
  fun i j => if i = j then 1 else 0

def matPow {d : Nat} (A : Mat d) : Nat → Mat d
  | 0     => matId
  | k + 1 => matMul A (matPow A k)

def finMax {d : Nat} (f : Fin d → Option Nat) : Option Nat :=
  listMax ((allFin d).map f)

def aMatMul {d : Nat} (A B : AMat d) : AMat d :=
  fun i j => finMax (fun k => aMul (A i k) (B k j))

def aMatId {d : Nat} : AMat d :=
  fun i j => if i = j then some 0 else none

def aMatPow {d : Nat} (A : AMat d) : Nat → AMat d
  | 0     => aMatId
  | k + 1 => aMatMul A (aMatPow A k)

/-- Edge-weight product of a vertex list `w`. -/
def walkProd {d : Nat} (A : Mat d) : List (Fin d) → Nat
  | []           => 1
  | [_]          => 1
  | x :: y :: xs => A x y * walkProd A (y :: xs)

/-- Edge-weight sum (arctic product) of a vertex list `w`. -/
def aWalkSum {d : Nat} (A : AMat d) : List (Fin d) → Option Nat
  | []           => some 0
  | [_]          => some 0
  | x :: y :: xs => aMul (A x y) (aWalkSum A (y :: xs))

theorem walkProd_split {d : Nat} (A : Mat d) (xs ys : List (Fin d)) (c : Fin d) :
    walkProd A (xs ++ [c] ++ ys) = walkProd A (xs ++ [c]) * walkProd A (c :: ys) := by
  induction xs with
  | nil => simp [walkProd]
  | cons x xs ih =>
    cases xs with
    | nil => simp [walkProd]
    | cons x' xs' =>
      simp only [List.cons_append, walkProd] at ih ⊢
      rw [ih, Nat.mul_assoc]

theorem aWalkSum_split {d : Nat} (A : AMat d) (xs ys : List (Fin d)) (c : Fin d) :
    aWalkSum A (xs ++ [c] ++ ys) = aMul (aWalkSum A (xs ++ [c])) (aWalkSum A (c :: ys)) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, List.cons_append, aWalkSum]
    cases aWalkSum A (c :: ys) <;> simp [aMul]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.cons_append, List.nil_append, aWalkSum]
      cases A x c <;> simp [aMul]
    | cons x' xs' =>
      simp only [List.cons_append, aWalkSum] at ih ⊢
      rw [ih, aMul_assoc]

private theorem walkProd_repeat_ge {d : Nat} (A : Mat d) (c : Fin d) (cyc suf : List (Fin d)) (r : Nat)
    (hcyc : 1 ≤ walkProd A ([c] ++ cyc ++ [c])) :
    walkProd A (c :: suf) ≤ walkProd A ([c] ++ repeatList r (cyc ++ [c]) ++ suf) := by
  induction r with
  | zero =>
    simp [repeatList]
  | succ r ih =>
    have hstep : [c] ++ repeatList (r + 1) (cyc ++ [c]) ++ suf =
        ([c] ++ cyc) ++ [c] ++ (repeatList r (cyc ++ [c]) ++ suf) := by
      simp [repeatList, List.append_assoc]
    rw [hstep, walkProd_split]
    have hmul : walkProd A (c :: (repeatList r (cyc ++ [c]) ++ suf)) ≤
        walkProd A (([c] ++ cyc) ++ [c]) * walkProd A (c :: (repeatList r (cyc ++ [c]) ++ suf)) :=
      Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le Nat.zero_lt_one (by simpa [List.append_assoc] using hcyc))
    exact Nat.le_trans ih (by simpa [List.append_assoc] using hmul)

private theorem aWalkSum_repeat_ge {d : Nat} (A : AMat d) (c : Fin d) (cyc suf : List (Fin d)) (r : Nat)
    (hcyc : ∃ v, aWalkSum A ([c] ++ cyc ++ [c]) = some v) :
    aLe (aWalkSum A (c :: suf)) (aWalkSum A ([c] ++ repeatList r (cyc ++ [c]) ++ suf)) := by
  obtain ⟨v, hv⟩ := hcyc
  induction r with
  | zero =>
    simp [repeatList]; exact aLe_refl _
  | succ r ih =>
    have hstep : [c] ++ repeatList (r + 1) (cyc ++ [c]) ++ suf =
        ([c] ++ cyc) ++ [c] ++ (repeatList r (cyc ++ [c]) ++ suf) := by
      simp [repeatList, List.append_assoc]
    rw [hstep, aWalkSum_split]
    have hv' : aWalkSum A (([c] ++ cyc) ++ [c]) = some v := by
      simpa [List.append_assoc] using hv
    rw [hv']
    have h1 : aLe (aWalkSum A ([c] ++ repeatList r (cyc ++ [c]) ++ suf))
        (aMul (some v) (aWalkSum A (c :: (repeatList r (cyc ++ [c]) ++ suf)))) := by
      have heq : [c] ++ repeatList r (cyc ++ [c]) ++ suf = c :: (repeatList r (cyc ++ [c]) ++ suf) := by
        simp
      rw [heq]
      cases aWalkSum A (c :: (repeatList r (cyc ++ [c]) ++ suf)) with
      | none => trivial
      | some w => simp [aMul, aLe]
    exact aLe_trans ih h1

theorem walkProd_pump_ge {d : Nat} (A : Mat d) (w : List (Fin d)) (hlen : d < w.length) :
    walkProd A w ≤ walkProd A (pumpWalk d w) := by
  obtain ⟨pre, c, cyc, suf, r, hw, _, _, _, hpump⟩ := pumpWalk_spec w hlen
  by_cases h0 : walkProd A w = 0
  · rw [h0]; exact Nat.zero_le _
  · have hpos : 1 ≤ walkProd A w := by omega
    rw [hw] at hpos
    have hsplit_w : walkProd A (pre ++ [c] ++ cyc ++ [c] ++ suf) =
        walkProd A (pre ++ [c]) * (walkProd A ([c] ++ cyc ++ [c]) * walkProd A (c :: suf)) := by
      have h1 : pre ++ [c] ++ cyc ++ [c] ++ suf = pre ++ [c] ++ (cyc ++ [c] ++ suf) := by
        simp [List.append_assoc]
      rw [h1, walkProd_split]
      have h2 : c :: (cyc ++ [c] ++ suf) = ([c] ++ cyc) ++ [c] ++ suf := by
        simp [List.append_assoc]
      rw [h2, walkProd_split]
    rw [hsplit_w] at hpos
    have hcyc_pos : 1 ≤ walkProd A ([c] ++ cyc ++ [c]) := by
      cases hcv : walkProd A ([c] ++ cyc ++ [c]) with
      | zero => rw [hcv] at hpos; simp at hpos
      | succ _ => omega
    have hsplit_p : walkProd A (pumpWalk d w) =
        walkProd A (pre ++ [c]) * (walkProd A ([c] ++ cyc ++ [c]) *
          walkProd A ([c] ++ repeatList r (cyc ++ [c]) ++ suf)) := by
      rw [hpump]
      have h1 : pre ++ [c] ++ cyc ++ [c] ++ repeatList r (cyc ++ [c]) ++ suf =
          pre ++ [c] ++ (cyc ++ [c] ++ (repeatList r (cyc ++ [c]) ++ suf)) := by
        simp [List.append_assoc]
      rw [h1, walkProd_split]
      have h2 : c :: (cyc ++ [c] ++ (repeatList r (cyc ++ [c]) ++ suf)) =
          ([c] ++ cyc) ++ [c] ++ (repeatList r (cyc ++ [c]) ++ suf) := by
        simp [List.append_assoc]
      rw [h2, walkProd_split]
      rfl
    rw [hsplit_p, hw, hsplit_w]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (walkProd_repeat_ge A c cyc suf r hcyc_pos))

theorem aWalkSum_pump_ge {d : Nat} (A : AMat d) (w : List (Fin d)) (hlen : d < w.length) :
    aLe (aWalkSum A w) (aWalkSum A (pumpWalk d w)) := by
  obtain ⟨pre, c, cyc, suf, r, hw, _, _, _, hpump⟩ := pumpWalk_spec w hlen
  have hsplit_w : aWalkSum A (pre ++ [c] ++ cyc ++ [c] ++ suf) =
      aMul (aWalkSum A (pre ++ [c])) (aMul (aWalkSum A ([c] ++ cyc ++ [c])) (aWalkSum A (c :: suf))) := by
    have h1 : pre ++ [c] ++ cyc ++ [c] ++ suf = pre ++ [c] ++ (cyc ++ [c] ++ suf) := by
      simp [List.append_assoc]
    rw [h1, aWalkSum_split]
    have h2 : c :: (cyc ++ [c] ++ suf) = ([c] ++ cyc) ++ [c] ++ suf := by
      simp [List.append_assoc]
    rw [h2, aWalkSum_split]
  have hsplit_p : aWalkSum A (pumpWalk d w) =
      aMul (aWalkSum A (pre ++ [c])) (aMul (aWalkSum A ([c] ++ cyc ++ [c]))
        (aWalkSum A ([c] ++ repeatList r (cyc ++ [c]) ++ suf))) := by
    rw [hpump]
    have h1 : pre ++ [c] ++ cyc ++ [c] ++ repeatList r (cyc ++ [c]) ++ suf =
        pre ++ [c] ++ (cyc ++ [c] ++ (repeatList r (cyc ++ [c]) ++ suf)) := by
      simp [List.append_assoc]
    rw [h1, aWalkSum_split]
    have h2 : c :: (cyc ++ [c] ++ (repeatList r (cyc ++ [c]) ++ suf)) =
        ([c] ++ cyc) ++ [c] ++ (repeatList r (cyc ++ [c]) ++ suf) := by
      simp [List.append_assoc]
    rw [h2, aWalkSum_split]
    rfl
  rw [hsplit_p, hw, hsplit_w]
  cases hcv : aWalkSum A ([c] ++ cyc ++ [c]) with
  | none =>
    cases aWalkSum A (pre ++ [c]) <;> simp [aMul, aLe]
  | some v =>
    apply aMul_le_aMul (aLe_refl _)
    apply aMul_le_aMul (aLe_refl _)
    exact aWalkSum_repeat_ge A c cyc suf r ⟨v, hcv⟩

-- ── Connecting `matPow` / `aMatPow` to `walkProd` / `aWalkSum` ───────────────

private theorem finSum_eq_single {d : Nat} (f : Fin d → Nat) (v : Fin d)
    (hzero : ∀ k, k ≠ v → f k = 0) : finSum f = f v := by
  have hgen : ∀ (L : List (Fin d)), NoDup L →
      listSum (L.map f) = if v ∈ L then f v else 0 := by
    intro L hnd
    induction L with
    | nil => simp [listSum]
    | cons a as ih =>
      rcases hnd with ⟨ha, hnd'⟩
      simp only [List.map_cons, listSum, ih hnd']
      by_cases hav : a = v
      · subst hav
        simp [ha]
      · simp [Ne.symm hav, hzero a hav]
  have h := hgen (allFin d) (allFin_nodup d)
  simpa [finSum, mem_allFin v] using h

private theorem finMax_eq_single {d : Nat} (f : Fin d → Option Nat) (v : Fin d)
    (hnone : ∀ k, k ≠ v → f k = none) : finMax f = f v := by
  have hgen : ∀ (L : List (Fin d)),
      listMax (L.map f) = if v ∈ L then f v else none := by
    intro L
    induction L with
    | nil => simp [listMax]
    | cons a as ih =>
      simp only [List.map_cons, listMax, ih]
      by_cases hav : a = v
      · subst hav
        by_cases hv : a ∈ as
        · simp only [hv, ↓reduceIte, List.mem_cons, true_or]
          cases f a <;> simp [aAdd]
        · simp only [hv, ↓reduceIte, List.mem_cons, true_or]
          exact aAdd_none_right _
      · simp [Ne.symm hav, hnone a hav, aAdd]
  have h := hgen (allFin d)
  simpa [finMax, mem_allFin v] using h

theorem matPow_eq_walkSum {d : Nat} (A : Mat d) (k : Nat) (u v : Fin d) :
    matPow A (k + 1) u v =
      listSum ((allTuples d k).map (fun mid => walkProd A (u :: (mid ++ [v])))) := by
  induction k generalizing u with
  | zero =>
    simp only [matPow, matMul, allTuples, List.map_cons, List.map_nil, List.nil_append,
      listSum, Nat.add_zero]
    rw [finSum_eq_single _ v]
    · simp [matId, walkProd]
    · intro k hkv; simp [matId, hkv]
  | succ k ih =>
    change finSum (fun x => A u x * matPow A (k + 1) x v) = _
    simp only [finSum, allTuples]
    rw [listSum_flatMap]
    congr 1
    apply List.map_congr_left
    intro x _
    rw [ih x, listSum_mul_left, List.map_map, List.map_map]
    rfl

theorem aMatPow_eq_walkMax {d : Nat} (A : AMat d) (k : Nat) (u v : Fin d) :
    aMatPow A (k + 1) u v =
      listMax ((allTuples d k).map (fun mid => aWalkSum A (u :: (mid ++ [v])))) := by
  induction k generalizing u with
  | zero =>
    simp only [aMatPow, aMatMul, allTuples, List.map_cons, List.map_nil, List.nil_append,
      listMax, aAdd_none_right]
    rw [finMax_eq_single _ v]
    · cases h : A u v <;> simp [aMatId, aMul, aWalkSum, h]
    · intro k hkv; cases A u k <;> simp [aMatId, hkv, aMul]
  | succ k ih =>
    change finMax (fun x => aMul (A u x) (aMatPow A (k + 1) x v)) = _
    simp only [finMax, allTuples]
    rw [listMax_flatMap]
    congr 1
    apply List.map_congr_left
    intro x _
    rw [ih x, listMax_aMul_left, List.map_map, List.map_map]
    rfl

-- ── Strip Endpoints From `pumpWalk` to Map `allTuples d k → allTuples d (k + d!)`

private theorem getLast?_append_ne {α : Type} :
    ∀ (xs : List α) {ys : List α}, ys ≠ [] → (xs ++ ys).getLast? = ys.getLast?
  | [], _, _ => rfl
  | [x], ys, hy => by
    cases ys with
    | nil => exact False.elim (hy rfl)
    | cons y ys' => simp
  | x :: x' :: xs', ys, hy => by
    have ih := getLast?_append_ne (x' :: xs') hy
    simpa [List.cons_append] using ih

private theorem getLast?_append_singleton {α : Type} (xs : List α) (v : α) :
    (xs ++ [v]).getLast? = some v := by
  rw [getLast?_append_ne xs (List.cons_ne_nil v [])]
  rfl

private theorem eq_dropLast_append_of_getLast? {α : Type} :
    ∀ (xs : List α) (v : α), xs.getLast? = some v → xs = xs.dropLast ++ [v]
  | [], _, h => by simp at h
  | [x], v, h => by simp at h; subst h; rfl
  | x :: y :: zs, v, h => by
    have h' : (y :: zs).getLast? = some v := by simpa using h
    have ih := eq_dropLast_append_of_getLast? (y :: zs) v h'
    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil y zs), List.cons_append]
    exact congrArg (x :: ·) ih

private theorem repeatList_ne_nil {α : Type} {c : α} {cyc : List α} {r : Nat} (hr : 1 ≤ r) :
    repeatList r (cyc ++ [c]) ≠ [] := by
  intro hnil
  have hlen : (repeatList r (cyc ++ [c])).length = 0 := by rw [hnil]; rfl
  rw [repeatList_length] at hlen
  have hpos : 0 < r * (cyc ++ [c]).length := by
    apply Nat.mul_pos (by omega)
    simp
  omega

private theorem getLast?_repeatList {α : Type} (c : α) (cyc : List α) :
    ∀ (r : Nat), 1 ≤ r → (repeatList r (cyc ++ [c])).getLast? = some c
  | 0, hr => by omega
  | 1, _ => by
    simp only [repeatList, List.append_nil]
    exact getLast?_append_singleton cyc c
  | r + 2, _ => by
    change ((cyc ++ [c]) ++ repeatList (r + 1) (cyc ++ [c])).getLast? = some c
    rw [getLast?_append_ne (cyc ++ [c]) (repeatList_ne_nil (by omega))]
    exact getLast?_repeatList c cyc (r + 1) (by omega)

private theorem pumpWalk_endpoints {d : Nat} (u v : Fin d) (mid : List (Fin d))
    (hlen : d < (u :: (mid ++ [v])).length) :
    ∃ mid', pumpWalk d (u :: (mid ++ [v])) = u :: (mid' ++ [v]) ∧
      mid'.length = mid.length + fact d := by
  obtain ⟨pre, c, cyc, suf, r, hw, _, hr1, hrmul, hpump⟩ := pumpWalk_spec (u :: (mid ++ [v])) hlen
  have hlen_p := pumpWalk_length (u :: (mid ++ [v])) hlen
  have horig_last : (u :: (mid ++ [v])).getLast? = some v := by
    change ((u :: mid) ++ [v]).getLast? = some v
    exact getLast?_append_singleton (u :: mid) v
  cases hpre : pre with
  | nil =>
    rw [hpre] at hw hpump
    simp only [List.nil_append, List.cons_append] at hw hpump
    have hcu : c = u := (List.cons.inj hw).1.symm
    subst hcu
    let rest := cyc ++ [c] ++ repeatList r (cyc ++ [c]) ++ suf
    have hlast_r : rest.getLast? = some v := by
      rw [hw] at horig_last
      cases hsuf : suf with
      | nil =>
        rw [hsuf] at horig_last
        simp only [List.append_nil] at horig_last
        have h1' : (c :: (cyc ++ [c])).getLast? = some c := by
          change ((c :: cyc) ++ [c]).getLast? = some c
          exact getLast?_append_singleton (c :: cyc) c
        rw [h1'] at horig_last
        injection horig_last with hcv
        subst hcv
        change (cyc ++ [c] ++ repeatList r (cyc ++ [c]) ++ suf).getLast? = some c
        rw [hsuf, List.append_nil, getLast?_append_ne _ (repeatList_ne_nil hr1)]
        exact getLast?_repeatList c cyc r hr1
      | cons s ss =>
        rw [hsuf] at horig_last
        have hne : s :: ss ≠ [] := List.cons_ne_nil s ss
        have h1' : (c :: (cyc ++ [c] ++ (s :: ss))).getLast? = (s :: ss).getLast? := by
          have : c :: (cyc ++ [c] ++ (s :: ss)) = (c :: (cyc ++ [c])) ++ (s :: ss) := by
            simp [List.append_assoc]
          rw [this, getLast?_append_ne _ hne]
        rw [h1'] at horig_last
        change (cyc ++ [c] ++ repeatList r (cyc ++ [c]) ++ suf).getLast? = some v
        rw [hsuf, getLast?_append_ne _ hne, horig_last]
    have hdrop : rest = rest.dropLast ++ [v] := eq_dropLast_append_of_getLast? rest v hlast_r
    have htail_len : rest.length = mid.length + fact d + 1 := by
      rw [hpump] at hlen_p
      change (c :: rest).length = (c :: (mid ++ [v])).length + fact d at hlen_p
      simp only [List.length_cons, List.length_append, List.length_nil] at hlen_p
      omega
    refine ⟨rest.dropLast, ?_, ?_⟩
    · rw [hpump]
      change c :: rest = c :: (rest.dropLast ++ [v])
      exact congrArg (c :: ·) hdrop
    · have hl := congrArg List.length hdrop
      simp only [List.length_append, List.length_singleton] at hl
      omega
  | cons p ps =>
    rw [hpre] at hw hpump
    simp only [List.cons_append] at hw hpump
    have hpu : p = u := (List.cons.inj hw).1.symm
    subst hpu
    let rest := ps ++ [c] ++ cyc ++ [c] ++ repeatList r (cyc ++ [c]) ++ suf
    have hlast_r : rest.getLast? = some v := by
      rw [hw] at horig_last
      cases hsuf : suf with
      | nil =>
        rw [hsuf] at horig_last
        simp only [List.append_nil] at horig_last
        have h1' : (p :: (ps ++ [c] ++ cyc ++ [c])).getLast? = some c := by
          have : p :: (ps ++ [c] ++ cyc ++ [c]) = (p :: (ps ++ [c] ++ cyc)) ++ [c] := by
            simp [List.append_assoc]
          rw [this]
          exact getLast?_append_singleton _ c
        rw [h1'] at horig_last
        injection horig_last with hcv
        subst hcv
        change (ps ++ [c] ++ cyc ++ [c] ++ repeatList r (cyc ++ [c]) ++ suf).getLast? = some c
        rw [hsuf, List.append_nil, getLast?_append_ne _ (repeatList_ne_nil hr1)]
        exact getLast?_repeatList c cyc r hr1
      | cons s ss =>
        rw [hsuf] at horig_last
        have hne : s :: ss ≠ [] := List.cons_ne_nil s ss
        have h1' : (p :: (ps ++ [c] ++ cyc ++ [c] ++ (s :: ss))).getLast? = (s :: ss).getLast? := by
          have : p :: (ps ++ [c] ++ cyc ++ [c] ++ (s :: ss)) =
              (p :: (ps ++ [c] ++ cyc ++ [c])) ++ (s :: ss) := by
            simp [List.append_assoc]
          rw [this, getLast?_append_ne _ hne]
        rw [h1'] at horig_last
        change (ps ++ [c] ++ cyc ++ [c] ++ repeatList r (cyc ++ [c]) ++ suf).getLast? = some v
        rw [hsuf, getLast?_append_ne _ hne, horig_last]
    have hdrop : rest = rest.dropLast ++ [v] := eq_dropLast_append_of_getLast? rest v hlast_r
    have htail_len : rest.length = mid.length + fact d + 1 := by
      rw [hpump] at hlen_p
      change (p :: rest).length = (p :: (mid ++ [v])).length + fact d at hlen_p
      simp only [List.length_cons, List.length_append, List.length_nil] at hlen_p
      omega
    refine ⟨rest.dropLast, ?_, ?_⟩
    · rw [hpump]
      change p :: rest = p :: (rest.dropLast ++ [v])
      exact congrArg (p :: ·) hdrop
    · have hl := congrArg List.length hdrop
      simp only [List.length_append, List.length_singleton] at hl
      omega

def pumpMid (d : Nat) (u v : Fin d) (mid : List (Fin d)) : List (Fin d) :=
  ((pumpWalk d (u :: (mid ++ [v]))).tail).dropLast

private theorem pumpMid_spec {d : Nat} (u v : Fin d) (mid : List (Fin d))
    (hlen : d < mid.length + 2) :
    u :: (pumpMid d u v mid ++ [v]) = pumpWalk d (u :: (mid ++ [v])) ∧
    (pumpMid d u v mid).length = mid.length + fact d := by
  have hwlen : d < (u :: (mid ++ [v])).length := by
    simp only [List.length_cons, List.length_append, List.length_nil]; omega
  obtain ⟨mid', heq, hmlen⟩ := pumpWalk_endpoints u v mid hwlen
  have hmid : pumpMid d u v mid = mid' := by
    simp only [pumpMid, heq, List.tail_cons, List.dropLast_concat]
  rw [hmid]
  exact ⟨heq.symm, hmlen⟩

-- ── MAIN UNIVERSAL WALK-PUMPING THEOREMS (NATURAL & ARCTIC) ──────────────────

theorem matPow_step_ge {d : Nat} (A : Mat d) (k : Nat) (hk : d ≤ k) (u v : Fin d) :
    matPow A k u v ≤ matPow A (k + fact d) u v := by
  cases k with
  | zero =>
    have hd : d = 0 := by omega
    subst hd
    exact Fin.elim0 u
  | succ k' =>
    have hadd : k' + 1 + fact d = (k' + fact d) + 1 := by omega
    rw [hadd, matPow_eq_walkSum, matPow_eq_walkSum]
    apply listSum_le_of_inj (allTuples d k') (allTuples d (k' + fact d))
      (pumpMid d u v)
      (fun mid => walkProd A (u :: (mid ++ [v])))
      (fun mid => walkProd A (u :: (mid ++ [v])))
      (allTuples_nodup d k')
      (allTuples_nodup d (k' + fact d))
    · intro m1 hm1 m2 hm2 heq
      have hl1 : m1.length = k' := mem_allTuples.mp hm1
      have hl2 : m2.length = k' := mem_allTuples.mp hm2
      have h1 := (pumpMid_spec u v m1 (by omega)).1
      have h2 := (pumpMid_spec u v m2 (by omega)).1
      rw [heq] at h1
      have hpw : pumpWalk d (u :: (m1 ++ [v])) = pumpWalk d (u :: (m2 ++ [v])) := h1.symm.trans h2
      have hweq := pumpWalk_inj
        (by simp [hl1]; omega) (by simp [hl2]; omega) hpw
      have htail := (List.cons.inj hweq).2
      exact List.append_cancel_right htail
    · intro m hm
      have hl : m.length = k' := mem_allTuples.mp hm
      exact mem_allTuples.mpr (by rw [(pumpMid_spec u v m (by omega)).2, hl])
    · intro m hm
      have hl : m.length = k' := mem_allTuples.mp hm
      rw [(pumpMid_spec u v m (by omega)).1]
      exact walkProd_pump_ge A (u :: (m ++ [v])) (by simp [hl]; omega)

theorem matPow_pump_ge {d : Nat} (A : Mat d) (k q : Nat) (hk : d ≤ k) (u v : Fin d) :
    matPow A k u v ≤ matPow A (k + q * fact d) u v := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hstep : k + (q + 1) * fact d = (k + q * fact d) + fact d := by
      rw [Nat.succ_mul]; omega
    rw [hstep]
    exact Nat.le_trans ih (matPow_step_ge A (k + q * fact d) (by omega) u v)

theorem aMatPow_step_ge {d : Nat} (A : AMat d) (k : Nat) (hk : d ≤ k) (u v : Fin d) :
    aLe (aMatPow A k u v) (aMatPow A (k + fact d) u v) := by
  cases k with
  | zero =>
    have hd : d = 0 := by omega
    subst hd
    exact Fin.elim0 u
  | succ k' =>
    have hadd : k' + 1 + fact d = (k' + fact d) + 1 := by omega
    rw [hadd, aMatPow_eq_walkMax, aMatPow_eq_walkMax]
    apply listMax_le_of_map (allTuples d k') (allTuples d (k' + fact d))
      (pumpMid d u v)
      (fun mid => aWalkSum A (u :: (mid ++ [v])))
      (fun mid => aWalkSum A (u :: (mid ++ [v])))
    · intro m hm
      have hl : m.length = k' := mem_allTuples.mp hm
      exact mem_allTuples.mpr (by rw [(pumpMid_spec u v m (by omega)).2, hl])
    · intro m hm
      have hl : m.length = k' := mem_allTuples.mp hm
      rw [(pumpMid_spec u v m (by omega)).1]
      exact aWalkSum_pump_ge A (u :: (m ++ [v])) (by simp [hl]; omega)

theorem aMatPow_pump_ge {d : Nat} (A : AMat d) (k q : Nat) (hk : d ≤ k) (u v : Fin d) :
    aLe (aMatPow A k u v) (aMatPow A (k + q * fact d) u v) := by
  induction q with
  | zero => simp; exact aLe_refl _
  | succ q ih =>
    have hstep : k + (q + 1) * fact d = (k + q * fact d) + fact d := by
      rw [Nat.succ_mul]; omega
    rw [hstep]
    exact aLe_trans ih (aMatPow_step_ge A (k + q * fact d) (by omega) u v)

/-- Sandwich corollary (`B * A^k * C`): zero-import replacement for Berstel's Theorem! -/
theorem nat_sandwich_pump_ge {d : Nat} (B A C : Mat d) (k q : Nat) (hk : d ≤ k) (i j : Fin d) :
    matMul (matMul B (matPow A k)) C i j ≤
    matMul (matMul B (matPow A (k + q * fact d))) C i j := by
  have hfinSum_mono : ∀ (f g : Fin d → Nat), (∀ x, f x ≤ g x) → finSum f ≤ finSum g := by
    intro f g hfg
    have hgen : ∀ (L : List (Fin d)), listSum (L.map f) ≤ listSum (L.map g) := by
      intro L
      induction L with
      | nil => exact Nat.le_refl 0
      | cons a as ih => simp only [List.map_cons, listSum]; have := hfg a; omega
    exact hgen (allFin d)
  apply hfinSum_mono
  intro v
  apply Nat.mul_le_mul_right
  apply hfinSum_mono
  intro u
  exact Nat.mul_le_mul_left _ (matPow_pump_ge A k q hk u v)

/-- Arctic sandwich corollary (`B ⊗ A^k ⊗ C`): zero-import dimension-free arctic pumping! -/
theorem arctic_sandwich_pump_ge {d : Nat} (B A C : AMat d) (k q : Nat) (hk : d ≤ k) (i j : Fin d) :
    aLe (aMatMul (aMatMul B (aMatPow A k)) C i j)
        (aMatMul (aMatMul B (aMatPow A (k + q * fact d))) C i j) := by
  have hfinMax_mono : ∀ (f g : Fin d → Option Nat), (∀ x, aLe (f x) (g x)) → aLe (finMax f) (finMax g) := by
    intro f g hfg
    have hgen : ∀ (L : List (Fin d)), aLe (listMax (L.map f)) (listMax (L.map g)) := by
      intro L
      induction L with
      | nil => trivial
      | cons a as ih =>
        simp only [List.map_cons, listMax]
        apply aAdd_lub
        · exact aLe_trans (hfg a) (aAdd_le_left _ _)
        · exact aLe_trans ih (aAdd_le_right _ _)
    exact hgen (allFin d)
  apply hfinMax_mono
  intro v
  apply aMul_le_aMul _ (aLe_refl _)
  apply hfinMax_mono
  intro u
  exact aMul_le_aMul (aLe_refl _) (aMatPow_pump_ge A k q hk u v)


end WalkPumping

-- ============================================================================
-- SECTION 2: GENERIC SRS REWRITING + YAH NATURAL & ARCTIC-NATURAL BARRIER ENGINE
-- ============================================================================

namespace MatrixBarriers

open WalkPumping

-- ── Generic String Rewriting Relations ───────────────────────────────────────

abbrev Rule (Sym : Type) := List Sym × List Sym
abbrev SRS (Sym : Type) := List (Rule Sym)

def Step {Sym : Type} (R : SRS Sym) (r : Rule Sym) (w₁ w₂ : List Sym) : Prop :=
  r ∈ R ∧ ∃ pre suf, w₁ = pre ++ r.1 ++ suf ∧ w₂ = pre ++ r.2 ++ suf

def LeftTopStep {Sym : Type} (r : Rule Sym) (w₁ w₂ : List Sym) : Prop :=
  ∃ suf, w₁ = r.1 ++ suf ∧ w₂ = r.2 ++ suf

def RightTopStep {Sym : Type} (r : Rule Sym) (w₁ w₂ : List Sym) : Prop :=
  ∃ pre, w₁ = pre ++ r.1 ∧ w₂ = pre ++ r.2

inductive Rew {Sym : Type} (R : SRS Sym) : List Sym → List Sym → Prop where
  | refl (w : List Sym) : Rew R w w
  | step {r w₁ w₂ w₃} : Step R r w₁ w₂ → Rew R w₂ w₃ → Rew R w₁ w₃

theorem Rew.single {Sym : Type} {R : SRS Sym} {r : Rule Sym} {w₁ w₂ : List Sym}
    (h : Step R r w₁ w₂) : Rew R w₁ w₂ :=
  Rew.step h (Rew.refl w₂)

theorem Rew.trans {Sym : Type} {R : SRS Sym} {w₁ w₂ w₃ : List Sym}
    (h1 : Rew R w₁ w₂) (h2 : Rew R w₂ w₃) : Rew R w₁ w₃ := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact Rew.step hs (ih h2)

theorem Rew.context {Sym : Type} {R : SRS Sym} (p q : List Sym) {w₁ w₂ : List Sym}
    (h : Rew R w₁ w₂) : Rew R (p ++ w₁ ++ q) (p ++ w₂ ++ q) := by
  induction h with
  | refl _ => exact Rew.refl _
  | step hs _ ih =>
    rcases hs with ⟨hr, pre, suf, rfl, rfl⟩
    refine Rew.step ⟨hr, p ++ pre, suf ++ q, ?_, ?_⟩ ih
    · simp [List.append_assoc]
    · simp [List.append_assoc]

theorem Rew.of_subset {Sym : Type} {R₁ R₂ : SRS Sym} (hsub : ∀ r ∈ R₁, r ∈ R₂)
    {w₁ w₂ : List Sym} (h : Rew R₁ w₁ w₂) : Rew R₂ w₁ w₂ := by
  induction h with
  | refl _ => exact Rew.refl _
  | step hs _ ih =>
    rcases hs with ⟨hr, pre, suf, h1, h2⟩
    exact Rew.step ⟨hsub _ hr, pre, suf, h1, h2⟩ ih

def RewWith {Sym : Type} (R : SRS Sym) (r0 : Rule Sym) (w₁ w₂ : List Sym) : Prop :=
  ∃ a b, Rew R w₁ a ∧ Step R r0 a b ∧ Rew R b w₂

def RewWithLeftTop {Sym : Type} (R : SRS Sym) (r0 : Rule Sym) (w₁ w₂ : List Sym) : Prop :=
  ∃ a b, Rew R w₁ a ∧ LeftTopStep r0 a b ∧ Rew R b w₂

def RewWithRightTop {Sym : Type} (R : SRS Sym) (r0 : Rule Sym) (w₁ w₂ : List Sym) : Prop :=
  ∃ a b, Rew R w₁ a ∧ RightTopStep r0 a b ∧ Rew R b w₂

-- ── Matrix Algebra Lemmas (`Nat` and Arctic `Option Nat`) ────────────────────

private theorem listSum_add (xs ys : List Nat) (h : xs.length = ys.length) :
    listSum (List.zipWith (· + ·) xs ys) = listSum xs + listSum ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.zipWith_cons_cons, listSum]
      have h' : xs.length = ys.length := by simp at h; exact h
      rw [ih ys h']
      omega

theorem finSum_add {d : Nat} (f g : Fin d → Nat) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  have hgen : ∀ (L : List (Fin d)),
      listSum (L.map (fun i => f i + g i)) = listSum (L.map f) + listSum (L.map g) := by
    intro L
    induction L with
    | nil => rfl
    | cons a as ih => simp only [List.map_cons, listSum, ih]; omega
  exact hgen (allFin d)

theorem finSum_mono {d : Nat} {f g : Fin d → Nat} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  have hgen : ∀ (L : List (Fin d)), listSum (L.map f) ≤ listSum (L.map g) := by
    intro L
    induction L with
    | nil => exact Nat.le_refl 0
    | cons a as ih => simp only [List.map_cons, listSum]; have := h a; omega
  exact hgen (allFin d)

theorem finSum_comm {d : Nat} (f : Fin d → Fin d → Nat) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  have hgen : ∀ (L₁ L₂ : List (Fin d)),
      listSum (L₁.map (fun i => listSum (L₂.map (fun j => f i j)))) =
      listSum (L₂.map (fun j => listSum (L₁.map (fun i => f i j)))) := by
    intro L₁ L₂
    induction L₁ with
    | nil =>
      simp only [List.map_nil, listSum]
      induction L₂ with
      | nil => rfl
      | cons b bs ih2 => simp only [List.map_cons, listSum]; rw [← ih2]
    | cons a as ih =>
      simp only [List.map_cons, listSum, ih]
      have hadd : ∀ (M : List (Fin d)) (g₁ g₂ : Fin d → Nat),
          listSum (M.map (fun j => g₁ j + g₂ j)) = listSum (M.map g₁) + listSum (M.map g₂) := by
        intro M g₁ g₂
        induction M with
        | nil => rfl
        | cons x xs ixm => simp only [List.map_cons, listSum, ixm]; omega
      rw [hadd]
  exact hgen (allFin d) (allFin d)

theorem finSum_zero {d : Nat} : finSum (fun (_ : Fin d) => 0) = 0 := by
  have hgen : ∀ (L : List (Fin d)), listSum (L.map (fun _ => 0)) = 0 := by
    intro L
    induction L with
    | nil => rfl
    | cons _ as ih => simp [listSum, ih]
  exact hgen (allFin d)

theorem finSum_eq_single_pub {d : Nat} (f : Fin d → Nat) (v : Fin d)
    (hzero : ∀ k, k ≠ v → f k = 0) : finSum f = f v := by
  have hgen : ∀ (L : List (Fin d)), NoDup L →
      listSum (L.map f) = if v ∈ L then f v else 0 := by
    intro L hnd
    induction L with
    | nil => simp [listSum]
    | cons a as ih =>
      rcases hnd with ⟨ha, hnd'⟩
      simp only [List.map_cons, listSum, ih hnd']
      by_cases hav : a = v
      · subst hav; simp [ha]
      · simp [Ne.symm hav, hzero a hav]
  simpa [finSum, mem_allFin v] using hgen (allFin d) (allFin_nodup d)

theorem finSum_lt_of_le_and_lt {d : Nat} {f g : Fin d → Nat} (i0 : Fin d)
    (hle : ∀ i, f i ≤ g i) (hlt : f i0 < g i0) :
    finSum f < finSum g := by
  have hgen : ∀ (L : List (Fin d)), i0 ∈ L →
      listSum (L.map f) < listSum (L.map g) := by
    intro L hi
    induction L with
    | nil => cases hi
    | cons a as ih =>
      simp only [List.map_cons, listSum]
      rcases List.mem_cons.mp hi with rfl | hmem
      · have hrest : listSum (as.map f) ≤ listSum (as.map g) := by
          clear ih hi
          induction as with
          | nil => exact Nat.le_refl 0
          | cons b bs ihb => simp only [List.map_cons, listSum]; have := hle b; omega
        omega
      · have ha := hle a
        have hlt' := ih hmem
        omega
  exact hgen (allFin d) (mem_allFin i0)

private theorem map_finListAux_castSucc (d n : Nat) (h : n ≤ d) :
    finListAux (d + 1) n (by omega) =
      (finListAux d n h).map (fun i : Fin d => (⟨i.val, by omega⟩ : Fin (d + 1))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finListAux, List.map_append, List.map_cons, List.map_nil]
    rw [ih (by omega)]

theorem allFin_succ (d : Nat) :
    allFin (d + 1) =
      (allFin d).map (fun i : Fin d => (⟨i.val, by omega⟩ : Fin (d + 1))) ++
      [⟨d, Nat.lt_succ_self d⟩] := by
  unfold allFin
  simp only [finListAux]
  rw [map_finListAux_castSucc d d (Nat.le_refl d)]

theorem finSum_succ {d : Nat} (f : Fin (d + 1) → Nat) :
    finSum f = finSum (fun i : Fin d => f ⟨i.val, by omega⟩) + f ⟨d, Nat.lt_succ_self d⟩ := by
  unfold finSum
  rw [allFin_succ, List.map_append, listSum_append, List.map_map, List.map_cons, List.map_nil]
  simp only [listSum, Nat.add_zero]
  rfl

theorem matMul_assoc {d : Nat} (A B C : Mat d) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  have h1 : finSum (fun k => finSum (fun t => A i t * B t k) * C k j) =
            finSum (fun k => finSum (fun t => A i t * (B t k * C k j))) := by
    congr 1; funext k
    unfold finSum
    rw [listSum_mul_right, List.map_map]
    congr 2; funext t; exact Nat.mul_assoc _ _ _
  have h2 : finSum (fun t => A i t * finSum (fun k => B t k * C k j)) =
            finSum (fun t => finSum (fun k => A i t * (B t k * C k j))) := by
    congr 1; funext t
    unfold finSum
    rw [listSum_mul_left, List.map_map]
    rfl
  rw [h1, h2, finSum_comm]

theorem matMul_id_left {d : Nat} (A : Mat d) : matMul matId A = A := by
  funext i j
  simp only [matMul]
  rw [finSum_eq_single_pub _ i]
  · simp [matId]
  · intro k hki; simp [matId, Ne.symm hki]

theorem matMul_id_right {d : Nat} (A : Mat d) : matMul A matId = A := by
  funext i j
  simp only [matMul]
  rw [finSum_eq_single_pub _ j]
  · simp [matId]
  · intro k hkj; simp [matId, hkj]

-- Arctic algebra lemmas

theorem aAdd_comm (x y : Option Nat) : aAdd x y = aAdd y x := by
  cases x <;> cases y <;> simp [aAdd] <;> omega

theorem aAdd_idem (x : Option Nat) : aAdd x x = x := by
  cases x <;> simp [aAdd]

theorem aMul_zero_left (x : Option Nat) : aMul (some 0) x = x := by
  cases x <;> simp [aMul]

theorem aMul_zero_right (x : Option Nat) : aMul x (some 0) = x := by
  cases x <;> simp [aMul]

theorem aMul_none_left (x : Option Nat) : aMul none x = none := rfl

theorem aMul_none_right (x : Option Nat) : aMul x none = none := by
  cases x <;> rfl

theorem finMax_mono {d : Nat} {f g : Fin d → Option Nat} (h : ∀ i, aLe (f i) (g i)) :
    aLe (finMax f) (finMax g) := by
  have hgen : ∀ (L : List (Fin d)), aLe (listMax (L.map f)) (listMax (L.map g)) := by
    intro L
    induction L with
    | nil => trivial
    | cons a as ih =>
      simp only [List.map_cons, listMax]
      apply aAdd_lub
      · exact aLe_trans (h a) (aAdd_le_left _ _)
      · exact aLe_trans ih (aAdd_le_right _ _)
  exact hgen (allFin d)

theorem finMax_add {d : Nat} (f g : Fin d → Option Nat) :
    finMax (fun i => aAdd (f i) (g i)) = aAdd (finMax f) (finMax g) := by
  have hgen : ∀ (L : List (Fin d)),
      listMax (L.map (fun i => aAdd (f i) (g i))) = aAdd (listMax (L.map f)) (listMax (L.map g)) := by
    intro L
    induction L with
    | nil => rfl
    | cons a as ih =>
      simp only [List.map_cons, listMax, ih]
      cases f a <;> cases g a <;> cases listMax (as.map f) <;> cases listMax (as.map g) <;>
        simp [aAdd] <;> omega
  exact hgen (allFin d)

theorem finMax_comm {d : Nat} (f : Fin d → Fin d → Option Nat) :
    finMax (fun i => finMax (fun j => f i j)) = finMax (fun j => finMax (fun i => f i j)) := by
  have hgen : ∀ (L₁ L₂ : List (Fin d)),
      listMax (L₁.map (fun i => listMax (L₂.map (fun j => f i j)))) =
      listMax (L₂.map (fun j => listMax (L₁.map (fun i => f i j)))) := by
    intro L₁ L₂
    induction L₁ with
    | nil =>
      simp only [List.map_nil, listMax]
      induction L₂ with
      | nil => rfl
      | cons b bs ih2 => simp only [List.map_cons, listMax, aAdd]; rw [← ih2]
    | cons a as ih =>
      simp only [List.map_cons, listMax, ih]
      have hadd : ∀ (M : List (Fin d)) (g₁ g₂ : Fin d → Option Nat),
          listMax (M.map (fun j => aAdd (g₁ j) (g₂ j))) =
            aAdd (listMax (M.map g₁)) (listMax (M.map g₂)) := by
        intro M g₁ g₂
        induction M with
        | nil => rfl
        | cons x xs ixm =>
          simp only [List.map_cons, listMax, ixm]
          cases g₁ x <;> cases g₂ x <;> cases listMax (xs.map g₁) <;> cases listMax (xs.map g₂) <;>
            simp [aAdd] <;> omega
      rw [hadd]
  exact hgen (allFin d) (allFin d)

theorem finMax_eq_single_pub {d : Nat} (f : Fin d → Option Nat) (v : Fin d)
    (hnone : ∀ k, k ≠ v → f k = none) : finMax f = f v := by
  have hgen : ∀ (L : List (Fin d)),
      listMax (L.map f) = if v ∈ L then f v else none := by
    intro L
    induction L with
    | nil => simp [listMax]
    | cons a as ih =>
      simp only [List.map_cons, listMax, ih]
      by_cases hav : a = v
      · subst hav
        by_cases hv : a ∈ as
        · simp only [hv, ↓reduceIte, List.mem_cons, true_or, aAdd_idem]
        · simp only [hv, ↓reduceIte, List.mem_cons, true_or, aAdd_none_right]
      · simp [Ne.symm hav, hnone a hav, aAdd]
  simpa [finMax, mem_allFin v] using hgen (allFin d)

theorem finMax_succ {d : Nat} (f : Fin (d + 1) → Option Nat) :
    finMax f = aAdd (finMax (fun i : Fin d => f ⟨i.val, by omega⟩)) (f ⟨d, Nat.lt_succ_self d⟩) := by
  unfold finMax
  rw [allFin_succ, List.map_append, listMax_append, List.map_map, List.map_cons, List.map_nil]
  simp only [listMax, aAdd_none_right]
  rfl

theorem aMatMul_assoc {d : Nat} (A B C : AMat d) :
    aMatMul (aMatMul A B) C = aMatMul A (aMatMul B C) := by
  funext i j
  simp only [aMatMul]
  have h1 : finMax (fun k => aMul (finMax (fun t => aMul (A i t) (B t k))) (C k j)) =
            finMax (fun k => finMax (fun t => aMul (A i t) (aMul (B t k) (C k j)))) := by
    congr 1; funext k
    unfold finMax
    rw [listMax_aMul_right, List.map_map]
    congr 2; funext t; exact aMul_assoc _ _ _
  have h2 : finMax (fun t => aMul (A i t) (finMax (fun k => aMul (B t k) (C k j)))) =
            finMax (fun t => finMax (fun k => aMul (A i t) (aMul (B t k) (C k j)))) := by
    congr 1; funext t
    unfold finMax
    rw [listMax_aMul_left, List.map_map]
    rfl
  rw [h1, h2, finMax_comm]

theorem aMatMul_id_left {d : Nat} (A : AMat d) : aMatMul aMatId A = A := by
  funext i j
  simp only [aMatMul]
  rw [finMax_eq_single_pub _ i]
  · simp [aMatId, aMul_zero_left]
  · intro k hki; simp [aMatId, Ne.symm hki, aMul_none_left]

theorem aMatMul_id_right {d : Nat} (A : AMat d) : aMatMul A aMatId = A := by
  funext i j
  simp only [aMatMul]
  rw [finMax_eq_single_pub _ j]
  · simp [aMatId, aMul_zero_right]
  · intro k hkj; simp [aMatId, hkj, aMul_none_right]

-- ── Word Matrix Products (RL and LR) ─────────────────────────────────────────

def wordMatRL {Sym : Type} {m : Nat} (D : Sym → Mat m) : List Sym → Mat m
  | []      => matId
  | a :: ws => matMul (D a) (wordMatRL D ws)

theorem wordMatRL_append {Sym : Type} {m : Nat} (D : Sym → Mat m) (u v : List Sym) :
    wordMatRL D (u ++ v) = matMul (wordMatRL D u) (wordMatRL D v) := by
  induction u with
  | nil => simp [wordMatRL, matMul_id_left]
  | cons a us ih => simp [wordMatRL, ih, matMul_assoc]

theorem wordMatRL_replicate {Sym : Type} {m : Nat} (D : Sym → Mat m) (k : Nat) (a : Sym) :
    wordMatRL D (List.replicate k a) = matPow (D a) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate, wordMatRL, matPow, ih]

def aWordMatRL {Sym : Type} {m : Nat} (D : Sym → AMat m) : List Sym → AMat m
  | []      => aMatId
  | a :: ws => aMatMul (D a) (aWordMatRL D ws)

theorem aWordMatRL_append {Sym : Type} {m : Nat} (D : Sym → AMat m) (u v : List Sym) :
    aWordMatRL D (u ++ v) = aMatMul (aWordMatRL D u) (aWordMatRL D v) := by
  induction u with
  | nil => simp [aWordMatRL, aMatMul_id_left]
  | cons a us ih => simp [aWordMatRL, ih, aMatMul_assoc]

theorem aWordMatRL_replicate {Sym : Type} {m : Nat} (D : Sym → AMat m) (k : Nat) (a : Sym) :
    aWordMatRL D (List.replicate k a) = aMatPow (D a) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate, aWordMatRL, aMatPow, ih]

-- ── PART 2A: YAH §2.3.1 Natural Affine Matrix Interpretations ──────────────────

structure NatAff (d : Nat) where
  M : Mat d
  v : Fin d → Nat

def evalNatAff {d : Nat} (f : NatAff d) (x : Fin d → Nat) : Fin d → Nat :=
  fun i => finSum (fun j => f.M i j * x j) + f.v i

def evalNatWordRL {Sym : Type} {d : Nat} (I : Sym → NatAff d) : List Sym → (Fin d → Nat) → (Fin d → Nat)
  | [],      x => x
  | a :: ws, x => evalNatAff (I a) (evalNatWordRL I ws x)

def evalNatWordLR {Sym : Type} {d : Nat} (I : Sym → NatAff d) : List Sym → (Fin d → Nat) → (Fin d → Nat)
  | [],      x => x
  | a :: ws, x => evalNatWordLR I ws (evalNatAff (I a) x)

theorem evalNatWordRL_append {Sym : Type} {d : Nat} (I : Sym → NatAff d) (u v : List Sym) (x : Fin d → Nat) :
    evalNatWordRL I (u ++ v) x = evalNatWordRL I u (evalNatWordRL I v x) := by
  induction u with
  | nil => rfl
  | cons a us ih => simp [evalNatWordRL, ih]

theorem evalNatWordLR_eq_RL_reverse {Sym : Type} {d : Nat} (I : Sym → NatAff d) (w : List Sym) (x : Fin d → Nat) :
    evalNatWordLR I w x = evalNatWordRL I w.reverse x := by
  induction w generalizing x with
  | nil => rfl
  | cons a ws ih =>
    simp only [evalNatWordLR, List.reverse_cons, evalNatWordRL_append, evalNatWordRL]
    exact ih _

def natVecGe {d : Nat} (x y : Fin d → Nat) : Prop :=
  ∀ i, y i ≤ x i

def natVecGt {d : Nat} (hd : 0 < d) (x y : Fin d → Nat) : Prop :=
  y ⟨0, hd⟩ < x ⟨0, hd⟩ ∧ ∀ i, y i ≤ x i

theorem natVecGe_refl {d : Nat} (x : Fin d → Nat) : natVecGe x x :=
  fun _ => Nat.le_refl _

theorem natVecGe_trans {d : Nat} {x y z : Fin d → Nat}
    (h1 : natVecGe x y) (h2 : natVecGe y z) : natVecGe x z :=
  fun i => Nat.le_trans (h2 i) (h1 i)

theorem natVecGt_of_gt_ge {d : Nat} {hd : 0 < d} {x y z : Fin d → Nat}
    (h1 : natVecGt hd x y) (h2 : natVecGe y z) : natVecGt hd x z :=
  ⟨Nat.lt_of_le_of_lt (h2 ⟨0, hd⟩) h1.1, natVecGe_trans h1.2 h2⟩

theorem natVecGt_of_ge_gt {d : Nat} {hd : 0 < d} {x y z : Fin d → Nat}
    (h1 : natVecGe x y) (h2 : natVecGt hd y z) : natVecGt hd x z :=
  ⟨Nat.lt_of_lt_of_le h2.1 (h1 ⟨0, hd⟩), natVecGe_trans h1 h2.2⟩

theorem evalNatAff_mono {d : Nat} (f : NatAff d) {x y : Fin d → Nat} (h : natVecGe x y) :
    natVecGe (evalNatAff f x) (evalNatAff f y) := by
  intro i
  simp only [evalNatAff]
  have hsum : finSum (fun j => f.M i j * y j) ≤ finSum (fun j => f.M i j * x j) :=
    finSum_mono (fun j => Nat.mul_le_mul_left _ (h j))
  omega

theorem evalNatAff_strictMono {d : Nat} (hd : 0 < d) (f : NatAff d)
    (hext : 1 ≤ f.M ⟨0, hd⟩ ⟨0, hd⟩) {x y : Fin d → Nat} (h : natVecGt hd x y) :
    natVecGt hd (evalNatAff f x) (evalNatAff f y) := by
  refine ⟨?_, evalNatAff_mono f h.2⟩
  simp only [evalNatAff]
  have hlt : finSum (fun j => f.M ⟨0, hd⟩ j * y j) < finSum (fun j => f.M ⟨0, hd⟩ j * x j) := by
    apply finSum_lt_of_le_and_lt ⟨0, hd⟩
    · intro j; exact Nat.mul_le_mul_left _ (h.2 j)
    · exact Nat.mul_lt_mul_of_pos_left h.1 (by omega)
  omega

theorem evalNatWordRL_mono {Sym : Type} {d : Nat} (I : Sym → NatAff d) (w : List Sym)
    {x y : Fin d → Nat} (h : natVecGe x y) :
    natVecGe (evalNatWordRL I w x) (evalNatWordRL I w y) := by
  induction w with
  | nil => exact h
  | cons a ws ih => exact evalNatAff_mono (I a) ih

theorem evalNatWordRL_strictMono {Sym : Type} {d : Nat} (hd : 0 < d) (I : Sym → NatAff d)
    (hext : ∀ s, 1 ≤ (I s).M ⟨0, hd⟩ ⟨0, hd⟩) (w : List Sym)
    {x y : Fin d → Nat} (h : natVecGt hd x y) :
    natVecGt hd (evalNatWordRL I w x) (evalNatWordRL I w y) := by
  induction w with
  | nil => exact h
  | cons a ws ih => exact evalNatAff_strictMono hd (I a) (hext a) ih

/-- Homogenization of `NatAff d` to a `(d + 1) × (d + 1)` natural matrix (YAH Thm 3.7). -/
def homogNat {d : Nat} (f : NatAff d) : Mat (d + 1) :=
  fun i j =>
    if hi : i.val < d then
      if hj : j.val < d then f.M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else f.v ⟨i.val, hi⟩
    else
      if j.val < d then 0 else 1

def vecExtNat {d : Nat} (x : Fin d → Nat) : Fin (d + 1) → Nat :=
  fun i => if hi : i.val < d then x ⟨i.val, hi⟩ else 1

private theorem matVec_homogNat {d : Nat} (f : NatAff d) (x : Fin d → Nat) (i : Fin (d + 1)) :
    finSum (fun j => homogNat f i j * vecExtNat x j) = vecExtNat (evalNatAff f x) i := by
  rw [finSum_succ]
  by_cases hi : i.val < d
  · simp only [homogNat, vecExtNat, hi, ↓reduceDIte, Nat.lt_irrefl, Nat.mul_one, evalNatAff]
    congr 1
    congr 1; funext j
    simp [j.isLt]
  · simp only [homogNat, vecExtNat, hi, ↓reduceDIte, Nat.lt_irrefl, Nat.mul_one]
    have hzero : finSum (fun j : Fin d => (if j.val < d then 0 else 1) *
        if hj : j.val < d then x ⟨j.val, hj⟩ else 1) = 0 := by
      have : (fun j : Fin d => (if j.val < d then 0 else 1) *
          if hj : j.val < d then x ⟨j.val, hj⟩ else 1) = fun _ => 0 := by
        funext j; simp [j.isLt]
      rw [this]; exact finSum_zero
    rw [hzero]; rfl

private theorem wordMatRL_homogNat {Sym : Type} {d : Nat} (I : Sym → NatAff d) (w : List Sym)
    (x : Fin d → Nat) (i : Fin (d + 1)) :
    finSum (fun j => wordMatRL (fun s => homogNat (I s)) w i j * vecExtNat x j) =
      vecExtNat (evalNatWordRL I w x) i := by
  induction w generalizing i with
  | nil =>
    simp only [wordMatRL, evalNatWordRL]
    rw [finSum_eq_single_pub _ i]
    · simp [matId]
    · intro k hki; simp [matId, Ne.symm hki]
  | cons a ws ih =>
    simp only [wordMatRL, matMul, evalNatWordRL]
    have h1 : finSum (fun j => finSum (fun k => homogNat (I a) i k *
                wordMatRL (fun s => homogNat (I s)) ws k j) * vecExtNat x j) =
              finSum (fun j => finSum (fun k => homogNat (I a) i k *
                (wordMatRL (fun s => homogNat (I s)) ws k j * vecExtNat x j))) := by
      congr 1; funext j
      unfold finSum
      rw [listSum_mul_right, List.map_map]
      congr 2; funext k; exact Nat.mul_assoc _ _ _
    rw [h1, finSum_comm]
    have h2 : finSum (fun k => finSum (fun j => homogNat (I a) i k *
                (wordMatRL (fun s => homogNat (I s)) ws k j * vecExtNat x j))) =
              finSum (fun k => homogNat (I a) i k *
                finSum (fun j => wordMatRL (fun s => homogNat (I s)) ws k j * vecExtNat x j)) := by
      congr 1; funext k
      unfold finSum
      rw [listSum_mul_left, List.map_map]
      rfl
    rw [h2]
    have h3 : (fun k => homogNat (I a) i k *
                finSum (fun j => wordMatRL (fun s => homogNat (I s)) ws k j * vecExtNat x j)) =
              (fun k => homogNat (I a) i k * vecExtNat (evalNatWordRL I ws x) k) := by
      funext k; rw [ih k]
    rw [h3, matVec_homogNat]

theorem evalNatWordRL_zero_eq_homog {Sym : Type} {d : Nat} (hd : 0 < d) (I : Sym → NatAff d) (w : List Sym) :
    evalNatWordRL I w (fun _ => 0) ⟨0, hd⟩ =
      wordMatRL (fun s => homogNat (I s)) w ⟨0, by omega⟩ ⟨d, Nat.lt_succ_self d⟩ := by
  have h := wordMatRL_homogNat I w (fun _ => 0) ⟨0, by omega⟩
  simp only [vecExtNat, hd, ↓reduceDIte] at h
  rw [← h]
  rw [finSum_eq_single_pub _ ⟨d, Nat.lt_succ_self d⟩]
  · simp
  · intro k hkd
    have hlt : k.val < d := by
      have hk := k.isLt
      have hne : k.val ≠ d := fun heq => hkd (Fin.ext heq)
      omega
    simp [hlt]

theorem evalNatWordRL_rew_ge {Sym : Type} {d : Nat} (I : Sym → NatAff d) (R : SRS Sym)
    (hweak : ∀ r ∈ R, ∀ x, natVecGe (evalNatWordRL I r.1 x) (evalNatWordRL I r.2 x))
    {w₁ w₂ : List Sym} (hrew : Rew R w₁ w₂) (x : Fin d → Nat) :
    natVecGe (evalNatWordRL I w₁ x) (evalNatWordRL I w₂ x) := by
  induction hrew with
  | refl _ => exact natVecGe_refl _
  | step hs _ ih =>
    rcases hs with ⟨hr, pre, suf, rfl, rfl⟩
    apply natVecGe_trans _ ih
    simp only [evalNatWordRL_append]
    exact evalNatWordRL_mono I pre (hweak _ hr _)

/-- Generic Walk-Pumping Barrier: Natural Affine Extended Monotone (RL). -/
theorem nat_no_direct_RL {Sym : Type} {d : Nat} (hd : 0 < d) (I : Sym → NatAff d)
    (hext : ∀ s, 1 ≤ (I s).M ⟨0, hd⟩ ⟨0, hd⟩)
    (R : SRS Sym) (r0 : Rule Sym)
    (hweak : ∀ r ∈ R, ∀ x, natVecGe (evalNatWordRL I r.1 x) (evalNatWordRL I r.2 x))
    (hstrict : ∀ x, natVecGt hd (evalNatWordRL I r0.1 x) (evalNatWordRL I r0.2 x))
    (u v : List Sym) (a : Sym) (k q : Nat) (hk : d + 1 ≤ k)
    (hderiv : RewWith R r0 (u ++ List.replicate k a ++ v)
                           (u ++ List.replicate (k + q * fact (d + 1)) a ++ v)) :
    False := by
  rcases hderiv with ⟨w_a, w_b, h1, ⟨_, pre, suf, rfl, rfl⟩, h2⟩
  have hge1 := evalNatWordRL_rew_ge I R hweak h1 (fun _ => 0)
  have hge2 := evalNatWordRL_rew_ge I R hweak h2 (fun _ => 0)
  have hgt_step : natVecGt hd (evalNatWordRL I (pre ++ r0.1 ++ suf) (fun _ => 0))
                              (evalNatWordRL I (pre ++ r0.2 ++ suf) (fun _ => 0)) := by
    simp only [evalNatWordRL_append]
    exact evalNatWordRL_strictMono hd I hext pre (hstrict _)
  have hgt_total := natVecGt_of_ge_gt hge1 (natVecGt_of_gt_ge hgt_step hge2)
  have hlt : evalNatWordRL I (u ++ List.replicate (k + q * fact (d + 1)) a ++ v) (fun _ => 0) ⟨0, hd⟩ <
             evalNatWordRL I (u ++ List.replicate k a ++ v) (fun _ => 0) ⟨0, hd⟩ := hgt_total.1
  rw [evalNatWordRL_zero_eq_homog hd, evalNatWordRL_zero_eq_homog hd] at hlt
  simp only [wordMatRL_append, wordMatRL_replicate] at hlt
  have hpump := nat_sandwich_pump_ge
    (wordMatRL (fun s => homogNat (I s)) u)
    (homogNat (I a))
    (wordMatRL (fun s => homogNat (I s)) v)
    k q hk ⟨0, by omega⟩ ⟨d, Nat.lt_succ_self d⟩
  omega

/-- Generic Walk-Pumping Barrier: Natural Affine Extended Monotone (LR = Reversed). -/
theorem nat_no_direct_LR {Sym : Type} {d : Nat} (hd : 0 < d) (I : Sym → NatAff d)
    (hext : ∀ s, 1 ≤ (I s).M ⟨0, hd⟩ ⟨0, hd⟩)
    (R : SRS Sym) (r0 : Rule Sym)
    (hweak : ∀ r ∈ R, ∀ x, natVecGe (evalNatWordLR I r.1 x) (evalNatWordLR I r.2 x))
    (hstrict : ∀ x, natVecGt hd (evalNatWordLR I r0.1 x) (evalNatWordLR I r0.2 x))
    (u v : List Sym) (a : Sym) (k q : Nat) (hk : d + 1 ≤ k)
    (hderiv : RewWith R r0 (u ++ List.replicate k a ++ v)
                           (u ++ List.replicate (k + q * fact (d + 1)) a ++ v)) :
    False := by
  let Rrev : SRS Sym := R.map (fun r => (r.1.reverse, r.2.reverse))
  have hstep_rev : ∀ {r w₁ w₂}, Step R r w₁ w₂ → Step Rrev (r.1.reverse, r.2.reverse) w₁.reverse w₂.reverse := by
    intro r w₁ w₂ ⟨hr, pre, suf, h1, h2⟩
    refine ⟨List.mem_map.mpr ⟨r, hr, rfl⟩, suf.reverse, pre.reverse, ?_, ?_⟩
    · rw [h1]; simp [List.reverse_append, List.append_assoc]
    · rw [h2]; simp [List.reverse_append, List.append_assoc]
  have hrew_rev : ∀ {w₁ w₂}, Rew R w₁ w₂ → Rew Rrev w₁.reverse w₂.reverse := by
    intro w₁ w₂ h
    induction h with
    | refl _ => exact Rew.refl _
    | step hs _ ih => exact Rew.step (hstep_rev hs) ih
  rcases hderiv with ⟨wa, wb, h1, hs, h2⟩
  have hderiv_rev : RewWith Rrev (r0.1.reverse, r0.2.reverse)
      (v.reverse ++ List.replicate k a ++ u.reverse)
      (v.reverse ++ List.replicate (k + q * fact (d + 1)) a ++ u.reverse) := by
    refine ⟨wa.reverse, wb.reverse, ?_, hstep_rev hs, ?_⟩
    · have h := hrew_rev h1
      simpa [List.reverse_append, List.reverse_replicate, List.append_assoc] using h
    · have h := hrew_rev h2
      simpa [List.reverse_append, List.reverse_replicate, List.append_assoc] using h
  apply nat_no_direct_RL hd I hext Rrev (r0.1.reverse, r0.2.reverse)
  · intro r hr x
    rcases List.mem_map.mp hr with ⟨r', hr', rfl⟩
    have := hweak r' hr' x
    simpa [evalNatWordLR_eq_RL_reverse] using this
  · intro x
    have := hstrict x
    simpa [evalNatWordLR_eq_RL_reverse] using this
  · exact hk
  · exact hderiv_rev

/-- Generic Walk-Pumping Barrier: Natural Affine WEAKLY Monotone Left Top-Termination (YAH Thm 3.10!). -/
theorem nat_no_leftTop_RL {Sym : Type} {d : Nat} (hd : 0 < d) (I : Sym → NatAff d)
    (R : SRS Sym) (r0 : Rule Sym)
    (hweak : ∀ r ∈ R, ∀ x, natVecGe (evalNatWordRL I r.1 x) (evalNatWordRL I r.2 x))
    (hstrict : ∀ x, natVecGt hd (evalNatWordRL I r0.1 x) (evalNatWordRL I r0.2 x))
    (u v : List Sym) (a : Sym) (k q : Nat) (hk : d + 1 ≤ k)
    (hderiv : RewWithLeftTop R r0 (u ++ List.replicate k a ++ v)
                                  (u ++ List.replicate (k + q * fact (d + 1)) a ++ v)) :
    False := by
  rcases hderiv with ⟨wa, wb, h1, ⟨suf, rfl, rfl⟩, h2⟩
  have hge1 := evalNatWordRL_rew_ge I R hweak h1 (fun _ => 0)
  have hge2 := evalNatWordRL_rew_ge I R hweak h2 (fun _ => 0)
  have hgt_step : natVecGt hd (evalNatWordRL I (r0.1 ++ suf) (fun _ => 0))
                              (evalNatWordRL I (r0.2 ++ suf) (fun _ => 0)) := by
    simp only [evalNatWordRL_append]
    exact hstrict _
  have hgt_total := natVecGt_of_ge_gt hge1 (natVecGt_of_gt_ge hgt_step hge2)
  have hlt : evalNatWordRL I (u ++ List.replicate (k + q * fact (d + 1)) a ++ v) (fun _ => 0) ⟨0, hd⟩ <
             evalNatWordRL I (u ++ List.replicate k a ++ v) (fun _ => 0) ⟨0, hd⟩ := hgt_total.1
  rw [evalNatWordRL_zero_eq_homog hd, evalNatWordRL_zero_eq_homog hd] at hlt
  simp only [wordMatRL_append, wordMatRL_replicate] at hlt
  have hpump := nat_sandwich_pump_ge
    (wordMatRL (fun s => homogNat (I s)) u)
    (homogNat (I a))
    (wordMatRL (fun s => homogNat (I s)) v)
    k q hk ⟨0, by omega⟩ ⟨d, Nat.lt_succ_self d⟩
  omega

/-- Generic Walk-Pumping Barrier: Natural Affine WEAKLY Monotone Right (Reversed) Top-Termination. -/
theorem nat_no_rightTop_LR {Sym : Type} {d : Nat} (hd : 0 < d) (I : Sym → NatAff d)
    (R : SRS Sym) (r0 : Rule Sym)
    (hweak : ∀ r ∈ R, ∀ x, natVecGe (evalNatWordLR I r.1 x) (evalNatWordLR I r.2 x))
    (hstrict : ∀ x, natVecGt hd (evalNatWordLR I r0.1 x) (evalNatWordLR I r0.2 x))
    (u v : List Sym) (a : Sym) (k q : Nat) (hk : d + 1 ≤ k)
    (hderiv : RewWithRightTop R r0 (u ++ List.replicate k a ++ v)
                                   (u ++ List.replicate (k + q * fact (d + 1)) a ++ v)) :
    False := by
  let Rrev : SRS Sym := R.map (fun r => (r.1.reverse, r.2.reverse))
  have hstep_rev : ∀ {r w₁ w₂}, Step R r w₁ w₂ → Step Rrev (r.1.reverse, r.2.reverse) w₁.reverse w₂.reverse := by
    intro r w₁ w₂ ⟨hr, pre, suf, h1, h2⟩
    refine ⟨List.mem_map.mpr ⟨r, hr, rfl⟩, suf.reverse, pre.reverse, ?_, ?_⟩
    · rw [h1]; simp [List.reverse_append, List.append_assoc]
    · rw [h2]; simp [List.reverse_append, List.append_assoc]
  have hrew_rev : ∀ {w₁ w₂}, Rew R w₁ w₂ → Rew Rrev w₁.reverse w₂.reverse := by
    intro w₁ w₂ h
    induction h with
    | refl _ => exact Rew.refl _
    | step hs _ ih => exact Rew.step (hstep_rev hs) ih
  rcases hderiv with ⟨wa, wb, h1, ⟨pre, hwa, hwb⟩, h2⟩
  have hderiv_rev : RewWithLeftTop Rrev (r0.1.reverse, r0.2.reverse)
      (v.reverse ++ List.replicate k a ++ u.reverse)
      (v.reverse ++ List.replicate (k + q * fact (d + 1)) a ++ u.reverse) := by
    refine ⟨wa.reverse, wb.reverse, ?_, ⟨pre.reverse, ?_, ?_⟩, ?_⟩
    · have h := hrew_rev h1
      simpa [List.reverse_append, List.reverse_replicate, List.append_assoc] using h
    · rw [hwa, List.reverse_append]
    · rw [hwb, List.reverse_append]
    · have h := hrew_rev h2
      simpa [List.reverse_append, List.reverse_replicate, List.append_assoc] using h
  apply nat_no_leftTop_RL hd I Rrev (r0.1.reverse, r0.2.reverse)
  · intro r hr x
    rcases List.mem_map.mp hr with ⟨r', hr', rfl⟩
    have := hweak r' hr' x
    simpa [evalNatWordLR_eq_RL_reverse] using this
  · intro x
    have := hstrict x
    simpa [evalNatWordLR_eq_RL_reverse] using this
  · exact hk
  · exact hderiv_rev

-- ── PART 2B: YAH §2.3.2 Arctic-Natural (A_N = Nat ∪ {-∞}) Matrix Interpretations

/-- Exact YAH §2.3.2 strict arctic order `≫` over `A_N = Option Nat`. -/
def aGt : Option Nat → Option Nat → Prop
  | some a, some b => b < a
  | some _, none   => True
  | none,   none   => True
  | none,   some _ => False

theorem aGt_of_gt_ge {a b c : Option Nat} (h1 : aGt a b) (h2 : aLe c b) : aGt a c := by
  cases a <;> cases b <;> cases c <;> simp [aGt, aLe] at h1 h2 ⊢ <;> omega

theorem aGt_of_ge_gt {a b c : Option Nat} (h1 : aLe b a) (h2 : aGt b c) : aGt a c := by
  cases a <;> cases b <;> cases c <;> simp [aGt, aLe] at h1 h2 ⊢ <;> omega

theorem aAdd_gt_aAdd {a b c d : Option Nat} (h1 : aGt a c) (h2 : aGt b d) :
    aGt (aAdd a b) (aAdd c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [aAdd, aGt] at h1 h2 ⊢ <;> omega

theorem aMul_gt_left (m : Option Nat) {a b : Option Nat} (h : aGt a b) :
    aGt (aMul m a) (aMul m b) := by
  cases m <;> cases a <;> cases b <;> simp [aMul, aGt] at h ⊢ <;> omega

theorem finMax_gt {d : Nat} {f g : Fin d → Option Nat} (h : ∀ i, aGt (f i) (g i)) :
    aGt (finMax f) (finMax g) := by
  have hgen : ∀ (L : List (Fin d)), aGt (listMax (L.map f)) (listMax (L.map g)) := by
    intro L
    induction L with
    | nil => trivial
    | cons a as ih =>
      simp only [List.map_cons, listMax]
      exact aAdd_gt_aAdd (h a) ih
  exact hgen (allFin d)

structure ArcticAff (d : Nat) where
  M : AMat d
  v : Fin d → Option Nat

def evalArcticAff {d : Nat} (f : ArcticAff d) (x : Fin d → Option Nat) : Fin d → Option Nat :=
  fun i => aAdd (finMax (fun j => aMul (f.M i j) (x j))) (f.v i)

def evalArcticWordRL {Sym : Type} {d : Nat} (I : Sym → ArcticAff d) :
    List Sym → (Fin d → Option Nat) → (Fin d → Option Nat)
  | [],      x => x
  | a :: ws, x => evalArcticAff (I a) (evalArcticWordRL I ws x)

def evalArcticWordLR {Sym : Type} {d : Nat} (I : Sym → ArcticAff d) :
    List Sym → (Fin d → Option Nat) → (Fin d → Option Nat)
  | [],      x => x
  | a :: ws, x => evalArcticWordLR I ws (evalArcticAff (I a) x)

theorem evalArcticWordRL_append {Sym : Type} {d : Nat} (I : Sym → ArcticAff d) (u v : List Sym)
    (x : Fin d → Option Nat) :
    evalArcticWordRL I (u ++ v) x = evalArcticWordRL I u (evalArcticWordRL I v x) := by
  induction u with
  | nil => rfl
  | cons a us ih => simp [evalArcticWordRL, ih]

theorem evalArcticWordLR_eq_RL_reverse {Sym : Type} {d : Nat} (I : Sym → ArcticAff d) (w : List Sym)
    (x : Fin d → Option Nat) :
    evalArcticWordLR I w x = evalArcticWordRL I w.reverse x := by
  induction w generalizing x with
  | nil => rfl
  | cons a ws ih =>
    simp only [evalArcticWordLR, List.reverse_cons, evalArcticWordRL_append, evalArcticWordRL]
    exact ih _

/-- YAH §2.3.2 valid domain `N × A_N^{d-1}`: coordinate 0 is finite (`≠ none`). -/
def ArcticValid {d : Nat} (hd : 0 < d) (x : Fin d → Option Nat) : Prop :=
  x ⟨0, hd⟩ ≠ none

def aVecGe {d : Nat} (x y : Fin d → Option Nat) : Prop :=
  ∀ i, aLe (y i) (x i)

def aVecGt {d : Nat} (x y : Fin d → Option Nat) : Prop :=
  ∀ i, aGt (x i) (y i)

theorem aVecGe_refl {d : Nat} (x : Fin d → Option Nat) : aVecGe x x :=
  fun i => aLe_refl (x i)

theorem aVecGe_trans {d : Nat} {x y z : Fin d → Option Nat}
    (h1 : aVecGe x y) (h2 : aVecGe y z) : aVecGe x z :=
  fun i => aLe_trans (h2 i) (h1 i)

theorem aVecGt_of_gt_ge {d : Nat} {x y z : Fin d → Option Nat}
    (h1 : aVecGt x y) (h2 : aVecGe y z) : aVecGt x z :=
  fun i => aGt_of_gt_ge (h1 i) (h2 i)

theorem aVecGt_of_ge_gt {d : Nat} {x y z : Fin d → Option Nat}
    (h1 : aVecGe x y) (h2 : aVecGt y z) : aVecGt x z :=
  fun i => aGt_of_ge_gt (h1 i) (h2 i)

theorem evalArcticAff_valid {d : Nat} (hd : 0 < d) (f : ArcticAff d)
    (hdom : f.M ⟨0, hd⟩ ⟨0, hd⟩ ≠ none ∨ f.v ⟨0, hd⟩ ≠ none)
    {x : Fin d → Option Nat} (hx : ArcticValid hd x) :
    ArcticValid hd (evalArcticAff f x) := by
  unfold ArcticValid evalArcticAff
  intro hnone
  rcases hdom with hm | hv
  · cases hmx : f.M ⟨0, hd⟩ ⟨0, hd⟩ with
    | none => exact hm hmx
    | some m =>
      cases hxv : x ⟨0, hd⟩ with
      | none => exact hx hxv
      | some xv =>
        have hle1 : aLe (some (m + xv)) (finMax (fun j => aMul (f.M ⟨0, hd⟩ j) (x j))) := by
          have := le_listMax_of_mem (fun j => aMul (f.M ⟨0, hd⟩ j) (x j)) (mem_allFin ⟨0, hd⟩)
          simpa [finMax, hmx, hxv, aMul] using this
        have hle2 := aLe_trans hle1 (aAdd_le_left _ (f.v ⟨0, hd⟩))
        rw [hnone] at hle2
        exact hle2
  · cases hvv : f.v ⟨0, hd⟩ with
    | none => exact hv hvv
    | some vv =>
      have hle2 := aAdd_le_right (finMax (fun j => aMul (f.M ⟨0, hd⟩ j) (x j))) (f.v ⟨0, hd⟩)
      rw [hnone, hvv] at hle2
      exact hle2

theorem evalArcticWordRL_valid {Sym : Type} {d : Nat} (hd : 0 < d) (I : Sym → ArcticAff d)
    (hdom : ∀ s, (I s).M ⟨0, hd⟩ ⟨0, hd⟩ ≠ none ∨ (I s).v ⟨0, hd⟩ ≠ none)
    (w : List Sym) {x : Fin d → Option Nat} (hx : ArcticValid hd x) :
    ArcticValid hd (evalArcticWordRL I w x) := by
  induction w with
  | nil => exact hx
  | cons a ws ih => exact evalArcticAff_valid hd (I a) (hdom a) ih

theorem evalArcticAff_mono {d : Nat} (f : ArcticAff d) {x y : Fin d → Option Nat} (h : aVecGe x y) :
    aVecGe (evalArcticAff f x) (evalArcticAff f y) := by
  intro i
  simp only [evalArcticAff]
  have h1 : aLe (finMax (fun j => aMul (f.M i j) (y j))) (finMax (fun j => aMul (f.M i j) (x j))) :=
    finMax_mono (fun j => aMul_le_aMul (aLe_refl _) (h j))
  apply aAdd_lub
  · exact aLe_trans h1 (aAdd_le_left _ _)
  · exact aAdd_le_right _ _

theorem evalArcticAff_strictMono {d : Nat} (f : ArcticAff d) (hv : ∀ i, f.v i = none)
    {x y : Fin d → Option Nat} (h : aVecGt x y) :
    aVecGt (evalArcticAff f x) (evalArcticAff f y) := by
  intro i
  simp only [evalArcticAff, hv i, aAdd_none_right]
  exact finMax_gt (fun j => aMul_gt_left (f.M i j) (h j))

theorem evalArcticWordRL_mono {Sym : Type} {d : Nat} (I : Sym → ArcticAff d) (w : List Sym)
    {x y : Fin d → Option Nat} (h : aVecGe x y) :
    aVecGe (evalArcticWordRL I w x) (evalArcticWordRL I w y) := by
  induction w with
  | nil => exact h
  | cons a ws ih => exact evalArcticAff_mono (I a) ih

theorem evalArcticWordRL_strictMono {Sym : Type} {d : Nat} (I : Sym → ArcticAff d)
    (hv : ∀ s i, (I s).v i = none) (w : List Sym)
    {x y : Fin d → Option Nat} (h : aVecGt x y) :
    aVecGt (evalArcticWordRL I w x) (evalArcticWordRL I w y) := by
  induction w with
  | nil => exact h
  | cons a ws ih => exact evalArcticAff_strictMono (I a) (hv a) ih

/-- Homogenization of `ArcticAff d` to a `(d + 1) × (d + 1)` arctic-natural matrix. -/
def homogArctic {d : Nat} (f : ArcticAff d) : AMat (d + 1) :=
  fun i j =>
    if hi : i.val < d then
      if hj : j.val < d then f.M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else f.v ⟨i.val, hi⟩
    else
      if j.val < d then none else some 0

def vecExtArctic {d : Nat} (x : Fin d → Option Nat) : Fin (d + 1) → Option Nat :=
  fun i => if hi : i.val < d then x ⟨i.val, hi⟩ else some 0

private theorem aMatVec_homogArctic {d : Nat} (f : ArcticAff d) (x : Fin d → Option Nat)
    (i : Fin (d + 1)) :
    finMax (fun j => aMul (homogArctic f i j) (vecExtArctic x j)) =
      vecExtArctic (evalArcticAff f x) i := by
  rw [finMax_succ]
  by_cases hi : i.val < d
  · simp only [homogArctic, vecExtArctic, hi, ↓reduceDIte, Nat.lt_irrefl, aMul_zero_right, evalArcticAff]
    congr 1
    congr 1; funext j
    simp [j.isLt]
  · simp only [homogArctic, vecExtArctic, hi, ↓reduceDIte, Nat.lt_irrefl, aMul_zero_right]
    have hnone : finMax (fun j : Fin d => aMul (if j.val < d then none else some 0)
        (if hj : j.val < d then x ⟨j.val, hj⟩ else some 0)) = none := by
      have : (fun j : Fin d => aMul (if j.val < d then none else some 0)
          (if hj : j.val < d then x ⟨j.val, hj⟩ else some 0)) = fun _ => none := by
        funext j; simp [j.isLt, aMul_none_left]
      rw [this]
      have hgen : ∀ (L : List (Fin d)), listMax (L.map (fun _ => none)) = none := by
        intro L
        induction L with | nil => rfl | cons _ as ih => simp [listMax, ih, aAdd]
      exact hgen (allFin d)
    rw [hnone]; rfl

private theorem aWordMatRL_homogArctic {Sym : Type} {d : Nat} (I : Sym → ArcticAff d) (w : List Sym)
    (x : Fin d → Option Nat) (i : Fin (d + 1)) :
    finMax (fun j => aMul (aWordMatRL (fun s => homogArctic (I s)) w i j) (vecExtArctic x j)) =
      vecExtArctic (evalArcticWordRL I w x) i := by
  induction w generalizing i with
  | nil =>
    simp only [aWordMatRL, evalArcticWordRL]
    rw [finMax_eq_single_pub _ i]
    · simp [aMatId, aMul_zero_left]
    · intro k hki; simp [aMatId, Ne.symm hki, aMul_none_left]
  | cons a ws ih =>
    simp only [aWordMatRL, aMatMul, evalArcticWordRL]
    have h1 : finMax (fun j => aMul (finMax (fun k => aMul (homogArctic (I a) i k)
                (aWordMatRL (fun s => homogArctic (I s)) ws k j))) (vecExtArctic x j)) =
              finMax (fun j => finMax (fun k => aMul (homogArctic (I a) i k)
                (aMul (aWordMatRL (fun s => homogArctic (I s)) ws k j) (vecExtArctic x j)))) := by
      congr 1; funext j
      unfold finMax
      rw [listMax_aMul_right, List.map_map]
      congr 2; funext k; exact aMul_assoc _ _ _
    rw [h1, finMax_comm]
    have h2 : finMax (fun k => finMax (fun j => aMul (homogArctic (I a) i k)
                (aMul (aWordMatRL (fun s => homogArctic (I s)) ws k j) (vecExtArctic x j)))) =
              finMax (fun k => aMul (homogArctic (I a) i k)
                (finMax (fun j => aMul (aWordMatRL (fun s => homogArctic (I s)) ws k j) (vecExtArctic x j)))) := by
      congr 1; funext k
      unfold finMax
      rw [listMax_aMul_left, List.map_map]
      rfl
    rw [h2]
    have h3 : (fun k => aMul (homogArctic (I a) i k)
                (finMax (fun j => aMul (aWordMatRL (fun s => homogArctic (I s)) ws k j) (vecExtArctic x j)))) =
              (fun k => aMul (homogArctic (I a) i k) (vecExtArctic (evalArcticWordRL I ws x) k)) := by
      funext k; rw [ih k]
    rw [h3, aMatVec_homogArctic]

def xArcticInit (d : Nat) : Fin d → Option Nat :=
  fun i => if i.val = 0 then some 0 else none

theorem xArcticInit_valid {d : Nat} (hd : 0 < d) : ArcticValid hd (xArcticInit d) := by
  simp [ArcticValid, xArcticInit]

def EArcticInit (d : Nat) : AMat (d + 1) :=
  fun i j => if j.val = 0 ∧ (i.val = 0 ∨ i.val = d) then some 0 else none

theorem evalArcticWordRL_init_eq_homog {Sym : Type} {d : Nat} (hd : 0 < d) (I : Sym → ArcticAff d) (w : List Sym) :
    evalArcticWordRL I w (xArcticInit d) ⟨0, hd⟩ =
      aMatMul (aWordMatRL (fun s => homogArctic (I s)) w) (EArcticInit d) ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  have h := aWordMatRL_homogArctic I w (xArcticInit d) ⟨0, by omega⟩
  simp only [vecExtArctic, hd, ↓reduceDIte] at h
  rw [← h]
  simp only [aMatMul]
  congr 1; funext j
  congr 1
  by_cases hj : j.val < d
  · by_cases hj0 : j.val = 0
    · simp [xArcticInit, EArcticInit, hj0]
    · have hne : j.val ≠ d := by omega
      simp [xArcticInit, EArcticInit, hj, hj0, hne]
  · have hjd : j.val = d := by have := j.isLt; omega
    simp [EArcticInit, hjd]

theorem evalArcticWordRL_rew_ge {Sym : Type} {d : Nat} (hd : 0 < d) (I : Sym → ArcticAff d)
    (hdom : ∀ s, (I s).M ⟨0, hd⟩ ⟨0, hd⟩ ≠ none ∨ (I s).v ⟨0, hd⟩ ≠ none)
    (R : SRS Sym)
    (hweak : ∀ r ∈ R, ∀ x, ArcticValid hd x → aVecGe (evalArcticWordRL I r.1 x) (evalArcticWordRL I r.2 x))
    {w₁ w₂ : List Sym} (hrew : Rew R w₁ w₂) {x : Fin d → Option Nat} (hx : ArcticValid hd x) :
    aVecGe (evalArcticWordRL I w₁ x) (evalArcticWordRL I w₂ x) := by
  induction hrew with
  | refl _ => exact aVecGe_refl _
  | step hs _ ih =>
    rcases hs with ⟨hr, pre, suf, rfl, rfl⟩
    apply aVecGe_trans _ ih
    simp only [evalArcticWordRL_append]
    exact evalArcticWordRL_mono I pre (hweak _ hr _ (evalArcticWordRL_valid hd I hdom suf hx))

private theorem aGt_not_aLe_of_valid {x y : Option Nat} (hy : y ≠ none) (hgt : aGt x y) (hle : aLe x y) : False := by
  cases x <;> cases y <;> simp [aGt, aLe] at hy hgt hle <;> omega

/-- Generic Walk-Pumping Barrier: Arctic-Natural (`A_N`) Extended Monotone (RL). -/
theorem arctic_no_direct_RL {Sym : Type} {d : Nat} (hd : 0 < d) (I : Sym → ArcticAff d)
    (hv : ∀ s i, (I s).v i = none)
    (hdiag : ∀ s, (I s).M ⟨0, hd⟩ ⟨0, hd⟩ ≠ none)
    (R : SRS Sym) (r0 : Rule Sym)
    (hweak : ∀ r ∈ R, ∀ x, ArcticValid hd x → aVecGe (evalArcticWordRL I r.1 x) (evalArcticWordRL I r.2 x))
    (hstrict : ∀ x, ArcticValid hd x → aVecGt (evalArcticWordRL I r0.1 x) (evalArcticWordRL I r0.2 x))
    (u v : List Sym) (a : Sym) (k q : Nat) (hk : d + 1 ≤ k)
    (hderiv : RewWith R r0 (u ++ List.replicate k a ++ v)
                           (u ++ List.replicate (k + q * fact (d + 1)) a ++ v)) :
    False := by
  have hdom : ∀ s, (I s).M ⟨0, hd⟩ ⟨0, hd⟩ ≠ none ∨ (I s).v ⟨0, hd⟩ ≠ none := fun s => Or.inl (hdiag s)
  rcases hderiv with ⟨wa, wb, h1, ⟨_, pre, suf, rfl, rfl⟩, h2⟩
  have hx0 := xArcticInit_valid hd
  have hge1 := evalArcticWordRL_rew_ge hd I hdom R hweak h1 hx0
  have hge2 := evalArcticWordRL_rew_ge hd I hdom R hweak h2 hx0
  have hgt_step : aVecGt (evalArcticWordRL I (pre ++ r0.1 ++ suf) (xArcticInit d))
                         (evalArcticWordRL I (pre ++ r0.2 ++ suf) (xArcticInit d)) := by
    simp only [evalArcticWordRL_append]
    exact evalArcticWordRL_strictMono I hv pre (hstrict _ (evalArcticWordRL_valid hd I hdom suf hx0))
  have hgt_total := aVecGt_of_ge_gt hge1 (aVecGt_of_gt_ge hgt_step hge2)
  have hgt0 := hgt_total ⟨0, hd⟩
  have hval_hi := evalArcticWordRL_valid hd I hdom (u ++ List.replicate (k + q * fact (d + 1)) a ++ v) hx0
  unfold ArcticValid at hval_hi
  rw [evalArcticWordRL_init_eq_homog hd, evalArcticWordRL_init_eq_homog hd] at hgt0
  rw [evalArcticWordRL_init_eq_homog hd] at hval_hi
  simp only [aWordMatRL_append, aWordMatRL_replicate, aMatMul_assoc] at hgt0 hval_hi
  have hpump := arctic_sandwich_pump_ge
    (aWordMatRL (fun s => homogArctic (I s)) u)
    (homogArctic (I a))
    (aMatMul (aWordMatRL (fun s => homogArctic (I s)) v) (EArcticInit d))
    k q hk ⟨0, by omega⟩ ⟨0, by omega⟩
  simp only [aMatMul_assoc] at hpump
  exact aGt_not_aLe_of_valid hval_hi hgt0 hpump

/-- Generic Walk-Pumping Barrier: Arctic-Natural (`A_N`) Extended Monotone (LR = Reversed). -/
theorem arctic_no_direct_LR {Sym : Type} {d : Nat} (hd : 0 < d) (I : Sym → ArcticAff d)
    (hv : ∀ s i, (I s).v i = none)
    (hdiag : ∀ s, (I s).M ⟨0, hd⟩ ⟨0, hd⟩ ≠ none)
    (R : SRS Sym) (r0 : Rule Sym)
    (hweak : ∀ r ∈ R, ∀ x, ArcticValid hd x → aVecGe (evalArcticWordLR I r.1 x) (evalArcticWordLR I r.2 x))
    (hstrict : ∀ x, ArcticValid hd x → aVecGt (evalArcticWordLR I r0.1 x) (evalArcticWordLR I r0.2 x))
    (u v : List Sym) (a : Sym) (k q : Nat) (hk : d + 1 ≤ k)
    (hderiv : RewWith R r0 (u ++ List.replicate k a ++ v)
                           (u ++ List.replicate (k + q * fact (d + 1)) a ++ v)) :
    False := by
  let Rrev : SRS Sym := R.map (fun r => (r.1.reverse, r.2.reverse))
  have hstep_rev : ∀ {r w₁ w₂}, Step R r w₁ w₂ → Step Rrev (r.1.reverse, r.2.reverse) w₁.reverse w₂.reverse := by
    intro r w₁ w₂ ⟨hr, pre, suf, h1, h2⟩
    refine ⟨List.mem_map.mpr ⟨r, hr, rfl⟩, suf.reverse, pre.reverse, ?_, ?_⟩
    · rw [h1]; simp [List.reverse_append, List.append_assoc]
    · rw [h2]; simp [List.reverse_append, List.append_assoc]
  have hrew_rev : ∀ {w₁ w₂}, Rew R w₁ w₂ → Rew Rrev w₁.reverse w₂.reverse := by
    intro w₁ w₂ h
    induction h with
    | refl _ => exact Rew.refl _
    | step hs _ ih => exact Rew.step (hstep_rev hs) ih
  rcases hderiv with ⟨wa, wb, h1, hs, h2⟩
  have hderiv_rev : RewWith Rrev (r0.1.reverse, r0.2.reverse)
      (v.reverse ++ List.replicate k a ++ u.reverse)
      (v.reverse ++ List.replicate (k + q * fact (d + 1)) a ++ u.reverse) := by
    refine ⟨wa.reverse, wb.reverse, ?_, hstep_rev hs, ?_⟩
    · have h := hrew_rev h1
      simpa [List.reverse_append, List.reverse_replicate, List.append_assoc] using h
    · have h := hrew_rev h2
      simpa [List.reverse_append, List.reverse_replicate, List.append_assoc] using h
  apply arctic_no_direct_RL hd I hv hdiag Rrev (r0.1.reverse, r0.2.reverse)
  · intro r hr x hx
    rcases List.mem_map.mp hr with ⟨r', hr', rfl⟩
    have := hweak r' hr' x hx
    simpa [evalArcticWordLR_eq_RL_reverse] using this
  · intro x hx
    have := hstrict x hx
    simpa [evalArcticWordLR_eq_RL_reverse] using this
  · exact hk
  · exact hderiv_rev

/-- Generic Walk-Pumping Barrier: Arctic-Natural (`A_N`) WEAKLY Monotone Left Top-Termination
    (allows arbitrary finite offsets `v_σ ∈ A_N^d`!). -/
theorem arctic_no_leftTop_RL {Sym : Type} {d : Nat} (hd : 0 < d) (I : Sym → ArcticAff d)
    (hdom : ∀ s, (I s).M ⟨0, hd⟩ ⟨0, hd⟩ ≠ none ∨ (I s).v ⟨0, hd⟩ ≠ none)
    (R : SRS Sym) (r0 : Rule Sym)
    (hweak : ∀ r ∈ R, ∀ x, ArcticValid hd x → aVecGe (evalArcticWordRL I r.1 x) (evalArcticWordRL I r.2 x))
    (hstrict : ∀ x, ArcticValid hd x → aVecGt (evalArcticWordRL I r0.1 x) (evalArcticWordRL I r0.2 x))
    (u v : List Sym) (a : Sym) (k q : Nat) (hk : d + 1 ≤ k)
    (hderiv : RewWithLeftTop R r0 (u ++ List.replicate k a ++ v)
                                  (u ++ List.replicate (k + q * fact (d + 1)) a ++ v)) :
    False := by
  rcases hderiv with ⟨wa, wb, h1, ⟨suf, rfl, rfl⟩, h2⟩
  have hx0 := xArcticInit_valid hd
  have hge1 := evalArcticWordRL_rew_ge hd I hdom R hweak h1 hx0
  have hge2 := evalArcticWordRL_rew_ge hd I hdom R hweak h2 hx0
  have hgt_step : aVecGt (evalArcticWordRL I (r0.1 ++ suf) (xArcticInit d))
                         (evalArcticWordRL I (r0.2 ++ suf) (xArcticInit d)) := by
    simp only [evalArcticWordRL_append]
    exact hstrict _ (evalArcticWordRL_valid hd I hdom suf hx0)
  have hgt_total := aVecGt_of_ge_gt hge1 (aVecGt_of_gt_ge hgt_step hge2)
  have hgt0 := hgt_total ⟨0, hd⟩
  have hval_hi := evalArcticWordRL_valid hd I hdom (u ++ List.replicate (k + q * fact (d + 1)) a ++ v) hx0
  unfold ArcticValid at hval_hi
  rw [evalArcticWordRL_init_eq_homog hd, evalArcticWordRL_init_eq_homog hd] at hgt0
  rw [evalArcticWordRL_init_eq_homog hd] at hval_hi
  simp only [aWordMatRL_append, aWordMatRL_replicate, aMatMul_assoc] at hgt0 hval_hi
  have hpump := arctic_sandwich_pump_ge
    (aWordMatRL (fun s => homogArctic (I s)) u)
    (homogArctic (I a))
    (aMatMul (aWordMatRL (fun s => homogArctic (I s)) v) (EArcticInit d))
    k q hk ⟨0, by omega⟩ ⟨0, by omega⟩
  simp only [aMatMul_assoc] at hpump
  exact aGt_not_aLe_of_valid hval_hi hgt0 hpump

/-- Generic Walk-Pumping Barrier: Arctic-Natural (`A_N`) WEAKLY Monotone Right (Reversed) Top-Termination. -/
theorem arctic_no_rightTop_LR {Sym : Type} {d : Nat} (hd : 0 < d) (I : Sym → ArcticAff d)
    (hdom : ∀ s, (I s).M ⟨0, hd⟩ ⟨0, hd⟩ ≠ none ∨ (I s).v ⟨0, hd⟩ ≠ none)
    (R : SRS Sym) (r0 : Rule Sym)
    (hweak : ∀ r ∈ R, ∀ x, ArcticValid hd x → aVecGe (evalArcticWordLR I r.1 x) (evalArcticWordLR I r.2 x))
    (hstrict : ∀ x, ArcticValid hd x → aVecGt (evalArcticWordLR I r0.1 x) (evalArcticWordLR I r0.2 x))
    (u v : List Sym) (a : Sym) (k q : Nat) (hk : d + 1 ≤ k)
    (hderiv : RewWithRightTop R r0 (u ++ List.replicate k a ++ v)
                                   (u ++ List.replicate (k + q * fact (d + 1)) a ++ v)) :
    False := by
  let Rrev : SRS Sym := R.map (fun r => (r.1.reverse, r.2.reverse))
  have hstep_rev : ∀ {r w₁ w₂}, Step R r w₁ w₂ → Step Rrev (r.1.reverse, r.2.reverse) w₁.reverse w₂.reverse := by
    intro r w₁ w₂ ⟨hr, pre, suf, h1, h2⟩
    refine ⟨List.mem_map.mpr ⟨r, hr, rfl⟩, suf.reverse, pre.reverse, ?_, ?_⟩
    · rw [h1]; simp [List.reverse_append, List.append_assoc]
    · rw [h2]; simp [List.reverse_append, List.append_assoc]
  have hrew_rev : ∀ {w₁ w₂}, Rew R w₁ w₂ → Rew Rrev w₁.reverse w₂.reverse := by
    intro w₁ w₂ h
    induction h with
    | refl _ => exact Rew.refl _
    | step hs _ ih => exact Rew.step (hstep_rev hs) ih
  rcases hderiv with ⟨wa, wb, h1, ⟨pre, hwa, hwb⟩, h2⟩
  have hderiv_rev : RewWithLeftTop Rrev (r0.1.reverse, r0.2.reverse)
      (v.reverse ++ List.replicate k a ++ u.reverse)
      (v.reverse ++ List.replicate (k + q * fact (d + 1)) a ++ u.reverse) := by
    refine ⟨wa.reverse, wb.reverse, ?_, ⟨pre.reverse, ?_, ?_⟩, ?_⟩
    · have h := hrew_rev h1
      simpa [List.reverse_append, List.reverse_replicate, List.append_assoc] using h
    · rw [hwa, List.reverse_append]
    · rw [hwb, List.reverse_append]
    · have h := hrew_rev h2
      simpa [List.reverse_append, List.reverse_replicate, List.append_assoc] using h
  apply arctic_no_leftTop_RL hd I hdom Rrev (r0.1.reverse, r0.2.reverse)
  · intro r hr x hx
    rcases List.mem_map.mp hr with ⟨r', hr', rfl⟩
    have := hweak r' hr' x hx
    simpa [evalArcticWordLR_eq_RL_reverse] using this
  · intro x hx
    have := hstrict x hx
    simpa [evalArcticWordLR_eq_RL_reverse] using this
  · exact hk
  · exact hderiv_rev

-- ── Generic Abstract Well-Order Definitions (Zero Imports) ───────────────────

structure WellOrder (α : Type) where
  lt         : α → α → Prop
  irrefl     : ∀ a, ¬ lt a a
  trans      : ∀ {a b c}, lt a b → lt b c → lt a c
  trichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a
  wf         : WellFounded lt

def WellOrder.le {α : Type} (W : WellOrder α) (a b : α) : Prop :=
  W.lt a b ∨ a = b

theorem WellOrder.le_refl {α : Type} (W : WellOrder α) (a : α) : W.le a a :=
  Or.inr rfl

theorem WellOrder.le_trans {α : Type} (W : WellOrder α) {a b c : α}
    (h1 : W.le a b) (h2 : W.le b c) : W.le a c := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (W.trans h1 h2)
    · exact Or.inl h1
  · exact h2

theorem WellOrder.le_antisymm {α : Type} (W : WellOrder α) {a b : α}
    (h1 : W.le a b) (h2 : W.le b a) : a = b := by
  rcases h1 with h1 | heq
  · rcases h2 with h2 | heq'
    · exact False.elim (W.irrefl a (W.trans h1 h2))
    · exact heq'.symm
  · exact heq

def StrictMonoWO {α : Type} (W : WellOrder α) (g : α → α) : Prop :=
  ∀ a b, W.lt a b → W.lt (g a) (g b)

theorem mono_of_strictMonoWO {α : Type} (W : WellOrder α) {g : α → α}
    (hg : StrictMonoWO W g) {a b : α} (h : W.le a b) : W.le (g a) (g b) := by
  rcases h with hlt | rfl
  · exact Or.inl (hg a b hlt)
  · exact Or.inr rfl

theorem le_of_strictMonoWO {α : Type} (W : WellOrder α) {g : α → α}
    (hg : StrictMonoWO W g) {a b : α} (h : W.le (g a) (g b)) : W.le a b := by
  rcases W.trichotomy a b with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr heq
  · exfalso
    have hlt' := hg b a hgt
    rcases h with hlt2 | heq2
    · exact W.irrefl (g a) (W.trans hlt2 hlt')
    · rw [heq2] at hlt'
      exact W.irrefl (g b) hlt'

theorem inj_of_strictMonoWO {α : Type} (W : WellOrder α) {g : α → α}
    (hg : StrictMonoWO W g) {a b : α} (h : g a = g b) : a = b :=
  W.le_antisymm (le_of_strictMonoWO W hg (Or.inr h)) (le_of_strictMonoWO W hg (Or.inr h.symm))

theorem inflationary_of_strictMonoWO {α : Type} (W : WellOrder α) {g : α → α}
    (hg : StrictMonoWO W g) (x : α) : W.le x (g x) := by
  refine W.wf.induction (C := fun a => W.le a (g a)) x (fun a ih => ?_)
  rcases W.trichotomy a (g a) with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr heq
  · exfalso
    have h1 : W.le (g a) (g (g a)) := ih (g a) hgt
    have h2 : W.lt (g (g a)) (g a) := hg (g a) a hgt
    rcases h1 with hlt1 | heq1
    · exact W.irrefl (g a) (W.trans hlt1 h2)
    · rw [← heq1] at h2
      exact W.irrefl (g a) h2

def evalEndoLR {Sym α : Type} (I : Sym → α → α) : List Sym → α → α
  | [],      x => x
  | s :: ws, x => evalEndoLR I ws (I s x)

def evalEndoRL {Sym α : Type} (I : Sym → α → α) : List Sym → α → α
  | [],      x => x
  | s :: ws, x => I s (evalEndoRL I ws x)

/-- Lexicographic order on `Nat × Nat` (order type `ω²`). -/
def lexLt (p q : Nat × Nat) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

def lexLe (p q : Nat × Nat) : Prop :=
  lexLt p q ∨ p = q

theorem lexWO_wf : WellFounded lexLt := by
  have hacc : ∀ a b, Acc lexLt (a, b) := by
    intro a
    induction a using Nat.strongRecOn with
    | ind a iha =>
      intro b
      induction b using Nat.strongRecOn with
      | ind b ihb =>
        refine Acc.intro (a, b) (fun ⟨a', b'⟩ hlt => ?_)
        rcases hlt with h1 | ⟨rfl, h2⟩
        · exact iha a' h1 b'
        · exact ihb b' h2
  exact ⟨fun ⟨a, b⟩ => hacc a b⟩

def omega2WO : WellOrder (Nat × Nat) where
  lt := lexLt
  irrefl := by rintro ⟨a, b⟩ (h | ⟨_, h⟩) <;> omega
  trans := by
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ (h1 | ⟨rfl, h1⟩) (h2 | ⟨rfl, h2⟩)
    · exact Or.inl (by omega)
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr ⟨rfl, by omega⟩
  trichotomy := by
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩
    by_cases h1 : a1 < a2
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : a2 < a1
      · exact Or.inr (Or.inr (Or.inl h2))
      · have ha : a1 = a2 := by omega
        subst ha
        by_cases hb1 : b1 < b2
        · exact Or.inl (Or.inr ⟨rfl, hb1⟩)
        · by_cases hb2 : b2 < b1
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, hb2⟩))
          · exact Or.inr (Or.inl (by congr; omega))
  wf := lexWO_wf

end MatrixBarriers

-- ============================================================================
-- SECTION 3: LUKE SCHAEFFER'S 7-RULE HYBRID COLLATZ SRS `L` (YAH §3.3)
--   Dimension-free Natural & Arctic-Natural (A_N = Nat ∪ {-∞}) matrix barriers,
--   left/right weakly monotone top-termination barriers, 3-rule transfinite
--   well-order collapse, exact 3-rule minimality, and sharp ω² escape witnesses
-- ============================================================================

namespace CollatzL

open WalkPumping MatrixBarriers

inductive LSym where
  | L | R | f | c0 | i
  deriving DecidableEq

open LSym

def rL_fR  : Rule LSym := ([f, R], [R])
def rL_fiR : Rule LSym := ([f, i, R], [c0, i, i, R])
def rL_fii : Rule LSym := ([f, i, i], [i, f])
def rL_i0  : Rule LSym := ([i, c0], [c0, i, i, i])
def rL_f0  : Rule LSym := ([f, c0], [c0, f])
def rL_Li  : Rule LSym := ([L, i], [L, f])
def rL_L0  : Rule LSym := ([L, c0], [L, f, i])

def collatzLRules : SRS LSym :=
  [rL_fR, rL_fiR, rL_fii, rL_i0, rL_f0, rL_Li, rL_L0]

private theorem replicate_add {α : Type} (a b : Nat) (x : α) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp [List.replicate]
  | succ a ih => rw [Nat.succ_add]; simp only [List.replicate_succ, ih, List.cons_append]

private theorem push_f_generic {R : SRS LSym} (hr : rL_fii ∈ R) (k : Nat) (p q : List LSym) :
    Rew R (p ++ [f] ++ List.replicate (2 * k) i ++ q)
          (p ++ List.replicate k i ++ [f] ++ q) := by
  induction k generalizing p with
  | zero => simp [List.replicate]; exact Rew.refl _
  | succ k ih =>
    have hstep : Step R rL_fii
        (p ++ [f] ++ List.replicate (2 * (k + 1)) i ++ q)
        ((p ++ [i]) ++ [f] ++ List.replicate (2 * k) i ++ q) := by
      refine ⟨hr, p, List.replicate (2 * k) i ++ q, ?_, ?_⟩
      · have h2 : 2 * (k + 1) = 2 + 2 * k := by omega
        rw [h2, replicate_add]; simp [rL_fii, List.replicate, List.append_assoc]
      · simp [rL_fii, List.append_assoc]
    have hrest := ih (p ++ [i])
    have hgoal : (p ++ [i]) ++ List.replicate k i ++ [f] ++ q =
        p ++ List.replicate (k + 1) i ++ [f] ++ q := by
      have h1 : k + 1 = 1 + k := by omega
      rw [h1, replicate_add]; simp [List.replicate, List.append_assoc]
    rw [hgoal] at hrest
    exact Rew.step hstep hrest

private theorem push_f_uses_r3 {R : SRS LSym} (hr : rL_fii ∈ R) (k : Nat) (hk : 1 ≤ k)
    (p q : List LSym) :
    RewWith R rL_fii (p ++ [f] ++ List.replicate (2 * k) i ++ q)
                     (p ++ List.replicate k i ++ [f] ++ q) := by
  cases k with
  | zero => omega
  | succ k' =>
    have hstep : Step R rL_fii
        (p ++ [f] ++ List.replicate (2 * (k' + 1)) i ++ q)
        ((p ++ [i]) ++ [f] ++ List.replicate (2 * k') i ++ q) := by
      refine ⟨hr, p, List.replicate (2 * k') i ++ q, ?_, ?_⟩
      · have h2 : 2 * (k' + 1) = 2 + 2 * k' := by omega
        rw [h2, replicate_add]; simp [rL_fii, List.replicate, List.append_assoc]
      · simp [rL_fii, List.append_assoc]
    have hrest := push_f_generic hr k' (p ++ [i]) q
    have hgoal : (p ++ [i]) ++ List.replicate k' i ++ [f] ++ q =
        p ++ List.replicate (k' + 1) i ++ [f] ++ q := by
      have h1 : k' + 1 = 1 + k' := by omega
      rw [h1, replicate_add]; simp [List.replicate, List.append_assoc]
    rw [hgoal] at hrest
    exact ⟨_, _, Rew.refl _, hstep, hrest⟩

private theorem push_0_generic {R : SRS LSym} (hr : rL_i0 ∈ R) (k : Nat) (p q : List LSym) :
    Rew R (p ++ List.replicate k i ++ [c0] ++ q)
          (p ++ [c0] ++ List.replicate (3 * k) i ++ q) := by
  induction k generalizing q with
  | zero => simp [List.replicate]; exact Rew.refl _
  | succ k ih =>
    have hstep : Step R rL_i0
        (p ++ List.replicate (k + 1) i ++ [c0] ++ q)
        (p ++ List.replicate k i ++ [c0] ++ (List.replicate 3 i ++ q)) := by
      refine ⟨hr, p ++ List.replicate k i, q, ?_, ?_⟩
      · rw [replicate_add k 1]; simp [rL_i0, List.replicate, List.append_assoc]
      · simp [rL_i0, List.replicate, List.append_assoc]
    have hrest := ih (List.replicate 3 i ++ q)
    have hgoal : p ++ [c0] ++ List.replicate (3 * k) i ++ (List.replicate 3 i ++ q) =
        p ++ [c0] ++ List.replicate (3 * (k + 1)) i ++ q := by
      have h3 : 3 * (k + 1) = 3 * k + 3 := by omega
      rw [h3, replicate_add]; simp [List.append_assoc]
    rw [hgoal] at hrest
    exact Rew.step hstep hrest

private theorem push_0_uses_r4 {R : SRS LSym} (hr : rL_i0 ∈ R) (k : Nat) (hk : 1 ≤ k)
    (p q : List LSym) :
    RewWith R rL_i0 (p ++ List.replicate k i ++ [c0] ++ q)
                    (p ++ [c0] ++ List.replicate (3 * k) i ++ q) := by
  cases k with
  | zero => omega
  | succ k' =>
    have hstep : Step R rL_i0
        (p ++ List.replicate (k' + 1) i ++ [c0] ++ q)
        (p ++ List.replicate k' i ++ [c0] ++ (List.replicate 3 i ++ q)) := by
      refine ⟨hr, p ++ List.replicate k' i, q, ?_, ?_⟩
      · rw [replicate_add k' 1]; simp [rL_i0, List.replicate, List.append_assoc]
      · simp [rL_i0, List.replicate, List.append_assoc]
    have hrest := push_0_generic hr k' p (List.replicate 3 i ++ q)
    have hgoal : p ++ [c0] ++ List.replicate (3 * k') i ++ (List.replicate 3 i ++ q) =
        p ++ [c0] ++ List.replicate (3 * (k' + 1)) i ++ q := by
      have h3 : 3 * (k' + 1) = 3 * k' + 3 := by omega
      rw [h3, replicate_add]; simp [List.append_assoc]
    rw [hgoal] at hrest
    exact ⟨_, _, Rew.refl _, hstep, hrest⟩

private theorem rew_odd_step_L (k : Nat) :
    Rew collatzLRules
      ([L, f] ++ List.replicate (2 * k + 1) i ++ [R])
      ([L, f] ++ List.replicate (3 * k + 3) i ++ [R]) := by
  have hr3 : rL_fii ∈ collatzLRules := by simp [collatzLRules]
  have hr2 : rL_fiR ∈ collatzLRules := by simp [collatzLRules]
  have hr4 : rL_i0  ∈ collatzLRules := by simp [collatzLRules]
  have hr7 : rL_L0  ∈ collatzLRules := by simp [collatzLRules]
  have h1 : Rew collatzLRules
      ([L, f] ++ List.replicate (2 * k + 1) i ++ [R])
      ([L] ++ List.replicate k i ++ [f, i, R]) := by
    have hp := push_f_generic hr3 k [L] [i, R]
    have heq1 : [L] ++ [f] ++ List.replicate (2 * k) i ++ [i, R] =
        [L, f] ++ List.replicate (2 * k + 1) i ++ [R] := by
      rw [replicate_add (2 * k) 1]; simp [List.replicate, List.append_assoc]
    have heq2 : [L] ++ List.replicate k i ++ [f] ++ [i, R] =
        [L] ++ List.replicate k i ++ [f, i, R] := by simp [List.append_assoc]
    rw [heq1, heq2] at hp; exact hp
  have h2 : Step collatzLRules rL_fiR
      ([L] ++ List.replicate k i ++ [f, i, R])
      ([L] ++ List.replicate k i ++ [c0, i, i, R]) :=
    ⟨hr2, [L] ++ List.replicate k i, [], by simp [rL_fiR], by simp [rL_fiR]⟩
  have h3 : Rew collatzLRules
      ([L] ++ List.replicate k i ++ [c0, i, i, R])
      ([L, c0] ++ List.replicate (3 * k + 2) i ++ [R]) := by
    have hp := push_0_generic hr4 k [L] [i, i, R]
    have heq1 : [L] ++ List.replicate k i ++ [c0] ++ [i, i, R] =
        [L] ++ List.replicate k i ++ [c0, i, i, R] := by simp [List.append_assoc]
    have heq2 : [L] ++ [c0] ++ List.replicate (3 * k) i ++ [i, i, R] =
        [L, c0] ++ List.replicate (3 * k + 2) i ++ [R] := by
      rw [replicate_add (3 * k) 2]; simp [List.replicate, List.append_assoc]
    rw [heq1, heq2] at hp; exact hp
  have h4 : Step collatzLRules rL_L0
      ([L, c0] ++ List.replicate (3 * k + 2) i ++ [R])
      ([L, f] ++ List.replicate (3 * k + 3) i ++ [R]) := by
    refine ⟨hr7, [], List.replicate (3 * k + 2) i ++ [R], ?_, ?_⟩
    · simp [rL_L0]
    · have hadd : 3 * k + 3 = 1 + (3 * k + 2) := by omega
      rw [hadd, replicate_add]; simp [rL_L0, List.replicate]
  exact h1.trans ((Rew.single h2).trans (h3.trans (Rew.single h4)))

/-- Master symbolic all-7-rules derivation for Luke Schaeffer's `L`:
    `L i^{64m+58} R →*_L L i^{81m+75} R` for all `m : Nat`!
    Uses EVERY rule in `collatzLRules`, with `L i → L f` & `L 0 → L f i` at LEFT TOP
    and `f R → R` & `f i R → 0 i i R` at RIGHT TOP. -/
theorem collatzL_master_chain (m : Nat) :
    let wStart := [L] ++ List.replicate (64 * m + 58) i ++ [R]
    let wEnd   := [L] ++ List.replicate (81 * m + 75) i ++ [R]
    (∀ r ∈ collatzLRules, RewWith collatzLRules r wStart wEnd) ∧
    (∀ r ∈ [rL_Li, rL_L0], RewWithLeftTop collatzLRules r wStart wEnd) ∧
    (∀ r ∈ [rL_fR, rL_fiR], RewWithRightTop collatzLRules r wStart wEnd) := by
  intro wStart wEnd
  have hr1 : rL_fR  ∈ collatzLRules := by simp [collatzLRules]
  have hr2 : rL_fiR ∈ collatzLRules := by simp [collatzLRules]
  have hr3 : rL_fii ∈ collatzLRules := by simp [collatzLRules]
  have hr4 : rL_i0  ∈ collatzLRules := by simp [collatzLRules]
  have hr5 : rL_f0  ∈ collatzLRules := by simp [collatzLRules]
  have hr6 : rL_Li  ∈ collatzLRules := by simp [collatzLRules]
  have hr7 : rL_L0  ∈ collatzLRules := by simp [collatzLRules]
  -- Waypoints along 64m+59 -> 96m+89 -> 144m+134 -> 72m+67 -> 108m+101 -> 162m+152 -> 81m+76
  let s1  := [L, f] ++ List.replicate (64 * m + 57) i ++ [R]
  let s2  := [L] ++ List.replicate (32 * m + 28) i ++ [f, i, R]
  let s3  := [L] ++ List.replicate (32 * m + 28) i ++ [c0, i, i, R]
  let s4  := [L, c0] ++ List.replicate (96 * m + 86) i ++ [R]
  let s5  := [L, f] ++ List.replicate (96 * m + 87) i ++ [R]
  let s6  := [L] ++ List.replicate (48 * m + 43) i ++ [f, i, R]
  let s7  := [L] ++ List.replicate (48 * m + 43) i ++ [c0, i, i, R]
  let s8  := [L, f] ++ List.replicate (48 * m + 42) i ++ [c0, i, i, R]
  let s9  := [L, f, c0] ++ List.replicate (144 * m + 128) i ++ [R]
  let s10 := [L, c0, f] ++ List.replicate (144 * m + 128) i ++ [R]
  let s11 := [L, c0] ++ List.replicate (72 * m + 64) i ++ [f, R]
  let s12 := [L, c0] ++ List.replicate (72 * m + 64) i ++ [R]
  let s13 := [L, f] ++ List.replicate (72 * m + 65) i ++ [R]
  let s17 := [L, f] ++ List.replicate (108 * m + 99) i ++ [R]
  let s21 := [L, f] ++ List.replicate (162 * m + 150) i ++ [R]
  let s22 := [L] ++ List.replicate (81 * m + 75) i ++ [f, R]
  -- Transitions:
  have t01_lt : LeftTopStep rL_Li wStart s1 := by
    refine ⟨List.replicate (64 * m + 57) i ++ [R], ?_, ?_⟩
    · have h : 64 * m + 58 = 1 + (64 * m + 57) := by omega
      change [L] ++ List.replicate (64 * m + 58) i ++ [R] = _
      rw [h, replicate_add]; simp [rL_Li, List.replicate]
    · simp [s1, rL_Li]
  have t01 : Step collatzLRules rL_Li wStart s1 := by
    rcases t01_lt with ⟨suf, h1, h2⟩
    exact ⟨hr6, [], suf, h1, h2⟩
  have t12_w : RewWith collatzLRules rL_fii s1 s2 := by
    have h := push_f_uses_r3 hr3 (32 * m + 28) (by omega) [L] [i, R]
    have h1 : [L] ++ [f] ++ List.replicate (2 * (32 * m + 28)) i ++ [i, R] = s1 := by
      have ha : 64 * m + 57 = 2 * (32 * m + 28) + 1 := by omega
      dsimp only [s1]; rw [ha, replicate_add]; simp only [List.replicate, List.append_assoc, List.cons_append, List.nil_append]
    have h2 : [L] ++ List.replicate (32 * m + 28) i ++ [f] ++ [i, R] = s2 := by
      simp [s2, List.append_assoc]
    rw [h1, h2] at h; exact h
  have t12 : Rew collatzLRules s1 s2 := by
    rcases t12_w with ⟨a, b, ha, hs, hb⟩; exact ha.trans ((Rew.single hs).trans hb)
  have t23_rt : RightTopStep rL_fiR s2 s3 :=
    ⟨[L] ++ List.replicate (32 * m + 28) i, by simp [s2, rL_fiR, List.append_assoc], by simp [s3, rL_fiR, List.append_assoc]⟩
  have t23 : Step collatzLRules rL_fiR s2 s3 := by
    rcases t23_rt with ⟨pre, h1, h2⟩
    exact ⟨hr2, pre, [], by simpa using h1, by simpa using h2⟩
  have t34_w : RewWith collatzLRules rL_i0 s3 s4 := by
    have h := push_0_uses_r4 hr4 (32 * m + 28) (by omega) [L] [i, i, R]
    have h1 : [L] ++ List.replicate (32 * m + 28) i ++ [c0] ++ [i, i, R] = s3 := by
      simp [s3, List.append_assoc]
    have h2 : [L] ++ [c0] ++ List.replicate (3 * (32 * m + 28)) i ++ [i, i, R] = s4 := by
      have ha : 96 * m + 86 = 3 * (32 * m + 28) + 2 := by omega
      dsimp only [s4]; rw [ha, replicate_add]; simp only [List.replicate, List.append_assoc, List.cons_append, List.nil_append]
    rw [h1, h2] at h; exact h
  have t34 : Rew collatzLRules s3 s4 := by
    rcases t34_w with ⟨a, b, ha, hs, hb⟩; exact ha.trans ((Rew.single hs).trans hb)
  have t45_lt : LeftTopStep rL_L0 s4 s5 := by
    refine ⟨List.replicate (96 * m + 86) i ++ [R], ?_, ?_⟩
    · simp [s4, rL_L0, List.append_assoc]
    · have ha : 96 * m + 87 = 1 + (96 * m + 86) := by omega
      dsimp only [s5]; rw [ha, replicate_add]; simp only [rL_L0, List.replicate, List.cons_append, List.nil_append]
  have t45 : Step collatzLRules rL_L0 s4 s5 := by
    rcases t45_lt with ⟨suf, h1, h2⟩
    exact ⟨hr7, [], suf, h1, h2⟩
  have t56 : Rew collatzLRules s5 s6 := by
    have h := push_f_generic hr3 (48 * m + 43) [L] [i, R]
    have h1 : [L] ++ [f] ++ List.replicate (2 * (48 * m + 43)) i ++ [i, R] = s5 := by
      have ha : 96 * m + 87 = 2 * (48 * m + 43) + 1 := by omega
      dsimp only [s5]; rw [ha, replicate_add]; simp only [List.replicate, List.append_assoc, List.cons_append, List.nil_append]
    have h2 : [L] ++ List.replicate (48 * m + 43) i ++ [f] ++ [i, R] = s6 := by
      simp [s6, List.append_assoc]
    rw [h1, h2] at h; exact h
  have t67 : Step collatzLRules rL_fiR s6 s7 :=
    ⟨hr2, [L] ++ List.replicate (48 * m + 43) i, [], by simp [s6, rL_fiR, List.append_assoc], by simp [s7, rL_fiR, List.append_assoc]⟩
  have t78 : Step collatzLRules rL_Li s7 s8 := by
    refine ⟨hr6, [], List.replicate (48 * m + 42) i ++ [c0, i, i, R], ?_, ?_⟩
    · have ha : 48 * m + 43 = 1 + (48 * m + 42) := by omega
      dsimp only [s7]; rw [ha, replicate_add]; simp only [rL_Li, List.replicate, List.cons_append, List.nil_append]
    · simp [s8, rL_Li, List.append_assoc]
  have t89 : Rew collatzLRules s8 s9 := by
    have h := push_0_generic hr4 (48 * m + 42) [L, f] [i, i, R]
    have h1 : [L, f] ++ List.replicate (48 * m + 42) i ++ [c0] ++ [i, i, R] = s8 := by
      simp [s8, List.append_assoc]
    have h2 : [L, f] ++ [c0] ++ List.replicate (3 * (48 * m + 42)) i ++ [i, i, R] = s9 := by
      have ha : 144 * m + 128 = 3 * (48 * m + 42) + 2 := by omega
      dsimp only [s9]; rw [ha, replicate_add]; simp only [List.replicate, List.append_assoc, List.cons_append, List.nil_append]
    rw [h1, h2] at h; exact h
  have t9_10 : Step collatzLRules rL_f0 s9 s10 :=
    ⟨hr5, [L], List.replicate (144 * m + 128) i ++ [R], by simp [s9, rL_f0, List.append_assoc], by simp [s10, rL_f0, List.append_assoc]⟩
  have t10_11 : Rew collatzLRules s10 s11 := by
    have h := push_f_generic hr3 (72 * m + 64) [L, c0] [R]
    have h1 : [L, c0] ++ [f] ++ List.replicate (2 * (72 * m + 64)) i ++ [R] = s10 := by
      have ha : 144 * m + 128 = 2 * (72 * m + 64) := by omega
      dsimp only [s10]; rw [ha]; simp only [List.cons_append, List.nil_append]
    have h2 : [L, c0] ++ List.replicate (72 * m + 64) i ++ [f] ++ [R] = s11 := by
      simp [s11, List.append_assoc]
    rw [h1, h2] at h; exact h
  have t11_12_rt : RightTopStep rL_fR s11 s12 :=
    ⟨[L, c0] ++ List.replicate (72 * m + 64) i, by simp [s11, rL_fR, List.append_assoc], by simp [s12, rL_fR, List.append_assoc]⟩
  have t11_12 : Step collatzLRules rL_fR s11 s12 := by
    rcases t11_12_rt with ⟨pre, h1, h2⟩
    exact ⟨hr1, pre, [], by simpa using h1, by simpa using h2⟩
  have t12_13 : Step collatzLRules rL_L0 s12 s13 := by
    refine ⟨hr7, [], List.replicate (72 * m + 64) i ++ [R], ?_, ?_⟩
    · simp [s12, rL_L0, List.append_assoc]
    · have ha : 72 * m + 65 = 1 + (72 * m + 64) := by omega
      dsimp only [s13]; rw [ha, replicate_add]; simp only [rL_L0, List.replicate, List.cons_append, List.nil_append]
  have t13_17 : Rew collatzLRules s13 s17 := by
    have h := rew_odd_step_L (36 * m + 32)
    have h1 : 2 * (36 * m + 32) + 1 = 72 * m + 65 := by omega
    have h2 : 3 * (36 * m + 32) + 3 = 108 * m + 99 := by omega
    rw [h1, h2] at h; exact h
  have t17_21 : Rew collatzLRules s17 s21 := by
    have h := rew_odd_step_L (54 * m + 49)
    have h1 : 2 * (54 * m + 49) + 1 = 108 * m + 99 := by omega
    have h2 : 3 * (54 * m + 49) + 3 = 162 * m + 150 := by omega
    rw [h1, h2] at h; exact h
  have t21_22 : Rew collatzLRules s21 s22 := by
    have h := push_f_generic hr3 (81 * m + 75) [L] [R]
    have h1 : [L] ++ [f] ++ List.replicate (2 * (81 * m + 75)) i ++ [R] = s21 := by
      have ha : 162 * m + 150 = 2 * (81 * m + 75) := by omega
      dsimp only [s21]; rw [ha]; simp only [List.cons_append, List.nil_append]
    have h2 : [L] ++ List.replicate (81 * m + 75) i ++ [f] ++ [R] = s22 := by
      simp [s22, List.append_assoc]
    rw [h1, h2] at h; exact h
  have t22_23 : Step collatzLRules rL_fR s22 wEnd :=
    ⟨hr1, [L] ++ List.replicate (81 * m + 75) i, [], by simp [s22, rL_fR, List.append_assoc], by simp [wEnd, rL_fR, List.append_assoc]⟩
  -- Chain helper paths:
  have p_1_12 : Rew collatzLRules s1 s12 :=
    t12.trans ((Rew.single t23).trans (t34.trans ((Rew.single t45).trans
      (t56.trans ((Rew.single t67).trans ((Rew.single t78).trans
        (t89.trans ((Rew.single t9_10).trans (t10_11.trans (Rew.single t11_12))))))))))
  have p_12_end : Rew collatzLRules s12 wEnd :=
    (Rew.single t12_13).trans (t13_17.trans (t17_21.trans (t21_22.trans (Rew.single t22_23))))
  have p_0_1 : Rew collatzLRules wStart s1 := Rew.single t01
  have p_0_2 : Rew collatzLRules wStart s2 := p_0_1.trans t12
  have p_0_3 : Rew collatzLRules wStart s3 := p_0_2.trans (Rew.single t23)
  have p_0_4 : Rew collatzLRules wStart s4 := p_0_3.trans t34
  have p_0_9 : Rew collatzLRules wStart s9 :=
    p_0_4.trans ((Rew.single t45).trans (t56.trans ((Rew.single t67).trans ((Rew.single t78).trans t89))))
  have p_0_11 : Rew collatzLRules wStart s11 := p_0_9.trans ((Rew.single t9_10).trans t10_11)
  have p_10_end : Rew collatzLRules s10 wEnd := t10_11.trans ((Rew.single t11_12).trans p_12_end)
  have p_5_end : Rew collatzLRules s5 wEnd :=
    t56.trans ((Rew.single t67).trans ((Rew.single t78).trans (t89.trans ((Rew.single t9_10).trans p_10_end))))
  have p_4_end : Rew collatzLRules s4 wEnd := (Rew.single t45).trans p_5_end
  have p_3_end : Rew collatzLRules s3 wEnd := t34.trans p_4_end
  have p_2_end : Rew collatzLRules s2 wEnd := (Rew.single t23).trans p_3_end
  have p_1_end : Rew collatzLRules s1 wEnd := p_1_12.trans p_12_end
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    simp only [collatzLRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨s11, s12, p_0_11, t11_12, p_12_end⟩
    · exact ⟨s2, s3, p_0_2, t23, p_3_end⟩
    · rcases t12_w with ⟨a, b, ha, hs, hb⟩
      exact ⟨a, b, p_0_1.trans ha, hs, hb.trans p_2_end⟩
    · rcases t34_w with ⟨a, b, ha, hs, hb⟩
      exact ⟨a, b, p_0_3.trans ha, hs, hb.trans p_4_end⟩
    · exact ⟨s9, s10, p_0_9, t9_10, p_10_end⟩
    · exact ⟨wStart, s1, Rew.refl _, t01, p_1_end⟩
    · exact ⟨s4, s5, p_0_4, t45, p_5_end⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨wStart, s1, Rew.refl _, t01_lt, p_1_end⟩
    · exact ⟨s4, s5, p_0_4, t45_lt, p_5_end⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨s11, s12, p_0_11, t11_12_rt, p_12_end⟩
    · exact ⟨s2, s3, p_0_2, t23_rt, p_3_end⟩

private theorem collatzL_pump_params (d : Nat) (hd : 0 < d) :
    ∃ m q, d + 1 ≤ 64 * m + 58 ∧ 81 * m + 75 = (64 * m + 58) + q * fact (d + 1) := by
  have hf : 1 ≤ fact (d + 1) := fact_pos (d + 1)
  have hprod : d + 1 ≤ (d + 1) * fact (d + 1) := Nat.le_mul_of_pos_right (d + 1) hf
  let m := (d + 1) * fact (d + 1) - 1
  have hm1 : m + 1 = (d + 1) * fact (d + 1) := by omega
  refine ⟨m, 17 * (d + 1), by omega, ?_⟩
  have h1 : 81 * m + 75 = (64 * m + 58) + 17 * (m + 1) := by omega
  rw [h1, hm1, Nat.mul_assoc]

/-- No extended monotone natural affine matrix interpretation of ANY dimension `d ≥ 1`
    (RL order) can weakly orient all 7 rules of Luke Schaeffer's `L` and strictly orient any single rule. -/
theorem collatzL_no_direct_nat_RL {d : Nat} (hd : 0 < d) (I : LSym → NatAff d)
    (hext : ∀ s, 1 ≤ (I s).M ⟨0, hd⟩ ⟨0, hd⟩)
    (hweak : ∀ r ∈ collatzLRules, ∀ x, natVecGe (evalNatWordRL I r.1 x) (evalNatWordRL I r.2 x))
    (r0 : Rule LSym) (hr0 : r0 ∈ collatzLRules)
    (hstrict : ∀ x, natVecGt hd (evalNatWordRL I r0.1 x) (evalNatWordRL I r0.2 x)) :
    False := by
  obtain ⟨m, q, hk, hgap⟩ := collatzL_pump_params d hd
  have hderiv := (collatzL_master_chain m).1 r0 hr0
  rw [hgap] at hderiv
  exact nat_no_direct_RL hd I hext collatzLRules r0 hweak hstrict [L] [R] i (64 * m + 58) q hk hderiv

/-- Reversed (LR order) extended monotone natural matrix barrier for `L`. -/
theorem collatzL_no_direct_nat_LR {d : Nat} (hd : 0 < d) (I : LSym → NatAff d)
    (hext : ∀ s, 1 ≤ (I s).M ⟨0, hd⟩ ⟨0, hd⟩)
    (hweak : ∀ r ∈ collatzLRules, ∀ x, natVecGe (evalNatWordLR I r.1 x) (evalNatWordLR I r.2 x))
    (r0 : Rule LSym) (hr0 : r0 ∈ collatzLRules)
    (hstrict : ∀ x, natVecGt hd (evalNatWordLR I r0.1 x) (evalNatWordLR I r0.2 x)) :
    False := by
  obtain ⟨m, q, hk, hgap⟩ := collatzL_pump_params d hd
  have hderiv := (collatzL_master_chain m).1 r0 hr0
  rw [hgap] at hderiv
  exact nat_no_direct_LR hd I hext collatzLRules r0 hweak hstrict [L] [R] i (64 * m + 58) q hk hderiv

/-- No extended monotone arctic-natural (`A_N = Nat ∪ {-∞}`) matrix interpretation of ANY dimension `d ≥ 1`
    (RL order) can weakly orient all 7 rules of `L` and strictly orient any single rule. -/
theorem collatzL_no_direct_arctic_RL {d : Nat} (hd : 0 < d) (I : LSym → ArcticAff d)
    (hv : ∀ s j, (I s).v j = none)
    (hdiag : ∀ s, (I s).M ⟨0, hd⟩ ⟨0, hd⟩ ≠ none)
    (hweak : ∀ r ∈ collatzLRules, ∀ x, ArcticValid hd x → aVecGe (evalArcticWordRL I r.1 x) (evalArcticWordRL I r.2 x))
    (r0 : Rule LSym) (hr0 : r0 ∈ collatzLRules)
    (hstrict : ∀ x, ArcticValid hd x → aVecGt (evalArcticWordRL I r0.1 x) (evalArcticWordRL I r0.2 x)) :
    False := by
  obtain ⟨m, q, hk, hgap⟩ := collatzL_pump_params d hd
  have hderiv := (collatzL_master_chain m).1 r0 hr0
  rw [hgap] at hderiv
  exact arctic_no_direct_RL hd I hv hdiag collatzLRules r0 hweak hstrict [L] [R] i (64 * m + 58) q hk hderiv

/-- Reversed (LR order) extended monotone arctic-natural (`A_N = Nat ∪ {-∞}`) barrier for `L`. -/
theorem collatzL_no_direct_arctic_LR {d : Nat} (hd : 0 < d) (I : LSym → ArcticAff d)
    (hv : ∀ s j, (I s).v j = none)
    (hdiag : ∀ s, (I s).M ⟨0, hd⟩ ⟨0, hd⟩ ≠ none)
    (hweak : ∀ r ∈ collatzLRules, ∀ x, ArcticValid hd x → aVecGe (evalArcticWordLR I r.1 x) (evalArcticWordLR I r.2 x))
    (r0 : Rule LSym) (hr0 : r0 ∈ collatzLRules)
    (hstrict : ∀ x, ArcticValid hd x → aVecGt (evalArcticWordLR I r0.1 x) (evalArcticWordLR I r0.2 x)) :
    False := by
  obtain ⟨m, q, hk, hgap⟩ := collatzL_pump_params d hd
  have hderiv := (collatzL_master_chain m).1 r0 hr0
  rw [hgap] at hderiv
  exact arctic_no_direct_LR hd I hv hdiag collatzLRules r0 hweak hstrict [L] [R] i (64 * m + 58) q hk hderiv

/-- Weakly monotone natural affine left top-termination barrier for `L`'s left-boundary rules
    `{L i → L f, L 0 → L f i}` ONLY (see `collatzL_sharp_weakRL_internal_strict` for internal rules). -/
theorem collatzL_no_leftTop_nat {d : Nat} (hd : 0 < d) (I : LSym → NatAff d)
    (hweak : ∀ r ∈ collatzLRules, ∀ x, natVecGe (evalNatWordRL I r.1 x) (evalNatWordRL I r.2 x))
    (r0 : Rule LSym) (hr0 : r0 ∈ [rL_Li, rL_L0])
    (hstrict : ∀ x, natVecGt hd (evalNatWordRL I r0.1 x) (evalNatWordRL I r0.2 x)) :
    False := by
  obtain ⟨m, q, hk, hgap⟩ := collatzL_pump_params d hd
  have hderiv := (collatzL_master_chain m).2.1 r0 hr0
  rw [hgap] at hderiv
  exact nat_no_leftTop_RL hd I collatzLRules r0 hweak hstrict [L] [R] i (64 * m + 58) q hk hderiv

/-- Weakly monotone nonnegative arctic-natural (`A_N`, NOT `A_Z`) affine left top-termination barrier
    for `L`'s left-boundary rules `{L i → L f, L 0 → L f i}` ONLY. -/
theorem collatzL_no_leftTop_arctic {d : Nat} (hd : 0 < d) (I : LSym → ArcticAff d)
    (hdom : ∀ s, (I s).M ⟨0, hd⟩ ⟨0, hd⟩ ≠ none ∨ (I s).v ⟨0, hd⟩ ≠ none)
    (hweak : ∀ r ∈ collatzLRules, ∀ x, ArcticValid hd x → aVecGe (evalArcticWordRL I r.1 x) (evalArcticWordRL I r.2 x))
    (r0 : Rule LSym) (hr0 : r0 ∈ [rL_Li, rL_L0])
    (hstrict : ∀ x, ArcticValid hd x → aVecGt (evalArcticWordRL I r0.1 x) (evalArcticWordRL I r0.2 x)) :
    False := by
  obtain ⟨m, q, hk, hgap⟩ := collatzL_pump_params d hd
  have hderiv := (collatzL_master_chain m).2.1 r0 hr0
  rw [hgap] at hderiv
  exact arctic_no_leftTop_RL hd I hdom collatzLRules r0 hweak hstrict [L] [R] i (64 * m + 58) q hk hderiv

/-- Weakly monotone natural affine right (reversed) top-termination barrier for `L`'s
    right-boundary rules `{f R → R, f i R → 0 i i R}` ONLY. -/
theorem collatzL_no_rightTop_nat {d : Nat} (hd : 0 < d) (I : LSym → NatAff d)
    (hweak : ∀ r ∈ collatzLRules, ∀ x, natVecGe (evalNatWordLR I r.1 x) (evalNatWordLR I r.2 x))
    (r0 : Rule LSym) (hr0 : r0 ∈ [rL_fR, rL_fiR])
    (hstrict : ∀ x, natVecGt hd (evalNatWordLR I r0.1 x) (evalNatWordLR I r0.2 x)) :
    False := by
  obtain ⟨m, q, hk, hgap⟩ := collatzL_pump_params d hd
  have hderiv := (collatzL_master_chain m).2.2 r0 hr0
  rw [hgap] at hderiv
  exact nat_no_rightTop_LR hd I collatzLRules r0 hweak hstrict [L] [R] i (64 * m + 58) q hk hderiv

/-- Weakly monotone nonnegative arctic-natural (`A_N`, NOT `A_Z`) affine right (reversed) top-termination
    barrier for `L`'s right-boundary rules `{f R → R, f i R → 0 i i R}` ONLY. -/
theorem collatzL_no_rightTop_arctic {d : Nat} (hd : 0 < d) (I : LSym → ArcticAff d)
    (hdom : ∀ s, (I s).M ⟨0, hd⟩ ⟨0, hd⟩ ≠ none ∨ (I s).v ⟨0, hd⟩ ≠ none)
    (hweak : ∀ r ∈ collatzLRules, ∀ x, ArcticValid hd x → aVecGe (evalArcticWordLR I r.1 x) (evalArcticWordLR I r.2 x))
    (r0 : Rule LSym) (hr0 : r0 ∈ [rL_fR, rL_fiR])
    (hstrict : ∀ x, ArcticValid hd x → aVecGt (evalArcticWordLR I r0.1 x) (evalArcticWordLR I r0.2 x)) :
    False := by
  obtain ⟨m, q, hk, hgap⟩ := collatzL_pump_params d hd
  have hderiv := (collatzL_master_chain m).2.2 r0 hr0
  rw [hgap] at hderiv
  exact arctic_no_rightTop_LR hd I hdom collatzLRules r0 hweak hstrict [L] [R] i (64 * m + 58) q hk hderiv

-- ── 3-Rule Transfinite Well-Order Collapse, Exact Minimality, & ω² Escape for `L`

def isLDigit : LSym → Prop
  | f | c0 | i => True
  | L | R      => False

def collatzLCore3 : SRS LSym := [rL_fiR, rL_Li, rL_L0]

/-- 3-Rule Transfinite Well-Order Collapse of `L` (LR order). -/
theorem collatzL_no_ordinal_1d_LR {α : Type} (W : WellOrder α) (I : LSym → α → α)
    (hsm : ∀ s, StrictMonoWO W (I s))
    (hweak : ∀ r ∈ collatzLCore3, ∀ x, W.le (evalEndoLR I r.2 x) (evalEndoLR I r.1 x)) :
    (∀ s, isLDigit s → ∀ x, I s (I L x) = I L x) ∧
    (∀ w : List LSym, (∀ s ∈ w, isLDigit s) → ∀ x,
      evalEndoLR I ([L] ++ w ++ [R]) x = I R (I L x)) := by
  have h_fiR : ∀ x, W.le (I i (I c0 x)) (I f x) := by
    intro x
    have h := hweak rL_fiR (by simp [collatzLCore3]) x
    simp only [rL_fiR, evalEndoLR] at h
    exact le_of_strictMonoWO W (hsm i) (le_of_strictMonoWO W (hsm R) h)
  have h_Li : ∀ x, W.le (I f (I L x)) (I i (I L x)) := by
    intro x
    have h := hweak rL_Li (by simp [collatzLCore3]) x
    simpa [rL_Li, evalEndoLR] using h
  have h_L0 : ∀ x, W.le (I i (I f (I L x))) (I c0 (I L x)) := by
    intro x
    have h := hweak rL_L0 (by simp [collatzLCore3]) x
    simpa [rL_L0, evalEndoLR] using h
  have hdig : ∀ s, isLDigit s → ∀ x, I s (I L x) = I L x := by
    intro s hs x
    let y := I L x
    have hinf_f := inflationary_of_strictMonoWO W (hsm f) y
    have hinf_0 := inflationary_of_strictMonoWO W (hsm c0) y
    have hinf_i := inflationary_of_strictMonoWO W (hsm i) y
    have h1 : W.le (I i y) (I i (I f y)) := mono_of_strictMonoWO W (hsm i) hinf_f
    have h2 : W.le (I i (I f y)) (I c0 y) := h_L0 x
    have h3 : W.le (I c0 y) (I i (I c0 y)) := inflationary_of_strictMonoWO W (hsm i) (I c0 y)
    have h4 : W.le (I i (I c0 y)) (I f y) := h_fiR y
    have h5 : W.le (I f y) (I i y) := h_Li x
    have hif : I i (I f y) = I i y :=
      W.le_antisymm (W.le_trans h2 (W.le_trans h3 (W.le_trans h4 h5))) h1
    have hfy : I f y = y := inj_of_strictMonoWO W (hsm i) hif
    have hiy : I i y = y := by
      have hle := W.le_trans (W.le_trans h1 (W.le_trans h2 (W.le_trans h3 h4))) (Or.inr hfy)
      exact W.le_antisymm hle hinf_i
    have h0y : I c0 y = y := by
      have hle : W.le (I c0 y) y := by
        have := W.le_trans h3 (W.le_trans h4 (Or.inr hfy))
        exact this
      exact W.le_antisymm hle hinf_0
    cases s with
    | f  => exact hfy
    | c0 => exact h0y
    | i  => exact hiy
    | L  => cases hs
    | R  => cases hs
  refine ⟨hdig, ?_⟩
  intro w hw x
  have hmid : ∀ (u : List LSym), (∀ s ∈ u, isLDigit s) → evalEndoLR I u (I L x) = I L x := by
    intro u hu
    induction u with
    | nil => rfl
    | cons a as ih =>
      simp only [evalEndoLR]
      rw [hdig a (hu a (List.mem_cons_self ..)) x]
      exact ih (fun s hs => hu s (List.mem_cons_of_mem a hs))
  have happ : ∀ u v z, evalEndoLR I (u ++ v) z = evalEndoLR I v (evalEndoLR I u z) := by
    intro u v z
    induction u generalizing z with
    | nil => rfl
    | cons a as ih => exact ih (I a z)
  rw [happ, happ]
  simp only [evalEndoLR]
  rw [hmid w hw]

/-- 3-Rule Transfinite Well-Order Collapse of `L` (RL order). -/
theorem collatzL_no_ordinal_1d_RL {α : Type} (W : WellOrder α) (I : LSym → α → α)
    (hsm : ∀ s, StrictMonoWO W (I s))
    (hweak : ∀ r ∈ collatzLCore3, ∀ x, W.le (evalEndoRL I r.2 x) (evalEndoRL I r.1 x)) :
    (∀ s, isLDigit s → ∀ x, I s (I R x) = I R x) ∧
    (∀ w : List LSym, (∀ s ∈ w, isLDigit s) → ∀ x,
      evalEndoRL I ([L] ++ w ++ [R]) x = I L (I R x)) := by
  have h_Li : ∀ x, W.le (I f x) (I i x) := by
    intro x
    have h := hweak rL_Li (by simp [collatzLCore3]) x
    simp only [rL_Li, evalEndoRL] at h
    exact le_of_strictMonoWO W (hsm L) h
  have h_L0 : ∀ x, W.le (I f (I i x)) (I c0 x) := by
    intro x
    have h := hweak rL_L0 (by simp [collatzLCore3]) x
    simp only [rL_L0, evalEndoRL] at h
    exact le_of_strictMonoWO W (hsm L) h
  have h_fiR : ∀ x, W.le (I c0 (I i (I i (I R x)))) (I f (I i (I R x))) := by
    intro x
    have h := hweak rL_fiR (by simp [collatzLCore3]) x
    simpa [rL_fiR, evalEndoRL] using h
  have hdig : ∀ s, isLDigit s → ∀ x, I s (I R x) = I R x := by
    intro s hs x
    let y := I R x
    have hinf_f := inflationary_of_strictMonoWO W (hsm f) y
    have hinf_0 := inflationary_of_strictMonoWO W (hsm c0) y
    have hinf_i := inflationary_of_strictMonoWO W (hsm i) y
    have h1 : W.le (I c0 y) (I c0 (I i (I i y))) :=
      mono_of_strictMonoWO W (hsm c0) (W.le_trans hinf_i (inflationary_of_strictMonoWO W (hsm i) (I i y)))
    have h2 : W.le (I c0 (I i (I i y))) (I f (I i y)) := h_fiR x
    have h3 : W.le (I f (I i y)) (I c0 y) := h_L0 y
    have h0eq : I c0 (I i (I i y)) = I c0 y := W.le_antisymm (W.le_trans h2 h3) h1
    have hiieq : I i (I i y) = y := inj_of_strictMonoWO W (hsm c0) h0eq
    have hiy : I i y = y :=
      W.le_antisymm (W.le_trans (inflationary_of_strictMonoWO W (hsm i) (I i y)) (Or.inr hiieq)) hinf_i
    have hfy : I f y = y := W.le_antisymm (W.le_trans (h_Li y) (Or.inr hiy)) hinf_f
    have h0y : I c0 y = y := by
      have hle : W.le (I c0 y) y := by
        have := W.le_trans h1 h2
        rw [hiy, hfy] at this
        exact this
      exact W.le_antisymm hle hinf_0
    cases s with
    | f  => exact hfy
    | c0 => exact h0y
    | i  => exact hiy
    | L  => cases hs
    | R  => cases hs
  refine ⟨hdig, ?_⟩
  intro w hw x
  have hmid : ∀ (u : List LSym), (∀ s ∈ u, isLDigit s) → evalEndoRL I u (I R x) = I R x := by
    intro u hu
    induction u with
    | nil => rfl
    | cons a as ih =>
      simp only [evalEndoRL]
      rw [ih (fun s hs => hu s (List.mem_cons_of_mem a hs))]
      exact hdig a (hu a (List.mem_cons_self ..)) x
  have happ : ∀ u v z, evalEndoRL I (u ++ v) z = evalEndoRL I u (evalEndoRL I v z) := by
    intro u v z
    induction u with
    | nil => rfl
    | cons a as ih => simp [evalEndoRL, ih]
  rw [happ, happ]
  simp only [evalEndoRL]
  rw [hmid w hw]

/-- Exact 3-Rule Minimality for `L` on `Nat` (both LR and RL):
    NO 2-rule subset of `collatzLRules` forces all digits `{f, 0, i}` to be `id` on `Nat`! -/
theorem collatzL_no_2rule_forces_id_Nat (S : SRS LSym) (hsub : ∀ r ∈ S, r ∈ collatzLRules)
    (hlen : S.length ≤ 2) :
    ∃ I : LSym → Nat → Nat,
      (∀ s a b, a < b → I s a < I s b) ∧
      (∀ r ∈ S, ∀ x, evalEndoLR I r.2 x ≤ evalEndoLR I r.1 x) ∧
      (∀ r ∈ S, ∀ x, evalEndoRL I r.2 x ≤ evalEndoRL I r.1 x) ∧
      (∃ s, isLDigit s ∧ I s 0 ≠ 0) := by
  by_cases h6 : rL_Li ∈ S
  · by_cases h2 : rL_fiR ∈ S
    · -- S has length ≤ 2 and contains BOTH rL_Li and rL_fiR, so every r ∈ S is rL_Li or rL_fiR!
      have hS_eq : ∀ r ∈ S, r = rL_Li ∨ r = rL_fiR := by
        cases S with
        | nil => cases h6
        | cons a s1 =>
          cases s1 with
          | nil =>
            simp only [List.mem_singleton] at h6 h2
            intro r hr; simp only [List.mem_singleton] at hr; rw [hr, ← h6]; exact Or.inl rfl
          | cons b s2 =>
            cases s2 with
            | nil =>
              intro r hr
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h6 h2 hr
              rcases h6 with rfl | rfl <;> rcases h2 with heq | heq <;>
                rcases hr with rfl | rfl
              all_goals first | exact Or.inl rfl | exact Or.inr rfl | exact Or.inr heq.symm | (exfalso; cases heq)
            | cons _ _ => simp at hlen
      -- Witness (b_f, b_0, b_i) = (1, 0, 1): satisfies both rL_Li and rL_fiR!
      refine ⟨fun s n => match s with | f => n + 1 | i => n + 1 | _ => n, ?_, ?_, ?_, ?_⟩
      · intro s a b hab; cases s <;> dsimp <;> omega
      · intro r hr x
        rcases hS_eq r hr with rfl | rfl <;> simp [rL_Li, rL_fiR, evalEndoLR] <;> omega
      · intro r hr x
        rcases hS_eq r hr with rfl | rfl <;> simp [rL_Li, rL_fiR, evalEndoRL] <;> omega
      · exact ⟨f, trivial, by decide⟩
    · -- rL_fiR ∉ S: witness (b_f, b_0, b_i) = (0, 1, 0) satisfies all 6 rules of L \ {rL_fiR}!
      refine ⟨fun s n => match s with | c0 => n + 1 | _ => n, ?_, ?_, ?_, ?_⟩
      · intro s a b hab; cases s <;> dsimp <;> omega
      · intro r hr x
        have hmem := hsub r hr
        simp only [collatzLRules, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp [rL_fR, evalEndoLR]
        · exact False.elim (h2 hr)
        · simp [rL_fii, evalEndoLR]
        · simp [rL_i0, evalEndoLR]
        · simp [rL_f0, evalEndoLR]
        · simp [rL_Li, evalEndoLR]
        · simp [rL_L0, evalEndoLR]
      · intro r hr x
        have hmem := hsub r hr
        simp only [collatzLRules, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp [rL_fR, evalEndoRL]
        · exact False.elim (h2 hr)
        · simp [rL_fii, evalEndoRL]
        · simp [rL_i0, evalEndoRL]
        · simp [rL_f0, evalEndoRL]
        · simp [rL_Li, evalEndoRL]
        · simp [rL_L0, evalEndoRL]
      · exact ⟨c0, trivial, by decide⟩
  · -- rL_Li ∉ S: witness (b_f, b_0, b_i) = (1, 1, 0) satisfies all 6 rules of L \ {rL_Li}!
    refine ⟨fun s n => match s with | f => n + 1 | c0 => n + 1 | _ => n, ?_, ?_, ?_, ?_⟩
    · intro s a b hab; cases s <;> dsimp <;> omega
    · intro r hr x
      have hmem := hsub r hr
      simp only [collatzLRules, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [rL_fR, evalEndoLR]
      · simp [rL_fiR, evalEndoLR]
      · simp [rL_fii, evalEndoLR]
      · simp [rL_i0, evalEndoLR]
      · simp [rL_f0, evalEndoLR]
      · exact False.elim (h6 hr)
      · simp [rL_L0, evalEndoLR]
    · intro r hr x
      have hmem := hsub r hr
      simp only [collatzLRules, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [rL_fR, evalEndoRL]
      · simp [rL_fiR, evalEndoRL]
      · simp [rL_fii, evalEndoRL]
      · simp [rL_i0, evalEndoRL]
      · simp [rL_f0, evalEndoRL]
      · exact False.elim (h6 hr)
      · simp [rL_L0, evalEndoRL]
    · exact ⟨f, trivial, by decide⟩

/-- Sharp `ω²` global-escape witness for `L` (LR): weakly orients ALL 7 rules globally and
    strictly orients `f R → R` at every `(0, b)`. -/
theorem collatzL_omega2_escape_LR :
    ∃ I : LSym → (Nat × Nat) → (Nat × Nat),
      (∀ s, StrictMonoWO omega2WO (I s)) ∧
      (∀ r ∈ collatzLRules, ∀ p, omega2WO.le (evalEndoLR I r.2 p) (evalEndoLR I r.1 p)) ∧
      (∀ b, omega2WO.lt (evalEndoLR I rL_fR.2 (0, b)) (evalEndoLR I rL_fR.1 (0, b))) := by
  let I : LSym → (Nat × Nat) → (Nat × Nat) := fun s p =>
    match s with
    | L  => (p.1 + 1, p.2)
    | R  => p
    | f  => if p.1 = 0 then (0, p.2 + 1) else p
    | c0 => if p.1 = 0 then (0, p.2 + 1) else p
    | i  => p
  refine ⟨I, ?_, ?_, ?_⟩
  · intro s ⟨a1, b1⟩ ⟨a2, b2⟩ hlt
    cases s with
    | L  =>
      rcases hlt with h1 | ⟨rfl, h2⟩
      · exact Or.inl (by dsimp [I]; omega)
      · exact Or.inr ⟨rfl, h2⟩
    | R  => exact hlt
    | i  => exact hlt
    | f  =>
      rcases hlt with h1 | ⟨rfl, h2⟩
      · by_cases ha : a1 = 0 <;> by_cases ha2 : a2 = 0 <;> simp [I, omega2WO, lexLt, ha, ha2] at h1 ⊢ <;> omega
      · by_cases ha : a1 = 0 <;> simp [I, omega2WO, lexLt, ha] <;> omega
    | c0 =>
      rcases hlt with h1 | ⟨rfl, h2⟩
      · by_cases ha : a1 = 0 <;> by_cases ha2 : a2 = 0 <;> simp [I, omega2WO, lexLt, ha, ha2] at h1 ⊢ <;> omega
      · by_cases ha : a1 = 0 <;> simp [I, omega2WO, lexLt, ha] <;> omega
  · intro r hr ⟨a, b⟩
    simp only [collatzLRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases a <;> simp [I, rL_fR, rL_fiR, rL_fii, rL_i0, rL_f0, rL_Li, rL_L0,
        evalEndoLR, omega2WO, WellOrder.le, lexLt]
  · intro b
    simp [I, rL_fR, evalEndoLR, omega2WO, lexLt]

/-- Sharp `ω²` global-escape witness for `L` (RL): weakly orients ALL 7 rules globally and
    strictly orients `L 0 → L f i` at every `(0, b)`. -/
theorem collatzL_omega2_escape_RL :
    ∃ I : LSym → (Nat × Nat) → (Nat × Nat),
      (∀ s, StrictMonoWO omega2WO (I s)) ∧
      (∀ r ∈ collatzLRules, ∀ p, omega2WO.le (evalEndoRL I r.2 p) (evalEndoRL I r.1 p)) ∧
      (∀ b, omega2WO.lt (evalEndoRL I rL_L0.2 (0, b)) (evalEndoRL I rL_L0.1 (0, b))) := by
  let I : LSym → (Nat × Nat) → (Nat × Nat) := fun s p =>
    match s with
    | L  => p
    | R  => (p.1 + 1, p.2)
    | f  => p
    | c0 => if p.1 = 0 then (0, p.2 + 1) else p
    | i  => p
  refine ⟨I, ?_, ?_, ?_⟩
  · intro s ⟨a1, b1⟩ ⟨a2, b2⟩ hlt
    cases s with
    | L  => exact hlt
    | R  =>
      rcases hlt with h1 | ⟨rfl, h2⟩
      · exact Or.inl (by dsimp [I]; omega)
      · exact Or.inr ⟨rfl, h2⟩
    | f  => exact hlt
    | i  => exact hlt
    | c0 =>
      rcases hlt with h1 | ⟨rfl, h2⟩
      · by_cases ha : a1 = 0 <;> by_cases ha2 : a2 = 0 <;> simp [I, omega2WO, lexLt, ha, ha2] at h1 ⊢ <;> omega
      · by_cases ha : a1 = 0 <;> simp [I, omega2WO, lexLt, ha] <;> omega
  · intro r hr ⟨a, b⟩
    simp only [collatzLRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases a <;> simp [I, rL_fR, rL_fiR, rL_fii, rL_i0, rL_f0, rL_Li, rL_L0,
        evalEndoRL, omega2WO, WellOrder.le, lexLt]
  · intro b
    simp [I, rL_L0, evalEndoRL, omega2WO, lexLt]

end CollatzL

-- ============================================================================
-- SECTION 4: ZANTEMA'S 7-RULE UNARY COLLATZ SRS `Z` (Zan05, YAH §3.1)
--   Zero-import Lean 4 formalization of YAH Theorem 3.8 & Theorem 3.10 +
--   dimension-free nonnegative Arctic-Natural (A_N = Nat ∪ {-∞}) matrix barriers!
-- ============================================================================

namespace ZantemaZ

open WalkPumping MatrixBarriers

inductive ZSym where
  | u1 | b | btup | h | s | t
  deriving DecidableEq

open ZSym

def rZ_h11  : Rule ZSym := ([h, u1, u1], [u1, h])
def rZ_11hb : Rule ZSym := ([u1, u1, h, b], [u1, u1, s, b])
def rZ_1s   : Rule ZSym := ([u1, s], [s, u1])
def rZ_bs   : Rule ZSym := ([b, s], [b, h])
def rZ_h1b  : Rule ZSym := ([h, u1, b], [t, u1, u1, b])
def rZ_1t   : Rule ZSym := ([u1, t], [t, u1, u1, u1])
def rZ_bt   : Rule ZSym := ([b, t], [b, h])

/-- Exact 7 rules of Zantema's `Z` (YAH Example 3.1). -/
def zantemaZRules : SRS ZSym :=
  [rZ_h11, rZ_11hb, rZ_1s, rZ_bs, rZ_h1b, rZ_1t, rZ_bt]

/-- YAH Theorem 3.10 DP top rules `I = { ⟨b⟩ s → ⟨b⟩ h, ⟨b⟩ t → ⟨b⟩ h }`. -/
def rZ_dp_s : Rule ZSym := ([btup, s], [btup, h])
def rZ_dp_t : Rule ZSym := ([btup, t], [btup, h])

def zantemaZDPTopRules : SRS ZSym := [rZ_dp_s, rZ_dp_t]
def zantemaZDPRules : SRS ZSym := rZ_dp_s :: rZ_dp_t :: zantemaZRules

private theorem replicate_add {α : Type} (a b : Nat) (x : α) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp [List.replicate]
  | succ a ih => rw [Nat.succ_add]; simp only [List.replicate_succ, ih, List.cons_append]

private theorem z_push_h {R : SRS ZSym} (hr : rZ_h11 ∈ R) (k : Nat) (p q : List ZSym) :
    Rew R (p ++ [h] ++ List.replicate (2 * k) u1 ++ q)
          (p ++ List.replicate k u1 ++ [h] ++ q) := by
  induction k generalizing p with
  | zero => simp [List.replicate]; exact Rew.refl _
  | succ k ih =>
    have hstep : Step R rZ_h11
        (p ++ [h] ++ List.replicate (2 * (k + 1)) u1 ++ q)
        ((p ++ [u1]) ++ [h] ++ List.replicate (2 * k) u1 ++ q) := by
      refine ⟨hr, p, List.replicate (2 * k) u1 ++ q, ?_, ?_⟩
      · have h2 : 2 * (k + 1) = 2 + 2 * k := by omega
        rw [h2, replicate_add]; simp [rZ_h11, List.replicate, List.append_assoc]
      · simp [rZ_h11, List.append_assoc]
    have hrest := ih (p ++ [u1])
    have hgoal : (p ++ [u1]) ++ List.replicate k u1 ++ [h] ++ q =
        p ++ List.replicate (k + 1) u1 ++ [h] ++ q := by
      have h1 : k + 1 = 1 + k := by omega
      rw [h1, replicate_add]; simp [List.replicate, List.append_assoc]
    rw [hgoal] at hrest
    exact Rew.step hstep hrest

private theorem z_push_h_uses {R : SRS ZSym} (hr : rZ_h11 ∈ R) (k : Nat) (hk : 1 ≤ k)
    (p q : List ZSym) :
    RewWith R rZ_h11 (p ++ [h] ++ List.replicate (2 * k) u1 ++ q)
                     (p ++ List.replicate k u1 ++ [h] ++ q) := by
  cases k with
  | zero => omega
  | succ k' =>
    have hstep : Step R rZ_h11
        (p ++ [h] ++ List.replicate (2 * (k' + 1)) u1 ++ q)
        ((p ++ [u1]) ++ [h] ++ List.replicate (2 * k') u1 ++ q) := by
      refine ⟨hr, p, List.replicate (2 * k') u1 ++ q, ?_, ?_⟩
      · have h2 : 2 * (k' + 1) = 2 + 2 * k' := by omega
        rw [h2, replicate_add]; simp [rZ_h11, List.replicate, List.append_assoc]
      · simp [rZ_h11, List.append_assoc]
    have hrest := z_push_h hr k' (p ++ [u1]) q
    have hgoal : (p ++ [u1]) ++ List.replicate k' u1 ++ [h] ++ q =
        p ++ List.replicate (k' + 1) u1 ++ [h] ++ q := by
      have h1 : k' + 1 = 1 + k' := by omega
      rw [h1, replicate_add]; simp [List.replicate, List.append_assoc]
    rw [hgoal] at hrest
    exact ⟨_, _, Rew.refl _, hstep, hrest⟩

private theorem z_push_t {R : SRS ZSym} (hr : rZ_1t ∈ R) (k : Nat) (p q : List ZSym) :
    Rew R (p ++ List.replicate k u1 ++ [t] ++ q)
          (p ++ [t] ++ List.replicate (3 * k) u1 ++ q) := by
  induction k generalizing q with
  | zero => simp [List.replicate]; exact Rew.refl _
  | succ k ih =>
    have hstep : Step R rZ_1t
        (p ++ List.replicate (k + 1) u1 ++ [t] ++ q)
        (p ++ List.replicate k u1 ++ [t] ++ (List.replicate 3 u1 ++ q)) := by
      refine ⟨hr, p ++ List.replicate k u1, q, ?_, ?_⟩
      · rw [replicate_add k 1]; simp [rZ_1t, List.replicate, List.append_assoc]
      · simp [rZ_1t, List.replicate, List.append_assoc]
    have hrest := ih (List.replicate 3 u1 ++ q)
    have hgoal : p ++ [t] ++ List.replicate (3 * k) u1 ++ (List.replicate 3 u1 ++ q) =
        p ++ [t] ++ List.replicate (3 * (k + 1)) u1 ++ q := by
      have h3 : 3 * (k + 1) = 3 * k + 3 := by omega
      rw [h3, replicate_add]; simp [List.append_assoc]
    rw [hgoal] at hrest
    exact Rew.step hstep hrest

private theorem z_push_t_uses {R : SRS ZSym} (hr : rZ_1t ∈ R) (k : Nat) (hk : 1 ≤ k)
    (p q : List ZSym) :
    RewWith R rZ_1t (p ++ List.replicate k u1 ++ [t] ++ q)
                    (p ++ [t] ++ List.replicate (3 * k) u1 ++ q) := by
  cases k with
  | zero => omega
  | succ k' =>
    have hstep : Step R rZ_1t
        (p ++ List.replicate (k' + 1) u1 ++ [t] ++ q)
        (p ++ List.replicate k' u1 ++ [t] ++ (List.replicate 3 u1 ++ q)) := by
      refine ⟨hr, p ++ List.replicate k' u1, q, ?_, ?_⟩
      · rw [replicate_add k' 1]; simp [rZ_1t, List.replicate, List.append_assoc]
      · simp [rZ_1t, List.replicate, List.append_assoc]
    have hrest := z_push_t hr k' p (List.replicate 3 u1 ++ q)
    have hgoal : p ++ [t] ++ List.replicate (3 * k') u1 ++ (List.replicate 3 u1 ++ q) =
        p ++ [t] ++ List.replicate (3 * (k' + 1)) u1 ++ q := by
      have h3 : 3 * (k' + 1) = 3 * k' + 3 := by omega
      rw [h3, replicate_add]; simp [List.append_assoc]
    rw [hgoal] at hrest
    exact ⟨_, _, Rew.refl _, hstep, hrest⟩

private theorem z_push_s_uses {R : SRS ZSym} (hr : rZ_1s ∈ R) (k : Nat) (hk : 1 ≤ k)
    (p q : List ZSym) :
    RewWith R rZ_1s (p ++ List.replicate k u1 ++ [s] ++ q)
                    (p ++ [s] ++ List.replicate k u1 ++ q) := by
  have hgen : ∀ m q', Rew R (p ++ List.replicate m u1 ++ [s] ++ q') (p ++ [s] ++ List.replicate m u1 ++ q') := by
    intro m
    induction m with
    | zero => intro q'; simp [List.replicate]; exact Rew.refl _
    | succ m ih =>
      intro q'
      have hs : Step R rZ_1s
          (p ++ List.replicate (m + 1) u1 ++ [s] ++ q')
          (p ++ List.replicate m u1 ++ [s] ++ ([u1] ++ q')) := by
        refine ⟨hr, p ++ List.replicate m u1, q', ?_, ?_⟩
        · rw [replicate_add m 1]; simp [rZ_1s, List.replicate, List.append_assoc]
        · simp [rZ_1s, List.append_assoc]
      have hrest := ih ([u1] ++ q')
      have hgoal : p ++ [s] ++ List.replicate m u1 ++ ([u1] ++ q') =
          p ++ [s] ++ List.replicate (m + 1) u1 ++ q' := by
        rw [replicate_add m 1]; simp [List.replicate, List.append_assoc]
      rw [hgoal] at hrest
      exact Rew.step hs hrest
  cases k with
  | zero => omega
  | succ k' =>
    have hs : Step R rZ_1s
        (p ++ List.replicate (k' + 1) u1 ++ [s] ++ q)
        (p ++ List.replicate k' u1 ++ [s] ++ ([u1] ++ q)) := by
      refine ⟨hr, p ++ List.replicate k' u1, q, ?_, ?_⟩
      · rw [replicate_add k' 1]; simp [rZ_1s, List.replicate, List.append_assoc]
      · simp [rZ_1s, List.append_assoc]
    have hrest := hgen k' ([u1] ++ q)
    have hgoal : p ++ [s] ++ List.replicate k' u1 ++ ([u1] ++ q) =
        p ++ [s] ++ List.replicate (k' + 1) u1 ++ q := by
      rw [replicate_add k' 1]; simp [List.replicate, List.append_assoc]
    rw [hgoal] at hrest
    exact ⟨_, _, Rew.refl _, hs, hrest⟩

/-- Master parametric derivation for Zantema `Z` (with boundary `B = b` or DP tuple `B = btup`):
    `B h 1^{8n+1} b →* B h 1^{9n+2} b` for all `n ≥ 1`, using ALL 7 rules, with `B s → B h`
    and `B t → B h` applied at LEFT TOP. -/
theorem zantemaZ_master_chain (B : ZSym) (R : SRS ZSym)
    (h1 : rZ_h11 ∈ R) (h2 : rZ_11hb ∈ R) (h3 : rZ_1s ∈ R)
    (h4 : ([B, s], [B, h]) ∈ R) (h5 : rZ_h1b ∈ R) (h6 : rZ_1t ∈ R)
    (h7 : ([B, t], [B, h]) ∈ R)
    (n : Nat) (hn : 1 ≤ n) :
    let wStart := [B, h] ++ List.replicate (8 * n + 1) u1 ++ [b]
    let wEnd   := [B, h] ++ List.replicate (9 * n + 2) u1 ++ [b]
    (∀ r ∈ [rZ_h11, rZ_11hb, rZ_1s, ([B, s], [B, h]), rZ_h1b, rZ_1t, ([B, t], [B, h])],
      RewWith R r wStart wEnd) ∧
    (∀ r ∈ [([B, s], [B, h]), ([B, t], [B, h])],
      RewWithLeftTop R r wStart wEnd) := by
  intro wStart wEnd
  let s1 := [B] ++ List.replicate (4 * n) u1 ++ [h, u1, b]
  let s2 := [B] ++ List.replicate (4 * n) u1 ++ [t, u1, u1, b]
  let s3 := [B, t] ++ List.replicate (12 * n + 2) u1 ++ [b]
  let s4 := [B, h] ++ List.replicate (12 * n + 2) u1 ++ [b]
  let s5 := [B] ++ List.replicate (6 * n + 1) u1 ++ [h, b]
  let s6 := [B] ++ List.replicate (6 * n + 1) u1 ++ [s, b]
  let s7 := [B, s] ++ List.replicate (6 * n + 1) u1 ++ [b]
  let s8 := [B, h] ++ List.replicate (6 * n + 1) u1 ++ [b]
  let s9 := [B] ++ List.replicate (3 * n) u1 ++ [h, u1, b]
  let s10 := [B] ++ List.replicate (3 * n) u1 ++ [t, u1, u1, b]
  let s11 := [B, t] ++ List.replicate (9 * n + 2) u1 ++ [b]
  have t01_w : RewWith R rZ_h11 wStart s1 := by
    have hp := z_push_h_uses h1 (4 * n) (by omega) [B] [u1, b]
    have e1 : [B] ++ [h] ++ List.replicate (2 * (4 * n)) u1 ++ [u1, b] = wStart := by
      have ha : 8 * n + 1 = 2 * (4 * n) + 1 := by omega
      dsimp only [wStart]; rw [ha, replicate_add]; simp only [List.replicate, List.append_assoc, List.cons_append, List.nil_append]
    have e2 : [B] ++ List.replicate (4 * n) u1 ++ [h] ++ [u1, b] = s1 := by
      simp [s1, List.append_assoc]
    rw [e1, e2] at hp; exact hp
  have t01 : Rew R wStart s1 := by rcases t01_w with ⟨a, c, ha, hs, hc⟩; exact ha.trans ((Rew.single hs).trans hc)
  have t12 : Step R rZ_h1b s1 s2 :=
    ⟨h5, [B] ++ List.replicate (4 * n) u1, [], by simp [s1, rZ_h1b, List.append_assoc], by simp [s2, rZ_h1b, List.append_assoc]⟩
  have t23_w : RewWith R rZ_1t s2 s3 := by
    have hp := z_push_t_uses h6 (4 * n) (by omega) [B] [u1, u1, b]
    have e1 : [B] ++ List.replicate (4 * n) u1 ++ [t] ++ [u1, u1, b] = s2 := by simp [s2, List.append_assoc]
    have e2 : [B] ++ [t] ++ List.replicate (3 * (4 * n)) u1 ++ [u1, u1, b] = s3 := by
      have ha : 12 * n + 2 = 3 * (4 * n) + 2 := by omega
      dsimp only [s3]; rw [ha, replicate_add]; simp only [List.replicate, List.append_assoc, List.cons_append, List.nil_append]
    rw [e1, e2] at hp; exact hp
  have t23 : Rew R s2 s3 := by rcases t23_w with ⟨a, c, ha, hs, hc⟩; exact ha.trans ((Rew.single hs).trans hc)
  have t34_lt : LeftTopStep ([B, t], [B, h]) s3 s4 :=
    ⟨List.replicate (12 * n + 2) u1 ++ [b], by simp [s3, List.append_assoc], by simp [s4, List.append_assoc]⟩
  have t34 : Step R ([B, t], [B, h]) s3 s4 := by
    rcases t34_lt with ⟨suf, e1, e2⟩; exact ⟨h7, [], suf, e1, e2⟩
  have t45 : Rew R s4 s5 := by
    have hp := z_push_h h1 (6 * n + 1) [B] [b]
    have e1 : [B] ++ [h] ++ List.replicate (2 * (6 * n + 1)) u1 ++ [b] = s4 := by
      have ha : 12 * n + 2 = 2 * (6 * n + 1) := by omega
      dsimp only [s4]; rw [ha]; simp only [List.cons_append, List.nil_append]
    have e2 : [B] ++ List.replicate (6 * n + 1) u1 ++ [h] ++ [b] = s5 := by simp [s5, List.append_assoc]
    rw [e1, e2] at hp; exact hp
  have t56 : Step R rZ_11hb s5 s6 := by
    refine ⟨h2, [B] ++ List.replicate (6 * n - 1) u1, [], ?_, ?_⟩
    · have ha : 6 * n + 1 = (6 * n - 1) + 2 := by omega
      dsimp only [s5]; rw [ha, replicate_add]; simp only [rZ_11hb, List.replicate, List.append_assoc, List.cons_append, List.nil_append]
    · have ha : 6 * n + 1 = (6 * n - 1) + 2 := by omega
      dsimp only [s6]; rw [ha, replicate_add]; simp only [rZ_11hb, List.replicate, List.append_assoc, List.cons_append, List.nil_append]
  have t67_w : RewWith R rZ_1s s6 s7 := by
    have hp := z_push_s_uses h3 (6 * n + 1) (by omega) [B] [b]
    have e1 : [B] ++ List.replicate (6 * n + 1) u1 ++ [s] ++ [b] = s6 := by simp [s6, List.append_assoc]
    have e2 : [B] ++ [s] ++ List.replicate (6 * n + 1) u1 ++ [b] = s7 := by simp [s7, List.append_assoc]
    rw [e1, e2] at hp; exact hp
  have t67 : Rew R s6 s7 := by rcases t67_w with ⟨a, c, ha, hs, hc⟩; exact ha.trans ((Rew.single hs).trans hc)
  have t78_lt : LeftTopStep ([B, s], [B, h]) s7 s8 :=
    ⟨List.replicate (6 * n + 1) u1 ++ [b], by simp [s7, List.append_assoc], by simp [s8, List.append_assoc]⟩
  have t78 : Step R ([B, s], [B, h]) s7 s8 := by
    rcases t78_lt with ⟨suf, e1, e2⟩; exact ⟨h4, [], suf, e1, e2⟩
  have t89 : Rew R s8 s9 := by
    have hp := z_push_h h1 (3 * n) [B] [u1, b]
    have e1 : [B] ++ [h] ++ List.replicate (2 * (3 * n)) u1 ++ [u1, b] = s8 := by
      have ha : 6 * n + 1 = 2 * (3 * n) + 1 := by omega
      dsimp only [s8]; rw [ha, replicate_add]; simp only [List.replicate, List.append_assoc, List.cons_append, List.nil_append]
    have e2 : [B] ++ List.replicate (3 * n) u1 ++ [h] ++ [u1, b] = s9 := by simp [s9, List.append_assoc]
    rw [e1, e2] at hp; exact hp
  have t9_10 : Step R rZ_h1b s9 s10 :=
    ⟨h5, [B] ++ List.replicate (3 * n) u1, [], by simp [s9, rZ_h1b, List.append_assoc], by simp [s10, rZ_h1b, List.append_assoc]⟩
  have t10_11 : Rew R s10 s11 := by
    have hp := z_push_t h6 (3 * n) [B] [u1, u1, b]
    have e1 : [B] ++ List.replicate (3 * n) u1 ++ [t] ++ [u1, u1, b] = s10 := by simp [s10, List.append_assoc]
    have e2 : [B] ++ [t] ++ List.replicate (3 * (3 * n)) u1 ++ [u1, u1, b] = s11 := by
      have ha : 9 * n + 2 = 3 * (3 * n) + 2 := by omega
      dsimp only [s11]; rw [ha, replicate_add]; simp only [List.replicate, List.append_assoc, List.cons_append, List.nil_append]
    rw [e1, e2] at hp; exact hp
  have t11_end : Step R ([B, t], [B, h]) s11 wEnd :=
    ⟨h7, [], List.replicate (9 * n + 2) u1 ++ [b], by simp [s11, List.append_assoc], by simp [wEnd, List.append_assoc]⟩
  -- Chain prefixes & suffixes:
  have p_8_end : Rew R s8 wEnd := t89.trans ((Rew.single t9_10).trans (t10_11.trans (Rew.single t11_end)))
  have p_7_end : Rew R s7 wEnd := (Rew.single t78).trans p_8_end
  have p_6_end : Rew R s6 wEnd := t67.trans p_7_end
  have p_5_end : Rew R s5 wEnd := (Rew.single t56).trans p_6_end
  have p_4_end : Rew R s4 wEnd := t45.trans p_5_end
  have p_3_end : Rew R s3 wEnd := (Rew.single t34).trans p_4_end
  have p_2_end : Rew R s2 wEnd := t23.trans p_3_end
  have p_1_end : Rew R s1 wEnd := (Rew.single t12).trans p_2_end
  have p_0_2 : Rew R wStart s2 := t01.trans (Rew.single t12)
  have p_0_3 : Rew R wStart s3 := p_0_2.trans t23
  have p_0_5 : Rew R wStart s5 := p_0_3.trans ((Rew.single t34).trans t45)
  have p_0_6 : Rew R wStart s6 := p_0_5.trans (Rew.single t56)
  have p_0_7 : Rew R wStart s7 := p_0_6.trans t67
  refine ⟨?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases t01_w with ⟨a, c, ha, hs, hc⟩; exact ⟨a, c, ha, hs, hc.trans p_1_end⟩
    · exact ⟨s5, s6, p_0_5, t56, p_6_end⟩
    · rcases t67_w with ⟨a, c, ha, hs, hc⟩; exact ⟨a, c, p_0_6.trans ha, hs, hc.trans p_7_end⟩
    · exact ⟨s7, s8, p_0_7, t78, p_8_end⟩
    · exact ⟨s1, s2, t01, t12, p_2_end⟩
    · rcases t23_w with ⟨a, c, ha, hs, hc⟩; exact ⟨a, c, p_0_2.trans ha, hs, hc.trans p_3_end⟩
    · exact ⟨s3, s4, p_0_3, t34, p_4_end⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨s7, s8, p_0_7, t78_lt, p_8_end⟩
    · exact ⟨s3, s4, p_0_3, t34_lt, p_4_end⟩

private theorem zantemaZ_pump_params (d : Nat) (hd : 0 < d) :
    ∃ n q, 1 ≤ n ∧ d + 1 ≤ 8 * n + 1 ∧ 9 * n + 2 = (8 * n + 1) + q * fact (d + 1) := by
  have hf : 2 ≤ fact (d + 1) := by
    cases d with
    | zero => omega
    | succ d' =>
      simp only [fact]
      have hp := fact_pos (d' + 1)
      have h1 : 2 ≤ d' + 2 := by omega
      exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ hp)
  have hprod : 2 * (d + 1) ≤ (d + 1) * fact (d + 1) := by
    rw [Nat.mul_comm 2 (d + 1)]
    exact Nat.mul_le_mul_left (d + 1) hf
  let n := (d + 1) * fact (d + 1) - 1
  have hn1 : n + 1 = (d + 1) * fact (d + 1) := by omega
  refine ⟨n, d + 1, by omega, by omega, ?_⟩
  omega

/-- Zero-import Lean 4 formalization of YAH Theorem 3.8 (RL order):
    No extended monotone natural affine matrix interpretation of ANY dimension `d ≥ 1`
    can weakly orient all 7 rules of Zantema's `Z` and strictly orient any single rule. -/
theorem zantemaZ_no_direct_nat_RL {d : Nat} (hd : 0 < d) (I : ZSym → NatAff d)
    (hext : ∀ sym, 1 ≤ (I sym).M ⟨0, hd⟩ ⟨0, hd⟩)
    (hweak : ∀ r ∈ zantemaZRules, ∀ x, natVecGe (evalNatWordRL I r.1 x) (evalNatWordRL I r.2 x))
    (r0 : Rule ZSym) (hr0 : r0 ∈ zantemaZRules)
    (hstrict : ∀ x, natVecGt hd (evalNatWordRL I r0.1 x) (evalNatWordRL I r0.2 x)) :
    False := by
  obtain ⟨n, q, hn, hk, hgap⟩ := zantemaZ_pump_params d hd
  have hderiv := (zantemaZ_master_chain b zantemaZRules
    (by simp [zantemaZRules]) (by simp [zantemaZRules]) (by simp [zantemaZRules])
    (by simp [zantemaZRules, rZ_bs]) (by simp [zantemaZRules]) (by simp [zantemaZRules])
    (by simp [zantemaZRules, rZ_bt]) n hn).1 r0 hr0
  rw [hgap] at hderiv
  exact nat_no_direct_RL hd I hext zantemaZRules r0 hweak hstrict [b, h] [b] u1 (8 * n + 1) q hk hderiv

/-- YAH Theorem 3.8 (LR = reversed `Z` order). -/
theorem zantemaZ_no_direct_nat_LR {d : Nat} (hd : 0 < d) (I : ZSym → NatAff d)
    (hext : ∀ sym, 1 ≤ (I sym).M ⟨0, hd⟩ ⟨0, hd⟩)
    (hweak : ∀ r ∈ zantemaZRules, ∀ x, natVecGe (evalNatWordLR I r.1 x) (evalNatWordLR I r.2 x))
    (r0 : Rule ZSym) (hr0 : r0 ∈ zantemaZRules)
    (hstrict : ∀ x, natVecGt hd (evalNatWordLR I r0.1 x) (evalNatWordLR I r0.2 x)) :
    False := by
  obtain ⟨n, q, hn, hk, hgap⟩ := zantemaZ_pump_params d hd
  have hderiv := (zantemaZ_master_chain b zantemaZRules
    (by simp [zantemaZRules]) (by simp [zantemaZRules]) (by simp [zantemaZRules])
    (by simp [zantemaZRules, rZ_bs]) (by simp [zantemaZRules]) (by simp [zantemaZRules])
    (by simp [zantemaZRules, rZ_bt]) n hn).1 r0 hr0
  rw [hgap] at hderiv
  exact nat_no_direct_LR hd I hext zantemaZRules r0 hweak hstrict [b, h] [b] u1 (8 * n + 1) q hk hderiv

/-- Dimension-free extended monotone arctic-natural (`A_N = Nat ∪ {-∞}`) matrix barrier
    for Zantema's `Z` (RL order). -/
theorem zantemaZ_no_direct_arctic_RL {d : Nat} (hd : 0 < d) (I : ZSym → ArcticAff d)
    (hv : ∀ sym j, (I sym).v j = none)
    (hdiag : ∀ sym, (I sym).M ⟨0, hd⟩ ⟨0, hd⟩ ≠ none)
    (hweak : ∀ r ∈ zantemaZRules, ∀ x, ArcticValid hd x → aVecGe (evalArcticWordRL I r.1 x) (evalArcticWordRL I r.2 x))
    (r0 : Rule ZSym) (hr0 : r0 ∈ zantemaZRules)
    (hstrict : ∀ x, ArcticValid hd x → aVecGt (evalArcticWordRL I r0.1 x) (evalArcticWordRL I r0.2 x)) :
    False := by
  obtain ⟨n, q, hn, hk, hgap⟩ := zantemaZ_pump_params d hd
  have hderiv := (zantemaZ_master_chain b zantemaZRules
    (by simp [zantemaZRules]) (by simp [zantemaZRules]) (by simp [zantemaZRules])
    (by simp [zantemaZRules, rZ_bs]) (by simp [zantemaZRules]) (by simp [zantemaZRules])
    (by simp [zantemaZRules, rZ_bt]) n hn).1 r0 hr0
  rw [hgap] at hderiv
  exact arctic_no_direct_RL hd I hv hdiag zantemaZRules r0 hweak hstrict [b, h] [b] u1 (8 * n + 1) q hk hderiv

/-- Reversed (LR order) extended monotone arctic-natural (`A_N = Nat ∪ {-∞}`) matrix barrier
    for Zantema's `Z`. -/
theorem zantemaZ_no_direct_arctic_LR {d : Nat} (hd : 0 < d) (I : ZSym → ArcticAff d)
    (hv : ∀ sym j, (I sym).v j = none)
    (hdiag : ∀ sym, (I sym).M ⟨0, hd⟩ ⟨0, hd⟩ ≠ none)
    (hweak : ∀ r ∈ zantemaZRules, ∀ x, ArcticValid hd x → aVecGe (evalArcticWordLR I r.1 x) (evalArcticWordLR I r.2 x))
    (r0 : Rule ZSym) (hr0 : r0 ∈ zantemaZRules)
    (hstrict : ∀ x, ArcticValid hd x → aVecGt (evalArcticWordLR I r0.1 x) (evalArcticWordLR I r0.2 x)) :
    False := by
  obtain ⟨n, q, hn, hk, hgap⟩ := zantemaZ_pump_params d hd
  have hderiv := (zantemaZ_master_chain b zantemaZRules
    (by simp [zantemaZRules]) (by simp [zantemaZRules]) (by simp [zantemaZRules])
    (by simp [zantemaZRules, rZ_bs]) (by simp [zantemaZRules]) (by simp [zantemaZRules])
    (by simp [zantemaZRules, rZ_bt]) n hn).1 r0 hr0
  rw [hgap] at hderiv
  exact arctic_no_direct_LR hd I hv hdiag zantemaZRules r0 hweak hstrict [b, h] [b] u1 (8 * n + 1) q hk hderiv

/-- Zero-import Lean 4 formalization of YAH Theorem 3.10 (Natural DP Top-Termination):
    With separate tuple symbol `btup` and `I = { btup s → btup h, btup t → btup h }`,
    no weakly monotone natural affine matrix interpretation of ANY dimension `d ≥ 1`
    can weakly orient `I ∪ Z` while strictly orienting either rule of `I`.
    (Explicitly assumes weak orientation of `I ∪ Z`, matching YAH Thm 3.10's derivation.) -/
theorem zantemaZ_no_dp_top_nat {d : Nat} (hd : 0 < d) (I : ZSym → NatAff d)
    (hweak : ∀ r ∈ zantemaZDPRules, ∀ x, natVecGe (evalNatWordRL I r.1 x) (evalNatWordRL I r.2 x))
    (r0 : Rule ZSym) (hr0 : r0 ∈ zantemaZDPTopRules)
    (hstrict : ∀ x, natVecGt hd (evalNatWordRL I r0.1 x) (evalNatWordRL I r0.2 x)) :
    False := by
  obtain ⟨n, q, hn, hk, hgap⟩ := zantemaZ_pump_params d hd
  have hderiv := (zantemaZ_master_chain btup zantemaZDPRules
    (by simp [zantemaZDPRules, zantemaZRules]) (by simp [zantemaZDPRules, zantemaZRules])
    (by simp [zantemaZDPRules, zantemaZRules]) (by simp [zantemaZDPRules, rZ_dp_s])
    (by simp [zantemaZDPRules, zantemaZRules]) (by simp [zantemaZDPRules, zantemaZRules])
    (by simp [zantemaZDPRules, rZ_dp_t]) n hn).2 r0 hr0
  rw [hgap] at hderiv
  exact nat_no_leftTop_RL hd I zantemaZDPRules r0 hweak hstrict [btup, h] [b] u1 (8 * n + 1) q hk hderiv

/-- Nonnegative arctic-natural (`A_N`, NOT `A_Z`) Weakly Monotone DP Top-Termination Barrier for `Z`
    (explicitly assuming weak orientation of `I ∪ Z`). -/
theorem zantemaZ_no_dp_top_arctic {d : Nat} (hd : 0 < d) (I : ZSym → ArcticAff d)
    (hdom : ∀ sym, (I sym).M ⟨0, hd⟩ ⟨0, hd⟩ ≠ none ∨ (I sym).v ⟨0, hd⟩ ≠ none)
    (hweak : ∀ r ∈ zantemaZDPRules, ∀ x, ArcticValid hd x → aVecGe (evalArcticWordRL I r.1 x) (evalArcticWordRL I r.2 x))
    (r0 : Rule ZSym) (hr0 : r0 ∈ zantemaZDPTopRules)
    (hstrict : ∀ x, ArcticValid hd x → aVecGt (evalArcticWordRL I r0.1 x) (evalArcticWordRL I r0.2 x)) :
    False := by
  obtain ⟨n, q, hn, hk, hgap⟩ := zantemaZ_pump_params d hd
  have hderiv := (zantemaZ_master_chain btup zantemaZDPRules
    (by simp [zantemaZDPRules, zantemaZRules]) (by simp [zantemaZDPRules, zantemaZRules])
    (by simp [zantemaZDPRules, zantemaZRules]) (by simp [zantemaZDPRules, rZ_dp_s])
    (by simp [zantemaZDPRules, zantemaZRules]) (by simp [zantemaZDPRules, zantemaZRules])
    (by simp [zantemaZDPRules, rZ_dp_t]) n hn).2 r0 hr0
  rw [hgap] at hderiv
  exact arctic_no_leftTop_RL hd I hdom zantemaZDPRules r0 hweak hstrict [btup, h] [b] u1 (8 * n + 1) q hk hderiv

end ZantemaZ

-- ============================================================================
-- SECTION 5: MATRIX & WELL-ORDER BARRIERS ON HYBRID `W''` (YAH §4.1)
--   `W'' = { f R → 0 R } ∪ X'` (simulates trivially terminating W(2k)=3k).
--   Exact scope:
--   • Direct (extended monotone) natural & arctic-natural (`A_N`, NOT `A_Z`) barriers
--     cover ALL 5 core rules `W''_0 = W'' \ { L i → L f }` in every dimension `d ≥ 1`.
--   • Weakly monotone left-top barriers cover ONLY the left-boundary rule `L 0 → L f i`;
--     weakly monotone right-top barriers cover ONLY the right-boundary rule `f R → 0 R`.
--   • Sharpness control (`hybridWpp_sharp_weakRL_internal_strict`, credited to ChatGPT/Opus):
--     the 1D weakly monotone RL map `f(x)=x+1, i=0=L=R≡0` weakly orients all 6 rules of `W''`
--     (and all 7 of `L`) while strictly orienting `f R → 0 R`, `f i i → i f`, and `f 0 → 0 f`.
-- ============================================================================

namespace HybridWpp

open WalkPumping MatrixBarriers CollatzL LSym

def rW_fR : Rule LSym := ([f, R], [c0, R])

/-- 5-rule core `W''_0 = W'' \ { L i → L f }`. -/
def wppCoreRules : SRS LSym :=
  [rW_fR, rL_fii, rL_i0, rL_f0, rL_L0]

/-- Full 6-rule hybrid `W''` from YAH §4.1. -/
def wppRules : SRS LSym :=
  rL_Li :: wppCoreRules

private theorem replicate_add {α : Type} (a b : Nat) (x : α) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp [List.replicate]
  | succ a ih => rw [Nat.succ_add]; simp only [List.replicate_succ, ih, List.cons_append]

private theorem w_push_f_uses (k : Nat) (hk : 1 ≤ k) (p q : List LSym) :
    RewWith wppCoreRules rL_fii
      (p ++ [f] ++ List.replicate (2 * k) i ++ q)
      (p ++ List.replicate k i ++ [f] ++ q) := by
  have hr : rL_fii ∈ wppCoreRules := by simp [wppCoreRules]
  have hgen : ∀ m p', Rew wppCoreRules
      (p' ++ [f] ++ List.replicate (2 * m) i ++ q)
      (p' ++ List.replicate m i ++ [f] ++ q) := by
    intro m
    induction m with
    | zero => intro p'; simp [List.replicate]; exact Rew.refl _
    | succ m ih =>
      intro p'
      have hs : Step wppCoreRules rL_fii
          (p' ++ [f] ++ List.replicate (2 * (m + 1)) i ++ q)
          ((p' ++ [i]) ++ [f] ++ List.replicate (2 * m) i ++ q) := by
        refine ⟨hr, p', List.replicate (2 * m) i ++ q, ?_, ?_⟩
        · have h2 : 2 * (m + 1) = 2 + 2 * m := by omega
          rw [h2, replicate_add]; simp [rL_fii, List.replicate, List.append_assoc]
        · simp [rL_fii, List.append_assoc]
      have hrest := ih (p' ++ [i])
      have hgoal : (p' ++ [i]) ++ List.replicate m i ++ [f] ++ q =
          p' ++ List.replicate (m + 1) i ++ [f] ++ q := by
        have h1 : m + 1 = 1 + m := by omega
        rw [h1, replicate_add]; simp [List.replicate, List.append_assoc]
      rw [hgoal] at hrest
      exact Rew.step hs hrest
  cases k with
  | zero => omega
  | succ k' =>
    have hs : Step wppCoreRules rL_fii
        (p ++ [f] ++ List.replicate (2 * (k' + 1)) i ++ q)
        ((p ++ [i]) ++ [f] ++ List.replicate (2 * k') i ++ q) := by
      refine ⟨hr, p, List.replicate (2 * k') i ++ q, ?_, ?_⟩
      · have h2 : 2 * (k' + 1) = 2 + 2 * k' := by omega
        rw [h2, replicate_add]; simp [rL_fii, List.replicate, List.append_assoc]
      · simp [rL_fii, List.append_assoc]
    have hrest := hgen k' (p ++ [i])
    have hgoal : (p ++ [i]) ++ List.replicate k' i ++ [f] ++ q =
        p ++ List.replicate (k' + 1) i ++ [f] ++ q := by
      have h1 : k' + 1 = 1 + k' := by omega
      rw [h1, replicate_add]; simp [List.replicate, List.append_assoc]
    rw [hgoal] at hrest
    exact ⟨_, _, Rew.refl _, hs, hrest⟩

private theorem w_push_0_uses (k : Nat) (hk : 1 ≤ k) (p q : List LSym) :
    RewWith wppCoreRules rL_i0
      (p ++ List.replicate k i ++ [c0] ++ q)
      (p ++ [c0] ++ List.replicate (3 * k) i ++ q) := by
  have hr : rL_i0 ∈ wppCoreRules := by simp [wppCoreRules]
  have hgen : ∀ m q', Rew wppCoreRules
      (p ++ List.replicate m i ++ [c0] ++ q')
      (p ++ [c0] ++ List.replicate (3 * m) i ++ q') := by
    intro m
    induction m with
    | zero => intro q'; simp [List.replicate]; exact Rew.refl _
    | succ m ih =>
      intro q'
      have hs : Step wppCoreRules rL_i0
          (p ++ List.replicate (m + 1) i ++ [c0] ++ q')
          (p ++ List.replicate m i ++ [c0] ++ (List.replicate 3 i ++ q')) := by
        refine ⟨hr, p ++ List.replicate m i, q', ?_, ?_⟩
        · rw [replicate_add m 1]; simp [rL_i0, List.replicate, List.append_assoc]
        · simp [rL_i0, List.replicate, List.append_assoc]
      have hrest := ih (List.replicate 3 i ++ q')
      have hgoal : p ++ [c0] ++ List.replicate (3 * m) i ++ (List.replicate 3 i ++ q') =
          p ++ [c0] ++ List.replicate (3 * (m + 1)) i ++ q' := by
        have h3 : 3 * (m + 1) = 3 * m + 3 := by omega
        rw [h3, replicate_add]; simp [List.append_assoc]
      rw [hgoal] at hrest
      exact Rew.step hs hrest
  cases k with
  | zero => omega
  | succ k' =>
    have hs : Step wppCoreRules rL_i0
        (p ++ List.replicate (k' + 1) i ++ [c0] ++ q)
        (p ++ List.replicate k' i ++ [c0] ++ (List.replicate 3 i ++ q)) := by
      refine ⟨hr, p ++ List.replicate k' i, q, ?_, ?_⟩
      · rw [replicate_add k' 1]; simp [rL_i0, List.replicate, List.append_assoc]
      · simp [rL_i0, List.replicate, List.append_assoc]
    have hrest := hgen k' (List.replicate 3 i ++ q)
    have hgoal : p ++ [c0] ++ List.replicate (3 * k') i ++ (List.replicate 3 i ++ q) =
        p ++ [c0] ++ List.replicate (3 * (k' + 1)) i ++ q := by
      have h3 : 3 * (k' + 1) = 3 * k' + 3 := by omega
      rw [h3, replicate_add]; simp [List.append_assoc]
    rw [hgoal] at hrest
    exact ⟨_, _, Rew.refl _, hs, hrest⟩

/-- Master all-5-core-rules derivation for YAH §4.1's hybrid `W''_0`:
    `L f 0 i^{2m} R →*_{W''_0} L f 0 i^{3m+3} R` for all `m ≥ 1`,
    using ALL 5 core rules, with `L 0 → L f i` at LEFT TOP and `f R → 0 R` at RIGHT TOP! -/
theorem hybridWpp_master_chain (m : Nat) (hm : 1 ≤ m) :
    let wStart := [L, f, c0] ++ List.replicate (2 * m) i ++ [R]
    let wEnd   := [L, f, c0] ++ List.replicate (3 * m + 3) i ++ [R]
    (∀ r ∈ wppCoreRules, RewWith wppCoreRules r wStart wEnd) ∧
    RewWithLeftTop wppCoreRules rL_L0 wStart wEnd ∧
    RewWithRightTop wppCoreRules rW_fR wStart wEnd := by
  intro wStart wEnd
  have hrfR  : rW_fR  ∈ wppCoreRules := by simp [wppCoreRules]
  have hrf0  : rL_f0  ∈ wppCoreRules := by simp [wppCoreRules]
  have hrL0  : rL_L0  ∈ wppCoreRules := by simp [wppCoreRules]
  have hri0  : rL_i0  ∈ wppCoreRules := by simp [wppCoreRules]
  let s1 := [L, c0, f] ++ List.replicate (2 * m) i ++ [R]
  let s2 := [L, c0] ++ List.replicate m i ++ [f, R]
  let s3 := [L, c0] ++ List.replicate m i ++ [c0, R]
  let s4 := [L, c0, c0] ++ List.replicate (3 * m) i ++ [R]
  let s5 := [L, f, i, c0] ++ List.replicate (3 * m) i ++ [R]
  have t01 : Step wppCoreRules rL_f0 wStart s1 :=
    ⟨hrf0, [L], List.replicate (2 * m) i ++ [R], by simp [wStart, rL_f0, List.append_assoc], by simp [s1, rL_f0, List.append_assoc]⟩
  have t12_w : RewWith wppCoreRules rL_fii s1 s2 := by
    have hp := w_push_f_uses m hm [L, c0] [R]
    have e1 : [L, c0] ++ [f] ++ List.replicate (2 * m) i ++ [R] = s1 := by simp [s1, List.append_assoc]
    have e2 : [L, c0] ++ List.replicate m i ++ [f] ++ [R] = s2 := by simp [s2, List.append_assoc]
    rw [e1, e2] at hp; exact hp
  have t12 : Rew wppCoreRules s1 s2 := by rcases t12_w with ⟨a, c, ha, hs, hc⟩; exact ha.trans ((Rew.single hs).trans hc)
  have t23_rt : RightTopStep rW_fR s2 s3 :=
    ⟨[L, c0] ++ List.replicate m i, by simp [s2, rW_fR, List.append_assoc], by simp [s3, rW_fR, List.append_assoc]⟩
  have t23 : Step wppCoreRules rW_fR s2 s3 := by
    rcases t23_rt with ⟨pre, e1, e2⟩; exact ⟨hrfR, pre, [], by simpa using e1, by simpa using e2⟩
  have t34_w : RewWith wppCoreRules rL_i0 s3 s4 := by
    have hp := w_push_0_uses m hm [L, c0] [R]
    have e1 : [L, c0] ++ List.replicate m i ++ [c0] ++ [R] = s3 := by simp [s3, List.append_assoc]
    have e2 : [L, c0] ++ [c0] ++ List.replicate (3 * m) i ++ [R] = s4 := by simp [s4, List.append_assoc]
    rw [e1, e2] at hp; exact hp
  have t34 : Rew wppCoreRules s3 s4 := by rcases t34_w with ⟨a, c, ha, hs, hc⟩; exact ha.trans ((Rew.single hs).trans hc)
  have t45_lt : LeftTopStep rL_L0 s4 s5 :=
    ⟨[c0] ++ List.replicate (3 * m) i ++ [R], by simp [s4, rL_L0, List.append_assoc], by simp [s5, rL_L0, List.append_assoc]⟩
  have t45 : Step wppCoreRules rL_L0 s4 s5 := by
    rcases t45_lt with ⟨suf, e1, e2⟩; exact ⟨hrL0, [], suf, e1, e2⟩
  have t5_end : Step wppCoreRules rL_i0 s5 wEnd := by
    refine ⟨hri0, [L, f], List.replicate (3 * m) i ++ [R], ?_, ?_⟩
    · simp [s5, rL_i0, List.append_assoc]
    · have ha : 3 * m + 3 = 3 + 3 * m := by omega
      dsimp only [wEnd]; rw [ha, replicate_add]; simp only [rL_i0, List.replicate, List.cons_append, List.nil_append]
  have p_5_end : Rew wppCoreRules s5 wEnd := Rew.single t5_end
  have p_4_end : Rew wppCoreRules s4 wEnd := (Rew.single t45).trans p_5_end
  have p_3_end : Rew wppCoreRules s3 wEnd := t34.trans p_4_end
  have p_2_end : Rew wppCoreRules s2 wEnd := (Rew.single t23).trans p_3_end
  have p_1_end : Rew wppCoreRules s1 wEnd := t12.trans p_2_end
  have p_0_1 : Rew wppCoreRules wStart s1 := Rew.single t01
  have p_0_2 : Rew wppCoreRules wStart s2 := p_0_1.trans t12
  have p_0_3 : Rew wppCoreRules wStart s3 := p_0_2.trans (Rew.single t23)
  have p_0_4 : Rew wppCoreRules wStart s4 := p_0_3.trans t34
  refine ⟨?_, ⟨s4, s5, p_0_4, t45_lt, p_5_end⟩, ⟨s2, s3, p_0_2, t23_rt, p_3_end⟩⟩
  intro r hr
  simp only [wppCoreRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨s2, s3, p_0_2, t23, p_3_end⟩
  · rcases t12_w with ⟨a, c, ha, hs, hc⟩; exact ⟨a, c, p_0_1.trans ha, hs, hc.trans p_2_end⟩
  · rcases t34_w with ⟨a, c, ha, hs, hc⟩; exact ⟨a, c, p_0_3.trans ha, hs, hc.trans p_4_end⟩
  · exact ⟨wStart, s1, Rew.refl _, t01, p_1_end⟩
  · exact ⟨s4, s5, p_0_4, t45, p_5_end⟩

private theorem hybridWpp_pump_params (d : Nat) (hd : 0 < d) :
    ∃ m q, 1 ≤ m ∧ d + 1 ≤ 2 * m ∧ 3 * m + 3 = 2 * m + q * fact (d + 1) := by
  have hf : 2 ≤ fact (d + 1) := by
    cases d with
    | zero => omega
    | succ d' =>
      simp only [fact]
      have hp := fact_pos (d' + 1)
      have h1 : 2 ≤ d' + 2 := by omega
      exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ hp)
  have hprod : 2 * (d + 3) ≤ (d + 3) * fact (d + 1) := by
    rw [Nat.mul_comm 2 (d + 3)]
    exact Nat.mul_le_mul_left (d + 3) hf
  let m := (d + 3) * fact (d + 1) - 3
  have hm3 : m + 3 = (d + 3) * fact (d + 1) := by omega
  refine ⟨m, d + 3, by omega, by omega, ?_⟩
  omega

/-- Direct (extended monotone) natural matrix barrier on the 5-rule core `W''_0` (RL):
    No extended monotone natural affine matrix interpretation of ANY dimension `d ≥ 1`
    can weakly orient `W''_0` (hence `W''`) while strictly orienting any of the 5 rules in `W''_0`. -/
theorem hybridWpp_no_direct_nat_RL {d : Nat} (hd : 0 < d) (I : LSym → NatAff d)
    (hext : ∀ s, 1 ≤ (I s).M ⟨0, hd⟩ ⟨0, hd⟩)
    (hweak : ∀ r ∈ wppCoreRules, ∀ x, natVecGe (evalNatWordRL I r.1 x) (evalNatWordRL I r.2 x))
    (r0 : Rule LSym) (hr0 : r0 ∈ wppCoreRules)
    (hstrict : ∀ x, natVecGt hd (evalNatWordRL I r0.1 x) (evalNatWordRL I r0.2 x)) :
    False := by
  obtain ⟨m, q, hm, hk, hgap⟩ := hybridWpp_pump_params d hd
  have hderiv := (hybridWpp_master_chain m hm).1 r0 hr0
  rw [hgap] at hderiv
  exact nat_no_direct_RL hd I hext wppCoreRules r0 hweak hstrict [L, f, c0] [R] i (2 * m) q hk hderiv

/-- Direct (extended monotone) natural matrix barrier on `W''_0` (LR = reversed). -/
theorem hybridWpp_no_direct_nat_LR {d : Nat} (hd : 0 < d) (I : LSym → NatAff d)
    (hext : ∀ s, 1 ≤ (I s).M ⟨0, hd⟩ ⟨0, hd⟩)
    (hweak : ∀ r ∈ wppCoreRules, ∀ x, natVecGe (evalNatWordLR I r.1 x) (evalNatWordLR I r.2 x))
    (r0 : Rule LSym) (hr0 : r0 ∈ wppCoreRules)
    (hstrict : ∀ x, natVecGt hd (evalNatWordLR I r0.1 x) (evalNatWordLR I r0.2 x)) :
    False := by
  obtain ⟨m, q, hm, hk, hgap⟩ := hybridWpp_pump_params d hd
  have hderiv := (hybridWpp_master_chain m hm).1 r0 hr0
  rw [hgap] at hderiv
  exact nat_no_direct_LR hd I hext wppCoreRules r0 hweak hstrict [L, f, c0] [R] i (2 * m) q hk hderiv

/-- Direct (extended monotone) arctic-natural (`A_N = Nat ∪ {-∞}`) matrix barrier on `W''_0` (RL). -/
theorem hybridWpp_no_direct_arctic_RL {d : Nat} (hd : 0 < d) (I : LSym → ArcticAff d)
    (hv : ∀ s j, (I s).v j = none)
    (hdiag : ∀ s, (I s).M ⟨0, hd⟩ ⟨0, hd⟩ ≠ none)
    (hweak : ∀ r ∈ wppCoreRules, ∀ x, ArcticValid hd x → aVecGe (evalArcticWordRL I r.1 x) (evalArcticWordRL I r.2 x))
    (r0 : Rule LSym) (hr0 : r0 ∈ wppCoreRules)
    (hstrict : ∀ x, ArcticValid hd x → aVecGt (evalArcticWordRL I r0.1 x) (evalArcticWordRL I r0.2 x)) :
    False := by
  obtain ⟨m, q, hm, hk, hgap⟩ := hybridWpp_pump_params d hd
  have hderiv := (hybridWpp_master_chain m hm).1 r0 hr0
  rw [hgap] at hderiv
  exact arctic_no_direct_RL hd I hv hdiag wppCoreRules r0 hweak hstrict [L, f, c0] [R] i (2 * m) q hk hderiv

/-- Direct (extended monotone) arctic-natural (`A_N = Nat ∪ {-∞}`) matrix barrier on `W''_0` (LR = reversed). -/
theorem hybridWpp_no_direct_arctic_LR {d : Nat} (hd : 0 < d) (I : LSym → ArcticAff d)
    (hv : ∀ s j, (I s).v j = none)
    (hdiag : ∀ s, (I s).M ⟨0, hd⟩ ⟨0, hd⟩ ≠ none)
    (hweak : ∀ r ∈ wppCoreRules, ∀ x, ArcticValid hd x → aVecGe (evalArcticWordLR I r.1 x) (evalArcticWordLR I r.2 x))
    (r0 : Rule LSym) (hr0 : r0 ∈ wppCoreRules)
    (hstrict : ∀ x, ArcticValid hd x → aVecGt (evalArcticWordLR I r0.1 x) (evalArcticWordLR I r0.2 x)) :
    False := by
  obtain ⟨m, q, hm, hk, hgap⟩ := hybridWpp_pump_params d hd
  have hderiv := (hybridWpp_master_chain m hm).1 r0 hr0
  rw [hgap] at hderiv
  exact arctic_no_direct_LR hd I hv hdiag wppCoreRules r0 hweak hstrict [L, f, c0] [R] i (2 * m) q hk hderiv

/-- Weakly monotone left top-termination barrier for the left-boundary rule `L 0 → L f i` ONLY
    in `W''_0` (Natural & nonnegative Arctic-Natural `A_N`, NOT `A_Z`). -/
theorem hybridWpp_no_leftTop_nat {d : Nat} (hd : 0 < d) (I : LSym → NatAff d)
    (hweak : ∀ r ∈ wppCoreRules, ∀ x, natVecGe (evalNatWordRL I r.1 x) (evalNatWordRL I r.2 x))
    (hstrict : ∀ x, natVecGt hd (evalNatWordRL I rL_L0.1 x) (evalNatWordRL I rL_L0.2 x)) :
    False := by
  obtain ⟨m, q, hm, hk, hgap⟩ := hybridWpp_pump_params d hd
  have hderiv := (hybridWpp_master_chain m hm).2.1
  rw [hgap] at hderiv
  exact nat_no_leftTop_RL hd I wppCoreRules rL_L0 hweak hstrict [L, f, c0] [R] i (2 * m) q hk hderiv

theorem hybridWpp_no_leftTop_arctic {d : Nat} (hd : 0 < d) (I : LSym → ArcticAff d)
    (hdom : ∀ s, (I s).M ⟨0, hd⟩ ⟨0, hd⟩ ≠ none ∨ (I s).v ⟨0, hd⟩ ≠ none)
    (hweak : ∀ r ∈ wppCoreRules, ∀ x, ArcticValid hd x → aVecGe (evalArcticWordRL I r.1 x) (evalArcticWordRL I r.2 x))
    (hstrict : ∀ x, ArcticValid hd x → aVecGt (evalArcticWordRL I rL_L0.1 x) (evalArcticWordRL I rL_L0.2 x)) :
    False := by
  obtain ⟨m, q, hm, hk, hgap⟩ := hybridWpp_pump_params d hd
  have hderiv := (hybridWpp_master_chain m hm).2.1
  rw [hgap] at hderiv
  exact arctic_no_leftTop_RL hd I hdom wppCoreRules rL_L0 hweak hstrict [L, f, c0] [R] i (2 * m) q hk hderiv

/-- Weakly monotone right (reversed) top-termination barrier for `f R → 0 R` in `W''_0` (Natural & Arctic `A_N`). -/
theorem hybridWpp_no_rightTop_nat {d : Nat} (hd : 0 < d) (I : LSym → NatAff d)
    (hweak : ∀ r ∈ wppCoreRules, ∀ x, natVecGe (evalNatWordLR I r.1 x) (evalNatWordLR I r.2 x))
    (hstrict : ∀ x, natVecGt hd (evalNatWordLR I rW_fR.1 x) (evalNatWordLR I rW_fR.2 x)) :
    False := by
  obtain ⟨m, q, hm, hk, hgap⟩ := hybridWpp_pump_params d hd
  have hderiv := (hybridWpp_master_chain m hm).2.2
  rw [hgap] at hderiv
  exact nat_no_rightTop_LR hd I wppCoreRules rW_fR hweak hstrict [L, f, c0] [R] i (2 * m) q hk hderiv

theorem hybridWpp_no_rightTop_arctic {d : Nat} (hd : 0 < d) (I : LSym → ArcticAff d)
    (hdom : ∀ s, (I s).M ⟨0, hd⟩ ⟨0, hd⟩ ≠ none ∨ (I s).v ⟨0, hd⟩ ≠ none)
    (hweak : ∀ r ∈ wppCoreRules, ∀ x, ArcticValid hd x → aVecGe (evalArcticWordLR I r.1 x) (evalArcticWordLR I r.2 x))
    (hstrict : ∀ x, ArcticValid hd x → aVecGt (evalArcticWordLR I rW_fR.1 x) (evalArcticWordLR I rW_fR.2 x)) :
    False := by
  obtain ⟨m, q, hm, hk, hgap⟩ := hybridWpp_pump_params d hd
  have hderiv := (hybridWpp_master_chain m hm).2.2
  rw [hgap] at hderiv
  exact arctic_no_rightTop_LR hd I hdom wppCoreRules rW_fR hweak hstrict [L, f, c0] [R] i (2 * m) q hk hderiv

/-- 3-Rule Transfinite Well-Order Collapse of `W''` (LR & RL) using `{ f R → 0 R, L i → L f, L 0 → L f i }`. -/
theorem hybridWpp_no_ordinal_1d_LR {α : Type} (W : WellOrder α) (I : LSym → α → α)
    (hsm : ∀ s, StrictMonoWO W (I s))
    (hweak : ∀ r ∈ [rW_fR, rL_Li, rL_L0], ∀ x, W.le (evalEndoLR I r.2 x) (evalEndoLR I r.1 x)) :
    ∀ s, isLDigit s → ∀ x, I s (I L x) = I L x := by
  have h_fR : ∀ x, W.le (I c0 x) (I f x) := by
    intro x
    have h := hweak rW_fR (by simp) x
    simp only [rW_fR, evalEndoLR] at h
    exact le_of_strictMonoWO W (hsm R) h
  have h_Li : ∀ x, W.le (I f (I L x)) (I i (I L x)) := by
    intro x; simpa [rL_Li, evalEndoLR] using hweak rL_Li (by simp) x
  have h_L0 : ∀ x, W.le (I i (I f (I L x))) (I c0 (I L x)) := by
    intro x; simpa [rL_L0, evalEndoLR] using hweak rL_L0 (by simp) x
  intro s hs x
  let y := I L x
  have hinf_f := inflationary_of_strictMonoWO W (hsm f) y
  have hinf_0 := inflationary_of_strictMonoWO W (hsm c0) y
  have hinf_i := inflationary_of_strictMonoWO W (hsm i) y
  have h1 : W.le (I i y) (I i (I f y)) := mono_of_strictMonoWO W (hsm i) hinf_f
  have h2 : W.le (I i (I f y)) (I c0 y) := h_L0 x
  have h3 : W.le (I c0 y) (I f y) := h_fR y
  have h4 : W.le (I f y) (I i y) := h_Li x
  have hif : I i (I f y) = I i y := W.le_antisymm (W.le_trans h2 (W.le_trans h3 h4)) h1
  have hfy : I f y = y := inj_of_strictMonoWO W (hsm i) hif
  have hiy : I i y = y := W.le_antisymm (W.le_trans h1 (W.le_trans h2 (W.le_trans h3 (Or.inr hfy)))) hinf_i
  have h0y : I c0 y = y := W.le_antisymm (W.le_trans h3 (Or.inr hfy)) hinf_0
  cases s with
  | f  => exact hfy
  | c0 => exact h0y
  | i  => exact hiy
  | L  => cases hs
  | R  => cases hs

theorem hybridWpp_no_ordinal_1d_RL {α : Type} (W : WellOrder α) (I : LSym → α → α)
    (hsm : ∀ s, StrictMonoWO W (I s))
    (hweak : ∀ r ∈ [rW_fR, rL_Li, rL_L0], ∀ x, W.le (evalEndoRL I r.2 x) (evalEndoRL I r.1 x)) :
    ∀ s, isLDigit s → ∀ x, I s (I R x) = I R x := by
  have h_Li : ∀ x, W.le (I f x) (I i x) := by
    intro x
    have h := hweak rL_Li (by simp) x
    simp only [rL_Li, evalEndoRL] at h
    exact le_of_strictMonoWO W (hsm L) h
  have h_L0 : ∀ x, W.le (I f (I i x)) (I c0 x) := by
    intro x
    have h := hweak rL_L0 (by simp) x
    simp only [rL_L0, evalEndoRL] at h
    exact le_of_strictMonoWO W (hsm L) h
  have h_fR : ∀ x, W.le (I c0 (I R x)) (I f (I R x)) := by
    intro x; simpa [rW_fR, evalEndoRL] using hweak rW_fR (by simp) x
  intro s hs x
  let y := I R x
  have hinf_f := inflationary_of_strictMonoWO W (hsm f) y
  have hinf_0 := inflationary_of_strictMonoWO W (hsm c0) y
  have hinf_i := inflationary_of_strictMonoWO W (hsm i) y
  have h1 : W.le (I f y) (I f (I i y)) := mono_of_strictMonoWO W (hsm f) hinf_i
  have h2 : W.le (I f (I i y)) (I c0 y) := h_L0 y
  have h3 : W.le (I c0 y) (I f y) := h_fR x
  have hfi : I f (I i y) = I f y := W.le_antisymm (W.le_trans h2 h3) h1
  have hiy : I i y = y := inj_of_strictMonoWO W (hsm f) hfi
  have hfy : I f y = y := W.le_antisymm (W.le_trans (h_Li y) (Or.inr hiy)) hinf_f
  have h0y : I c0 y = y := W.le_antisymm (W.le_trans h3 (Or.inr hfy)) hinf_0
  cases s with
  | f  => exact hfy
  | c0 => exact h0y
  | i  => exact hiy
  | L  => cases hs
  | R  => cases hs

/-- Sharpness positive control (credited to ChatGPT / Opus review):
    The 1D weakly monotone natural affine RL interpretation `f(x) = x + 1`, `i, 0, L, R ≡ 0`
    weakly orients ALL 6 rules of `W''` and ALL 7 rules of `L`, while strictly orienting
    the internal/non-left-boundary rules (`f R → 0 R`, `f i i → i f`, `f 0 → 0 f` in `W''`;
    `f R → R`, `f i R → 0 i i R`, `f i i → i f`, `f 0 → 0 f` in `L`) at every `x`.
    This proves why the weakly monotone `leftTop` barriers restrict strictly to boundary rules
    (`L 0 → L f i` / `{L i → L f, L 0 → L f i}`) and why extended monotonicity is required for
    internal rules. -/
theorem sharp_weakRL_internal_strict_Wpp_and_L :
    ∃ I : LSym → NatAff 1,
      (∀ r ∈ wppRules, ∀ x, natVecGe (evalNatWordRL I r.1 x) (evalNatWordRL I r.2 x)) ∧
      (∀ r ∈ [rW_fR, rL_fii, rL_f0], ∀ x,
        natVecGt (by decide : 0 < 1) (evalNatWordRL I r.1 x) (evalNatWordRL I r.2 x)) ∧
      (∀ r ∈ collatzLRules, ∀ x, natVecGe (evalNatWordRL I r.1 x) (evalNatWordRL I r.2 x)) ∧
      (∀ r ∈ [rL_fR, rL_fiR, rL_fii, rL_f0], ∀ x,
        natVecGt (by decide : 0 < 1) (evalNatWordRL I r.1 x) (evalNatWordRL I r.2 x)) := by
  let I : LSym → NatAff 1 := fun s =>
    match s with
    | f => ⟨fun _ _ => 1, fun _ => 1⟩
    | _ => ⟨fun _ _ => 0, fun _ => 0⟩
  refine ⟨I, ?_, ?_, ?_, ?_⟩
  · intro r hr x
    simp only [wppRules, wppCoreRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · intro k; rcases k with ⟨kv, hk⟩; have hk0 : kv = 0 := by omega
        subst hk0; simp [I, rL_Li, rW_fR, rL_fii, rL_i0, rL_f0, rL_L0,
          evalNatWordRL, evalNatAff, finSum, allFin, finListAux, listSum]
  · intro r hr x
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      · refine ⟨?_, ?_⟩
        · simp [I, rW_fR, rL_fii, rL_f0, evalNatWordRL, evalNatAff, finSum, allFin, finListAux, listSum]
        · intro k; rcases k with ⟨kv, hk⟩; have hk0 : kv = 0 := by omega
          subst hk0; simp [I, rW_fR, rL_fii, rL_f0, evalNatWordRL, evalNatAff, finSum, allFin, finListAux, listSum]
  · intro r hr x
    simp only [collatzLRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · intro k; rcases k with ⟨kv, hk⟩; have hk0 : kv = 0 := by omega
        subst hk0; simp [I, rL_fR, rL_fiR, rL_fii, rL_i0, rL_f0, rL_Li, rL_L0,
          evalNatWordRL, evalNatAff, finSum, allFin, finListAux, listSum]
  · intro r hr x
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      · refine ⟨?_, ?_⟩
        · simp [I, rL_fR, rL_fiR, rL_fii, rL_f0, evalNatWordRL, evalNatAff, finSum, allFin, finListAux, listSum]
        · intro k; rcases k with ⟨kv, hk⟩; have hk0 : kv = 0 := by omega
          subst hk0; simp [I, rL_fR, rL_fiR, rL_fii, rL_f0, evalNatWordRL, evalNatAff, finSum, allFin, finListAux, listSum]

end HybridWpp

-- ============================================================================
-- SECTION 6: AXIOM AUDIT OF ALL HEADLINE THEOREMS (ZERO `sorryAx`!)
-- ============================================================================

#print axioms WalkPumping.nat_sandwich_pump_ge
#print axioms WalkPumping.arctic_sandwich_pump_ge

#print axioms CollatzL.collatzL_no_direct_nat_RL
#print axioms CollatzL.collatzL_no_direct_nat_LR
#print axioms CollatzL.collatzL_no_direct_arctic_RL
#print axioms CollatzL.collatzL_no_direct_arctic_LR
#print axioms CollatzL.collatzL_no_leftTop_nat
#print axioms CollatzL.collatzL_no_leftTop_arctic
#print axioms CollatzL.collatzL_no_rightTop_nat
#print axioms CollatzL.collatzL_no_rightTop_arctic
#print axioms CollatzL.collatzL_no_ordinal_1d_LR
#print axioms CollatzL.collatzL_no_ordinal_1d_RL
#print axioms CollatzL.collatzL_no_2rule_forces_id_Nat
#print axioms CollatzL.collatzL_omega2_escape_LR
#print axioms CollatzL.collatzL_omega2_escape_RL

#print axioms ZantemaZ.zantemaZ_no_direct_nat_RL
#print axioms ZantemaZ.zantemaZ_no_direct_nat_LR
#print axioms ZantemaZ.zantemaZ_no_direct_arctic_RL
#print axioms ZantemaZ.zantemaZ_no_direct_arctic_LR
#print axioms ZantemaZ.zantemaZ_no_dp_top_nat
#print axioms ZantemaZ.zantemaZ_no_dp_top_arctic

#print axioms HybridWpp.hybridWpp_no_direct_nat_RL
#print axioms HybridWpp.hybridWpp_no_direct_nat_LR
#print axioms HybridWpp.hybridWpp_no_direct_arctic_RL
#print axioms HybridWpp.hybridWpp_no_direct_arctic_LR
#print axioms HybridWpp.hybridWpp_no_leftTop_nat
#print axioms HybridWpp.hybridWpp_no_leftTop_arctic
#print axioms HybridWpp.hybridWpp_no_rightTop_nat
#print axioms HybridWpp.hybridWpp_no_rightTop_arctic
#print axioms HybridWpp.hybridWpp_no_ordinal_1d_LR
#print axioms HybridWpp.hybridWpp_no_ordinal_1d_RL
#print axioms HybridWpp.sharp_weakRL_internal_strict_Wpp_and_L
