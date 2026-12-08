import CollatzLandZBarriers

namespace UnaryBarrier
open MatrixBarriers

inductive Direction | lr | rl

structure OrderData (X : Type) where
  le : X → X → Prop
  lt : X → X → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  excludes : ∀ {x y}, lt x y → ¬le y x

def fold {S X : Type} (I : S → X → X) : List S → X → X
  | [], x => x
  | s::w, x => I s (fold I w x)

def eval {S X} (d : Direction) (I : S → X → X) (w : List S) : X → X :=
  fold I (match d with | .rl => w | .lr => w.reverse)

theorem fold_append {S X} (I : S → X → X) (u v : List S) (x : X) :
    fold I (u++v) x = fold I u (fold I v x) := by
  induction u with
  | nil => rfl
  | cons s u ih => simp [fold,ih]

theorem fold_preserves {S X} (I : S → X → X) (rel : X → X → Prop)
    (mono : ∀ s x y, rel x y → rel (I s x) (I s y)) (u : List S) {x y : X}
    (h : rel x y) : rel (fold I u x) (fold I u y) := by
  induction u with
  | nil => exact h
  | cons s u ih => exact mono s _ _ ih

theorem contextual {S X} (d : Direction) (I : S → X → X) (rel : X → X → Prop)
    (mono : ∀ s x y, rel x y → rel (I s x) (I s y)) {l r : List S}
    (bare : ∀ x, rel (eval d I r x) (eval d I l x))
    (p s : List S) (x : X) :
    rel (eval d I (p++r++s) x) (eval d I (p++l++s) x) := by
  cases d with
  | rl =>
    simp only [eval,fold_append]
    exact fold_preserves I rel mono p (bare (fold I s x))
  | lr =>
    simp only [eval,List.reverse_append,fold_append]
    exact fold_preserves I rel mono s.reverse (bare (fold I p.reverse x))

structure Model {S X : Type} (d : Direction) (R : SRS S) (W : OrderData X) (I : S → X → X) where
  weakMono : ∀ s x y, W.le x y → W.le (I s x) (I s y)
  strictMono : ∀ s x y, W.lt x y → W.lt (I s x) (I s y)
  weakRules : ∀ q ∈ R, ∀ x, W.le (eval d I q.2 x) (eval d I q.1 x)

theorem path_weak {S X d R W I} (M : @Model S X d R W I) {u v} (h : Rew R u v) (x : X) :
    W.le (eval d I v x) (eval d I u x) := by
  induction h with
  | refl _ => exact W.refl _
  | step step _ ih =>
    obtain ⟨mem,p,s,rfl,rfl⟩ := step
    exact W.trans ih (contextual d I W.le M.weakMono (M.weakRules _ mem) p s x)

theorem marked_excludes {S X d R W I} (M : @Model S X d R W I) {q u v} (h : RewWith R q u v)
    (strict : ∀ x, W.lt (eval d I q.2 x) (eval d I q.1 x)) (x : X) :
    ¬ W.le (eval d I u x) (eval d I v x) := by
  obtain ⟨y,z,pre,⟨_,p,s,ey,ez⟩,post⟩ := h
  have drop : W.lt (eval d I z x) (eval d I y x) := ey ▸ ez ▸ contextual d I W.lt M.strictMono strict p s x
  intro hi
  exact W.excludes drop (W.trans (path_weak M pre x) (W.trans hi (path_weak M post x)))

def iter {X : Type} (g : X → X) : Nat → X → X
  | 0, x => x
  | n+1, x => g (iter g n x)

theorem fold_power {S X} (I : S → X → X) (s : S) (x : X) (n : Nat) :
    fold I (List.replicate n s) x = iter (I s) n x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,fold,iter,ih]

theorem advance {X} (W : OrderData X) (g : X → X)
    (mono : ∀ x y, W.le x y → W.le (g x) (g y)) (x : X) {i j}
    (h : W.le (iter g i x) (iter g j x)) (b : Nat) :
    W.le (iter g (i+b) x) (iter g (j+b) x) := by
  induction b with
  | zero => exact h
  | succ b ih => exact mono _ _ ih

theorem pump {X} (W : OrderData X) (g : X → X)
    (mono : ∀ x y, W.le x y → W.le (g x) (g y)) (x : X) {i t}
    (h : W.le (iter g i x) (iter g (i+t) x)) {n} (hn : i≤n) (q : Nat) :
    W.le (iter g n x) (iter g (n+t*q) x) := by
  induction q with
  | zero => simpa using W.refl (iter g n x)
  | succ q ih =>
    let b := n+t*q-i
    have e₁ : i+b=n+t*q := by dsimp [b]; omega
    have e₂ : i+t+b=n+t*(q+1) := by rw [Nat.mul_succ]; dsimp [b]; omega
    have step := advance W g mono x h b
    rw [e₁,e₂] at step
    exact W.trans ih step

/-- A fixed input has a comparable pair along the tally orbit, a property
    supplied by a WQO even when the tally interpretation decreases elsewhere. -/
def Good {X : Type} (W : OrderData X) := ∀ seq : Nat → X, ∃ i j, i<j ∧ W.le (seq i) (seq j)

def wrapped {S : Type} (p s : List S) (c : S) (n : Nat) := p++List.replicate n c++s

theorem no_unary {S X : Type} [Nonempty X] {d R W I} (M : @Model S X d R W I)
    (good : Good W) (p s : List S) (c : S) (r : Rule S)
    (links : ∀ i t : Nat, 0<t → ∃ n q, i≤n ∧ RewWith R r (wrapped p s c n) (wrapped p s c (n+t*q))) :
    ¬ ∀ x, W.lt (eval d I r.2 x) (eval d I r.1 x) := by
  intro strict
  obtain ⟨x⟩ := ‹Nonempty X›
  let inner := match d with | .lr => fold I p.reverse x | .rl => fold I s x
  obtain ⟨i,j,lt,cmp⟩ := good (fun k => iter (I c) k inner)
  let t := j-i
  have ht : 0<t := by dsimp [t]; omega
  have ij : j=i+t := by dsimp [t]; omega
  rw [ij] at cmp
  obtain ⟨n,q,hn,edge⟩ := links i t ht
  have rise := pump W (I c) (M.weakMono c) inner cmp hn q
  apply marked_excludes M edge strict x
  cases d with
  | lr =>
    simp only [eval,wrapped,List.reverse_append,List.reverse_replicate,fold_append,fold_power]
    exact fold_preserves I W.le M.weakMono s.reverse rise
  | rl =>
    simp only [eval,wrapped,fold_append,fold_power]
    exact fold_preserves I W.le M.weakMono p rise

open ZantemaZ

theorem zantema_all {X : Type} [Nonempty X] (d : Direction) (W : OrderData X)
    (good : Good W) (I : ZSym → X → X) (M : Model d zantemaZRules W I)
    (r : Rule ZSym) (hr : r∈zantemaZRules) :
    ¬ ∀ x, W.lt (eval d I r.2 x) (eval d I r.1 x) := by
  apply no_unary M good [.b,.h] [.b] .u1 r
  intro i t ht
  let q := i+2
  let m := t*q-1
  have prod : q≤t*q := Nat.le_mul_of_pos_left _ ht
  have hm : 1≤m := by dsimp [m,q] at *; omega
  have hn : i≤8*m+1 := by dsimp [m,q] at *; omega
  refine ⟨8*m+1,q,hn,?_⟩
  have h := (zantemaZ_master_chain .b zantemaZRules
    (by simp [zantemaZRules]) (by simp [zantemaZRules]) (by simp [zantemaZRules])
    (by simp [zantemaZRules,rZ_bs]) (by simp [zantemaZRules]) (by simp [zantemaZRules])
    (by simp [zantemaZRules,rZ_bt]) m hm).1 r hr
  have eq : 8*m+1+t*q=9*m+2 := by dsimp [m]; dsimp [q] at *; omega
  simpa only [wrapped,eq] using h

#print axioms no_unary
#print axioms zantema_all
end UnaryBarrier
