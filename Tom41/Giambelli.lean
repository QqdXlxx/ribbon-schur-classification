import Tom41.Families
import Tom41.TwoRows

/-!
# Two diagonal cells: Giambelli by a content-preserving reflection

A hook consists of its corner, a weakly increasing arm and a strictly
increasing leg. Place the hook with the smaller corner first. When its
arm fails the required strict comparisons, reflect the arms at the first
failure. Otherwise the corners are strictly ordered and a failure in
the legs permits the dual reflection. Both operations preserve the
two corners. In the second case interchange the resulting hooks so
that the leg lengths stay in their original positions.

This involution pairs every non-tableau on the direct side with a pair
on the crossed side. The unpaired fillings form the straight diagram.
-/

namespace Tom41.Giambelli

open Tableaux Tableaux.Diagram Families

def leZip : Row → Row → Bool
  | x :: u, y :: v => decide (x ≤ y) && leZip u v
  | _, _ => true

/-- The empty second row clause totalizes the function outside the
domain of the column reflection principle. -/
def reflectCol : Row → Row → Row × Row
  | x, [] => (x, [])
  | [], b :: y => (y, [b])
  | a :: x, b :: y =>
    if a ≤ b then
      let z := reflectCol x y
      (a :: z.1, b :: z.2)
    else (y, b :: a :: x)

private theorem stop_reflectCol (x : Row) (b : Nat) (y : Row)
    (hb : ∀ i ∈ x, b < i) :
    reflectCol x (b :: y) = (y, b :: x) := by
  cases x with
  | nil => rfl
  | cons a x =>
    have hn := Nat.not_le.mpr (hb a (by simp))
    simp [reflectCol, hn]

private theorem bad_at_start (x : Row) (b : Nat) (y : Row)
    (hb : ∀ i ∈ x, b < i) :
    (b :: y).length > x.length ∨ leZip x (b :: y) = false := by
  cases x with
  | nil => simp
  | cons a x =>
    have hn := Nat.not_le.mpr (hb a (by simp))
    simp [leZip, hn]

private theorem reflectCol_second_head (x : Row) (b : Nat) (y : Row) :
    ∃ t, (reflectCol x (b :: y)).2 = b :: t := by
  cases x with
  | nil => exact ⟨[],rfl⟩
  | cons a x =>
    by_cases h : a ≤ b
    · exact ⟨(reflectCol x y).2, by simp [reflectCol, h]⟩
    · exact ⟨a :: x, by simp [reflectCol, h]⟩

private theorem second_lower_bound (x y : Row) (b : Nat)
    (h : y.length > x.length ∨ leZip x y = false)
    (hy : ∀ i ∈ y, b < i)
    (hs : (reflectCol x y).2.Pairwise (· < ·)) :
    ∀ i ∈ (reflectCol x y).2, b < i := by
  cases y with
  | nil => cases x <;> simp [leZip] at h
  | cons d y =>
    have hbd := hy d (by simp)
    obtain ⟨t, ht⟩ := reflectCol_second_head x d y
    rw [ht] at hs ⊢
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hbd
    · exact Nat.lt_trans hbd ((List.pairwise_cons.mp hs).1 i hi)

/-- Column reflection is an involution on the set of bad column pairs. It
preserves strict increase and the multiset of entries, and exchanges
lengths with a shift of one. -/
theorem reflectCol_spec (x y : Row) (hx : x.Pairwise (· < ·)) (hy : y.Pairwise (· < ·))
    (h : y.length > x.length ∨ leZip x y = false) :
    let p := (reflectCol x y).1
    let q := (reflectCol x y).2
    p.Pairwise (· < ·) ∧ q.Pairwise (· < ·) ∧
    p.length + 1 = y.length ∧ q.length = x.length + 1 ∧
    (q.length > p.length ∨ leZip p q = false) ∧
    (p ++ q).Perm (x ++ y) ∧ reflectCol p q = (x,y) := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simp [leZip] at h
    | cons b y =>
      obtain ⟨hb, hs⟩ := List.pairwise_cons.mp hy
      exact ⟨hs, by simp [reflectCol], rfl, rfl, bad_at_start y b [] hb,
        by
          change (y ++ [b]).Perm (b :: y)
          have hp := List.perm_middle (a := b) (l₁ := y) (l₂ := [])
          rw [List.append_nil] at hp
          exact hp,
        stop_reflectCol y b [] hb⟩
  | cons a x ih =>
    cases y with
    | nil => simp [leZip] at h
    | cons b y =>
      obtain ⟨hb, ht⟩ := List.pairwise_cons.mp hy
      by_cases hab : a ≤ b
      · obtain ⟨ha, hs⟩ := List.pairwise_cons.mp hx
        have htail : y.length > x.length ∨ leZip x y = false := by
          simpa [leZip, hab] using h
        obtain ⟨hp,hq,lp,lq,bad,perm,inv⟩ := ih y hs ht htail
        let p := (reflectCol x y).1
        let q := (reflectCol x y).2
        have pp : ∀ i ∈ p, a < i := by
          intro i hi
          have hi' : i ∈ x ++ y := perm.mem_iff.mp (List.mem_append_left q hi)
          rcases List.mem_append.mp hi' with hi | hi
          · exact ha i hi
          · exact Nat.lt_of_le_of_lt hab (hb i hi)
        have qq := second_lower_bound x y b htail hb hq
        have e : reflectCol (a :: x) (b :: y) = (a :: p, b :: q) := by
          simp [reflectCol, hab, p, q]
        rw [e]
        refine ⟨List.pairwise_cons.mpr ⟨pp,hp⟩, List.pairwise_cons.mpr ⟨qq,hq⟩,
          congrArg Nat.succ lp, congrArg Nat.succ lq, ?_, ?_, ?_⟩
        · simpa [leZip, hab, p, q] using bad
        · exact List.Perm.cons a
            (List.perm_middle.trans ((List.Perm.cons b perm).trans List.perm_middle.symm))
        · change reflectCol (a :: p) (b :: q) = _
          have e' : reflectCol p q = (x,y) := inv
          simp [reflectCol, hab, e']
      · have hall : ∀ i ∈ a :: x, b < i := by
          intro i hi
          rcases List.mem_cons.mp hi with rfl | hi
          · exact Nat.lt_of_not_le hab
          · exact Nat.lt_trans (Nat.lt_of_not_le hab) ((List.pairwise_cons.mp hx).1 i hi)
        rw [stop_reflectCol _ _ _ hall]
        exact ⟨ht, List.pairwise_cons.mpr ⟨hall,hx⟩, rfl, rfl, bad_at_start y b (a :: x) hb,
          List.perm_middle.trans
            ((List.Perm.cons b List.perm_append_comm).trans List.perm_middle.symm),
          stop_reflectCol y b (a :: x) hb⟩


/-- Remove the two corners from the arm and leg lists. -/
structure H where
  k : Nat
  x : Row
  u : Row
  deriving DecidableEq

def H.good (p : H) : Prop := Weak (p.k :: p.x) ∧ (p.k :: p.u).Pairwise (· < ·)
def H.wt (p : H) := p.k :: (p.x ++ p.u)
abbrev HP := H × H
def mass (z : HP) := z.1.wt ++ z.2.wt

abbrev armBad (p q : H) :=
  (q.k :: q.x).length > p.x.length ∨ ltZip p.x (q.k :: q.x) = false
abbrev legBad (p q : H) :=
  (q.k :: q.u).length > p.u.length ∨ leZip p.u (q.k :: q.u) = false
abbrev bad (p q : H) := armBad p q ∨ legBad p q
abbrev neither (p q : H) := bad p q ∧ bad q p

theorem corners {p q : H} (hp : p.good) (h : ¬ armBad p q) : p.k < q.k := by
  obtain ⟨a,u,v⟩ := p
  cases u with
  | nil => simp [armBad] at h
  | cons b u =>
    have ha : a ≤ b := (List.pairwise_cons.mp hp.1).1 b (by simp)
    have hb : b < q.k := by
      apply Classical.byContradiction
      intro he
      exact h (Or.inr (by simp [ltZip,he]))
    exact Nat.lt_of_le_of_lt ha hb

private theorem arm_head (x y : Row) (b : Nat) :
    ∃ t, (reflection x (b :: y)).2 = b :: t := by
  cases x with
  | nil => exact ⟨[],rfl⟩
  | cons a x =>
    by_cases h : a < b
    · exact ⟨(reflection x y).2, by simp [reflection,h]⟩
    · exact ⟨a :: x, by simp [reflection,h]⟩

private theorem move_bound {a b : Nat} {x y p q : Row} (ha : Weak (a :: x))
    (hb : Weak (b :: y)) (hab : a ≤ b) (hp : Weak p)
    (hw : (p ++ b :: q).Perm (x ++ b :: y)) : Weak (a :: p) := by
  apply List.pairwise_cons.mpr
  refine ⟨?_,hp⟩
  intro i hi
  have hi' := hw.mem_iff.mp (List.mem_append_left _ hi)
  rcases List.mem_append.mp hi' with h|h
  · exact (List.pairwise_cons.mp ha).1 _ h
  rcases List.mem_cons.mp h with rfl|h
  · exact hab
  · exact Nat.le_trans hab ((List.pairwise_cons.mp hb).1 i h)

private theorem move_strict {a b : Nat} {x y p q : Row} (ha : (a :: x).Pairwise (· < ·))
    (hb : (b :: y).Pairwise (· < ·)) (hab : a < b) (hp : p.Pairwise (· < ·))
    (hw : (p ++ b :: q).Perm (x ++ b :: y)) : (a :: p).Pairwise (· < ·) := by
  apply List.pairwise_cons.mpr
  refine ⟨?_,hp⟩
  intro i hi
  have hi' := hw.mem_iff.mp (List.mem_append_left _ hi)
  rcases List.mem_append.mp hi' with h|h
  · exact (List.pairwise_cons.mp ha).1 _ h
  rcases List.mem_cons.mp h with rfl|h
  · exact hab
  · exact Nat.lt_trans hab ((List.pairwise_cons.mp hb).1 i h)

private theorem shuffle (a b c d : Row) :
    ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  have e := ((List.perm_append_comm (l₁ := b) (l₂ := c)).append_right d).append_left a
  simpa [List.append_assoc] using e

private theorem mass_order (p q : H) :
    (mass (p,q)).Perm (p.k :: q.k :: ((p.x ++ q.x) ++ (p.u ++ q.u))) := by
  unfold mass H.wt
  simp only [List.cons_append]
  exact List.Perm.cons _ (List.perm_middle.trans (List.Perm.cons _ (shuffle _ _ _ _)))

private theorem tails {p q x y : Row} {b : Nat}
    (hp : (p ++ b :: q).Perm (x ++ b :: y)) : (p ++ q).Perm (x ++ y) :=
  ((List.perm_middle.symm.trans hp).trans List.perm_middle).cons_inv

/-- Work with the smaller corner first. An arm failure keeps the legs
fixed. With sound arms the leg reflection is followed by a swap. -/
def step (p q : H) : HP :=
  if armBad p q then
    let z := reflection p.x (q.k :: q.x)
    (⟨p.k,z.1,p.u⟩,⟨q.k,z.2.tail,q.u⟩)
  else
    let z := reflectCol p.u (q.k :: q.u)
    (⟨q.k,q.x,z.2.tail⟩,⟨p.k,p.x,z.1⟩)

def switch (z : HP) : HP :=
  if z.1.k ≤ z.2.k then step z.1 z.2 else (step z.2 z.1).swap

structure Changes (p q : H) (z : HP) : Prop where
  first : z.1.good
  second : z.2.good
  arm₁ : z.1.x.length = q.x.length
  arm₂ : z.2.x.length = p.x.length
  leg₁ : z.1.u.length = p.u.length
  leg₂ : z.2.u.length = q.u.length
  invalid : neither z.1 z.2
  weight : (mass z).Perm (mass (p,q))
  inverse : switch z = (p,q)
  unequal : p.k ≠ q.k → z.1.k ≠ z.2.k

theorem step_spec (p q : H) (hp : p.good) (hq : q.good)
    (hle : p.k ≤ q.k) (hbad : bad p q) : Changes p q (step p q) := by
  by_cases ha : armBad p q
  · obtain ⟨hs,ht,ls,lt,bs,perm,inv⟩ :=
      reflection_spec p.x (q.k :: q.x) (List.pairwise_cons.mp hp.1).2 hq.1 ha
    obtain ⟨y,hy⟩ := arm_head p.x q.x q.k
    let x := (reflection p.x (q.k :: q.x)).1
    rw [hy] at ht lt bs perm inv
    have ex : step p q = (⟨p.k,x,p.u⟩,⟨q.k,y,q.u⟩) := by
      simp [step,ha,hy,x]
    rw [ex]
    have hx : Weak (p.k :: x) := move_bound hp.1 hq.1 hle hs perm
    have hr : armBad ⟨p.k,x,p.u⟩ ⟨q.k,y,q.u⟩ := bs
    have hu : H.good ⟨q.k,y,q.u⟩ := ⟨ht,hq.2⟩
    refine ⟨⟨hx,hp.2⟩,hu,Nat.add_right_cancel ls,Nat.add_right_cancel lt,rfl,rfl,
      ⟨Or.inl hr,?_⟩,?_,?_,fun hn => hn⟩
    · left
      apply Classical.byContradiction
      intro h
      exact Nat.not_lt.mpr hle (corners (p := ⟨q.k,y,q.u⟩) (q := ⟨p.k,x,p.u⟩) hu h)
    · refine (mass_order _ _).trans (List.Perm.trans ?_ (mass_order p q).symm)
      exact List.Perm.cons _ (List.Perm.cons _ ((tails perm).append_right _))
    · have hi : reflection x (q.k :: y) = (p.x,q.k :: q.x) := inv
      simp [switch,hle,step,hr,hi]
  · have hv := hbad.resolve_left ha
    have hlt := corners hp ha
    obtain ⟨hs,ht,ls,lt,bs,perm,inv⟩ :=
      reflectCol_spec p.u (q.k :: q.u) (List.pairwise_cons.mp hp.2).2 hq.2 hv
    obtain ⟨v,hv'⟩ := reflectCol_second_head p.u q.k q.u
    let u := (reflectCol p.u (q.k :: q.u)).1
    rw [hv'] at ht lt bs perm inv
    have ex : step p q = (⟨q.k,q.x,v⟩,⟨p.k,p.x,u⟩) := by
      simp [step,ha,hv',u]
    rw [ex]
    have hu : H.good ⟨p.k,p.x,u⟩ := ⟨hp.1,move_strict hp.2 hq.2 hlt hs perm⟩
    have hvv : H.good ⟨q.k,q.x,v⟩ := ⟨hq.1,ht⟩
    refine ⟨hvv,hu,rfl,rfl,Nat.add_right_cancel lt,Nat.add_right_cancel ls,
      ⟨?_,Or.inr bs⟩,?_,?_,fun hn => Ne.symm hn⟩
    · left
      apply Classical.byContradiction
      intro h
      exact Nat.not_lt.mpr hle (corners (p := ⟨q.k,q.x,v⟩) (q := ⟨p.k,p.x,u⟩) hvv h)
    · refine List.perm_append_comm.trans ?_
      refine (mass_order ⟨p.k,p.x,u⟩ ⟨q.k,q.x,v⟩).trans (List.Perm.trans ?_ (mass_order p q).symm)
      exact List.Perm.cons _ (List.Perm.cons _ ((tails perm).append_left _))
    · have hi : reflectCol u (q.k :: v) = (p.u,q.k :: q.u) := inv
      have hn : ¬armBad ⟨p.k,p.x,u⟩ ⟨q.k,q.x,v⟩ := ha
      simp [switch,Nat.not_le.mpr hlt,step,hn,hi]

private theorem switch_swap (z : HP) (hne : z.1.k ≠ z.2.k) :
    switch z.swap = (switch z).swap := by
  by_cases h : z.1.k ≤ z.2.k
  · simp [switch,h,show ¬z.2.k ≤ z.1.k by omega]
  · simp [switch,h,show z.2.k ≤ z.1.k by omega]

theorem switch_spec (p q : H) (hp : p.good) (hq : q.good)
    (hbad : neither p q) : Changes p q (switch (p,q)) := by
  by_cases h : p.k ≤ q.k
  · simpa [switch,h] using step_spec p q hp hq h hbad.1
  · have he := step_spec q p hq hp (by omega) hbad.2
    have hn : q.k ≠ p.k := by omega
    have hr : switch (p,q) = (step q p).swap := by simp [switch,h]
    rw [hr]
    refine ⟨he.second,he.first,he.arm₂,he.arm₁,he.leg₂,he.leg₁,
      ⟨he.invalid.2,he.invalid.1⟩,?_,?_,fun _ => Ne.symm (he.unequal hn)⟩
    · exact List.perm_append_comm.trans (he.weight.trans List.perm_append_comm)
    · rw [switch_swap _ (he.unequal hn),he.inverse]
      rfl

/-! ## Recording the independent hooks -/

def singles (u : Row) := u.map (fun i => [i])

private theorem singles_flatten (u : Row) : (singles u).flatten = u := by
  induction u <;> simp_all [singles]

private theorem singles_lengths (u : Row) :
    (singles u).map List.length = ones u.length := by
  simp [singles,List.map_map,Function.comp_def,ones,List.map_const']

private theorem singles_rows (u : Row) : rows (singles u) = true := by
  induction u <;> simp_all [rows,singles]

private theorem singles_exists {d : Nat} {g : Grid} (hs : g.map List.length = ones d) :
    ∃ u, u.length = d ∧ g = singles u := by
  induction d generalizing g with
  | zero =>
    have : g = [] := by simpa [ones] using hs
    exact ⟨[],rfl,this⟩
  | succ d ih =>
    rw [ones,List.replicate_succ] at hs
    obtain ⟨r,t,rfl,hr,ht⟩ := List.map_eq_cons_iff.mp hs
    obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp hr
    obtain ⟨u,hu,rfl⟩ := ih ht
    exact ⟨i::u,by simp [hu],rfl⟩

private theorem strict_step (i j : Nat) (u : Row) :
    (i :: j :: u).Pairwise (· < ·) ↔ i < j ∧ (j :: u).Pairwise (· < ·) := by
  constructor
  · intro h
    have e := List.pairwise_cons.mp h
    exact ⟨e.1 j (by simp),e.2⟩
  · rintro ⟨h,ht⟩
    refine List.pairwise_cons.mpr ⟨?_,ht⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact h
    · exact Nat.lt_trans h ((List.pairwise_cons.mp ht).1 k hk)

private theorem weak_step (i j : Nat) (u : Row) :
    Weak (i :: j :: u) ↔ i ≤ j ∧ Weak (j :: u) := by
  constructor
  · intro h
    have e := List.pairwise_cons.mp h
    exact ⟨e.1 j (by simp),e.2⟩
  · rintro ⟨h,ht⟩
    refine List.pairwise_cons.mpr ⟨?_,ht⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact h
    · exact Nat.le_trans h ((List.pairwise_cons.mp ht).1 k hk)

private theorem singles_cols (d : Diagram) (k : Nat) (x u : Row) :
    cols d ((k :: x) :: singles u) = true ↔ (k :: u).Pairwise (· < ·) := by
  induction u generalizing k x with
  | nil => simp [cols,singles]
  | cons i u ih =>
    change cols d ((k :: x) :: [i] :: singles u) = true ↔ _
    rw [strict_step,cols,Bool.and_eq_true,ih i []]
    cases d <;> cases x <;> simp [offset,ltZip]

def toGrid (p : H) : Grid := (p.k :: p.x) :: singles p.u

def readHook (g : Grid) : H :=
  let r := g.headD []
  ⟨r.headD 0,r.tail,g.tail.map (fun x => x.headD 0)⟩

private theorem read_toGrid (p : H) : readHook (toGrid p) = p := by
  simp [readHook,toGrid,singles,List.map_map,Function.comp_def]

private theorem toGrid_flatten (p : H) : (toGrid p).flatten = p.wt := by
  simp [toGrid,H.wt,singles_flatten]

private theorem toGrid_shape (p : H) :
    (toGrid p).map List.length = hook (p.x.length+1) p.u.length := by
  simp [toGrid,hook,singles_lengths]

private theorem toGrid_good (p : H) : valid ribbon (toGrid p) = true ↔ p.good := by
  simp only [toGrid,valid,Bool.and_eq_true,singles_cols,H.good]
  have e := singles_rows p.u
  simp only [rows,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at e ⊢
  exact and_congr ⟨fun h => h.1,fun h => ⟨h,e⟩⟩ Iff.rfl

private theorem toGrid_form {a d : Nat} {g : Grid} (ha : 0 < a)
    (h : g.map List.length = hook a d) :
    ∃ p, g = toGrid p ∧ p.x.length+1 = a ∧ p.u.length = d := by
  obtain ⟨x,t,rfl,hx,ht⟩ := List.map_eq_cons_iff.mp h
  obtain ⟨u,hu,rfl⟩ := singles_exists ht
  cases x with
  | nil => simp at hx; omega
  | cons k x => exact ⟨⟨k,x,u⟩,rfl,hx,hu⟩

def readBlocks (t : Blocks) : HP := (readHook t.1,readHook t.2)
def allPairs (A B C D : Nat) (w : Row) : List HP :=
  (blockFillings (hook A D) (hook B C) w).map readBlocks

structure Size (A B C D : Nat) (p q : H) : Prop where
  ax : p.x.length + 1 = A
  bx : q.x.length + 1 = B
  cu : q.u.length = C
  du : p.u.length = D

theorem allPairs_spec {A B C D : Nat} (ha : 0 < A) (hb : 0 < B) (w : Row) :
    ListsExactly (fun z : HP => Size A B C D z.1 z.2 ∧ z.1.good ∧ z.2.good ∧
      (mass z).Perm w) (allPairs A B C D w) := by
  constructor
  · apply mapped_nodup (g := fun z => (toGrid z.1,toGrid z.2)) (block_nodup _ _ _)
    rintro ⟨u,v⟩ h
    obtain ⟨hu,hv,_⟩ := block_mem.mp h
    obtain ⟨p,rfl,_⟩ := toGrid_form ha hu
    obtain ⟨q,rfl,_⟩ := toGrid_form hb hv
    simp [readBlocks,read_toGrid]
  · rintro ⟨p,q⟩
    rw [allPairs,List.mem_map]
    constructor
    · rintro ⟨⟨u,v⟩,hm,he⟩
      obtain ⟨hu,hv,hperm,h₁,h₂⟩ := block_mem.mp hm
      obtain ⟨p',rfl,hx,hd⟩ := toGrid_form ha hu
      obtain ⟨q',rfl,hy,hc⟩ := toGrid_form hb hv
      simp only [readBlocks,read_toGrid,Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      rw [toGrid_flatten,toGrid_flatten] at hperm
      exact ⟨⟨hx,hy,hc,hd⟩,(toGrid_good _).mp h₁,(toGrid_good _).mp h₂,hperm⟩
    · rintro ⟨hs,hp,hq,hw⟩
      refine ⟨(toGrid p,toGrid q),block_mem.mpr ?_,by simp [readBlocks,read_toGrid]⟩
      change Size A B C D p q at hs
      exact ⟨by rw [toGrid_shape,hs.ax,hs.du],by rw [toGrid_shape,hs.bx,hs.cu],
        by rw [toGrid_flatten,toGrid_flatten]; exact hw,
        (toGrid_good _).mpr hp,(toGrid_good _).mpr hq⟩

def isBad (z : HP) := decide (neither z.1 z.2)

/-- In the crossed assignment the first arm is too short, while for
the opposite ordering the first leg is too short. -/
private theorem crossed_bad {A B C D : Nat} {p q : H}
    (hba : B < A) (hcd : C < D) (hs : Size B A C D p q) :
    neither p q := by
  obtain ⟨hx,hy,hc,hd⟩ := hs
  exact ⟨Or.inl (Or.inl (by simp; omega)),Or.inr (Or.inl (by simp; omega))⟩

theorem bad_count {A B C D : Nat} (hb : 0 < B) (hba : B < A) (hcd : C < D) (w : Row) :
    ((allPairs A B C D w).filter isBad).length = (allPairs B A C D w).length := by
  have ha : 0 < A := by omega
  have f := allPairs_spec (C:=C) (D:=D) ha hb w
  have g := allPairs_spec (C:=C) (D:=D) hb ha w
  apply same_count (List.Pairwise.filter _ f.1) g.1 switch switch
  · rintro ⟨p,q⟩ h
    obtain ⟨hm,hb'⟩ := List.mem_filter.mp h
    obtain ⟨hs,hp,hq,hw⟩ := (f.2 _).mp hm
    have e := switch_spec p q hp hq (of_decide_eq_true hb')
    exact ⟨(g.2 _).mpr ⟨⟨(congrArg Nat.succ e.arm₁).trans hs.bx,(congrArg Nat.succ e.arm₂).trans hs.ax,e.leg₂.trans hs.cu,e.leg₁.trans hs.du⟩,
      e.first,e.second,e.weight.trans hw⟩,e.inverse⟩
  · rintro ⟨p,q⟩ h
    obtain ⟨hs,hp,hq,hw⟩ := (g.2 _).mp h
    have e := switch_spec p q hp hq (crossed_bad hba hcd hs)
    exact ⟨List.mem_filter.mpr ⟨(f.2 _).mpr
      ⟨⟨(congrArg Nat.succ e.arm₁).trans hs.bx,(congrArg Nat.succ e.arm₂).trans hs.ax,e.leg₂.trans hs.cu,e.leg₁.trans hs.du⟩,
        e.first,e.second,e.weight.trans hw⟩,decide_eq_true e.invalid⟩,e.inverse⟩

/-! ## The straight shape and its diagonal hooks -/

/-- The tail of a shape of diagonal length two has two columns followed
by a possibly empty single column. -/
def zipLegs : Row → Row → Grid
  | u, [] => singles u
  | i :: u, j :: v => [i,j] :: zipLegs u v
  | [], _ :: _ => []

def readLegs : Grid → Row × Row
  | [] => ([],[])
  | [i] :: g => (i :: (readLegs g).1,(readLegs g).2)
  | [i,j] :: g => (i :: (readLegs g).1,j :: (readLegs g).2)
  | _ => ([],[])

private theorem read_singles (u : Row) : readLegs (singles u) = (u,[]) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    change readLegs ([i] :: singles u) = _
    rw [readLegs,ih]

theorem zip_data (u v : Row) (h : v.length ≤ u.length) :
    readLegs (zipLegs u v) = (u,v) ∧
    (zipLegs u v).map List.length = twos v.length ++ ones (u.length-v.length) ∧
    (zipLegs u v).flatten.Perm (u ++ v) := by
  induction v generalizing u with
  | nil =>
    simp [zipLegs,read_singles,singles_lengths,singles_flatten,twos]
  | cons j v ih =>
    cases u with
    | nil => simp at h
    | cons i u =>
      obtain ⟨e,s,p⟩ := ih u (by simpa using h)
      refine ⟨?_,?_,?_⟩
      · rw [zipLegs,readLegs,e]
      · simp [zipLegs,s,twos,List.replicate_succ]
      · simp only [zipLegs,List.flatten_cons,List.cons_append,List.nil_append]
        exact List.Perm.cons i ((List.Perm.cons j p).trans List.perm_middle.symm)

private theorem zip_form {C d : Nat} {g : Grid}
    (h : g.map List.length = twos C ++ ones d) :
    ∃ u v, u.length = C+d ∧ v.length = C ∧ g = zipLegs u v := by
  induction C generalizing g with
  | zero =>
    obtain ⟨u,hu,rfl⟩ := singles_exists (d:=d) h
    exact ⟨u,[],by simp [hu],rfl,by simp [zipLegs]⟩
  | succ c ih =>
    rw [twos,List.replicate_succ,List.cons_append] at h
    obtain ⟨x,t,rfl,hx,ht⟩ := List.map_eq_cons_iff.mp h
    obtain ⟨u,v,hu,hv,rfl⟩ := ih ht
    match x with
    | [] | [_] | _ :: _ :: _ :: _ => simp at hx
    | [i,j] => exact ⟨i :: u,j :: v,by simp [hu]; omega,by simp [hv],rfl⟩

private theorem zip_rows (u v : Row) (h : v.length ≤ u.length) :
    rows (zipLegs u v) = leZip u v := by
  induction v generalizing u with
  | nil => cases u <;> simp [zipLegs,singles_rows,leZip]
  | cons j v ih =>
    cases u with
    | nil => simp at h
    | cons i u =>
      have e := ih u (by simpa using h)
      change (decide (Weak [i,j]) && rows (zipLegs u v)) = _
      rw [e]
      simp [Weak,leZip]

private theorem zip_cols (i j : Nat) (x u v : Row) (h : v.length ≤ u.length) :
    cols straight ((i :: j :: x) :: zipLegs u v) = true ↔
    (i :: u).Pairwise (· < ·) ∧ (j :: v).Pairwise (· < ·) := by
  induction v generalizing i j x u with
  | nil =>
    rw [zipLegs,singles_cols straight i (j :: x) u]
    simp
  | cons b v ih =>
    cases u with
    | nil => simp at h
    | cons a u =>
      rw [zipLegs,cols,Bool.and_eq_true,ih a b [] u (by simpa using h),
        strict_step i a u,strict_step j b v]
      have e : ltZip (i :: j :: x) ([a,b].drop (offset straight [a,b])) = true ↔
          i < a ∧ j < b := by cases x <;> simp [offset,ltZip]
      rw [e]
      grind

def assemble (z : HP) : Grid :=
  let p := z.1
  let q := z.2
  (p.k :: p.x) :: (p.u.headD 0 :: q.k :: q.x) :: zipLegs p.u.tail q.u

def extract : Grid → HP
  | (a :: x) :: (i :: b :: y) :: g =>
    (⟨a,x,i :: (readLegs g).1⟩,⟨b,y,(readLegs g).2⟩)
  | _ => (⟨0,[],[]⟩,⟨0,[],[]⟩)

private theorem assemble_left {p q : H} (h : q.u.length < p.u.length) :
    extract (assemble (p,q)) = (p,q) := by
  obtain ⟨a,x,u⟩ := p
  obtain ⟨b,y,v⟩ := q
  cases u with
  | nil => simp at h
  | cons i u =>
    have hu : v.length ≤ u.length := by simp at h; omega
    simp [assemble,extract,(zip_data u v hu).1]

private theorem assemble_shape {A B C D : Nat} {p q : H} (hs : Size A B C D p q)
    (hcd : C < D) : (assemble (p,q)).map List.length = BShape A B C D := by
  have hl : q.u.length ≤ p.u.tail.length := by simp [hs.cu,hs.du]; omega
  simp only [assemble,List.map_cons,List.length_cons,(zip_data _ _ hl).2,hs.ax,hs.bx,hs.cu,
    List.length_tail,hs.du,BShape,List.cons_append,List.nil_append]
  rw [show D-1-C = D-C-1 by omega]

private theorem assemble_weight {p q : H} (h : q.u.length < p.u.length) :
    (assemble (p,q)).flatten.Perm (mass (p,q)) := by
  obtain ⟨a,x,u⟩ := p
  obtain ⟨b,y,v⟩ := q
  cases u with
  | nil => simp at h
  | cons i u =>
    have hu : v.length ≤ u.length := by simp at h; omega
    have hp := (zip_data u v hu).2.2
    have e : ((b :: y) ++ (zipLegs u v).flatten).Perm (u ++ ((b :: y) ++ v)) := by
      have k := ((List.perm_append_comm (l₁ := b :: y) (l₂ := u)).append_right v)
      exact (hp.append_left _).trans (by simpa [List.append_assoc] using k)
    simpa [assemble,mass,H.wt,List.append_assoc] using
      ((List.Perm.cons i e).append_left (a :: x))

private theorem assemble_valid {p q : H} (h : q.u.length < p.u.length) :
    valid straight (assemble (p,q)) = true ↔
      p.good ∧ q.good ∧ ltZip p.x (q.k :: q.x) = true ∧ leZip p.u (q.k :: q.u) = true := by
  obtain ⟨a,x,u⟩ := p
  obtain ⟨b,y,v⟩ := q
  cases u with
  | nil => simp at h
  | cons i u =>
    have hu : v.length ≤ u.length := by simp at h; omega
    have er : rows (assemble (⟨a,x,i::u⟩,⟨b,y,v⟩)) = true ↔
        Weak (a :: x) ∧ (i ≤ b ∧ Weak (b :: y)) ∧ leZip u v = true := by
      change (decide (Weak (a :: x)) &&
        (decide (Weak (i :: b :: y)) && rows (zipLegs u v))) = true ↔ _
      rw [zip_rows u v hu,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
        decide_eq_true_eq,weak_step]
    have ec : cols straight (assemble (⟨a,x,i::u⟩,⟨b,y,v⟩)) = true ↔
        (a < i ∧ ltZip x (b :: y) = true) ∧ (i :: u).Pairwise (· < ·) ∧
        (b :: v).Pairwise (· < ·) := by
      change cols straight ((a :: x) :: (i :: b :: y) :: zipLegs u v) = true ↔ _
      rw [cols,Bool.and_eq_true,zip_cols i b y u v hu]
      simp [offset,ltZip]
    rw [valid,Bool.and_eq_true,er,ec]
    simp only [H.good,strict_step a i u,leZip,Bool.and_eq_true,decide_eq_true_eq]
    grind

private theorem assemble_form {A B C D : Nat} (ha : 0 < A) (hb : 0 < B)
    (hcd : C < D) {g : Grid} (hs : g.map List.length = BShape A B C D) :
    ∃ p q, Size A B C D p q ∧ g = assemble (p,q) := by
  change g.map List.length = A :: (B+1) :: (twos C ++ ones (D-C-1)) at hs
  obtain ⟨r,t,rfl,hr,ht⟩ := List.map_eq_cons_iff.mp hs
  obtain ⟨s,t',rfl,hs,ht'⟩ := List.map_eq_cons_iff.mp ht
  obtain ⟨u,v,hu,hv,rfl⟩ := zip_form ht'
  cases r with
  | nil => simp at hr; omega
  | cons a x =>
    match s with
    | [] | [_] => simp at hs <;> omega
    | i :: b :: y =>
      have h₁ : y.length+1 = B := by simp at hs; omega
      have h₂ : (i :: u).length = D := by simp; omega
      exact ⟨⟨a,x,i :: u⟩,⟨b,y,v⟩,⟨hr,h₁,hv,h₂⟩,rfl⟩

private theorem pass_iff {A B C D : Nat} (hba : B < A) (hcd : C < D)
    {p q : H} (hs : Size A B C D p q) :
    (!isBad (p,q)) = true ↔
    ltZip p.x (q.k :: q.x) = true ∧ leZip p.u (q.k :: q.u) = true := by
  obtain ⟨hx,hy,hc,hd⟩ := hs
  have h : bad q p := Or.inl (Or.inl (by simp; omega))
  have e₁ : ¬(q.k :: q.x).length > p.x.length := by simp; omega
  have e₂ : ¬(q.k :: q.u).length > p.u.length := by simp; omega
  simp only [isBad,neither,h,and_true,Bool.not_eq_true',decide_eq_false_iff_not,
    bad,armBad,legBad,e₁,e₂,false_or]
  cases ltZip p.x (q.k :: q.x) <;> cases leZip p.u (q.k :: q.u) <;> simp

private theorem leg_lt {A B C D : Nat} {p q : H}
    (hs : Size A B C D p q) (hcd : C < D) : q.u.length < p.u.length := by
  rw [hs.cu,hs.du]
  exact hcd

theorem good_count {A B C D : Nat} (hb : 0 < B) (hba : B < A) (hcd : C < D) (w : Row) :
    ((allPairs A B C D w).filter (fun z => !isBad z)).length =
      coeff straight (BShape A B C D) w := by
  have ha : 0 < A := by omega
  have h := allPairs_spec (C:=C) (D:=D) ha hb w
  apply same_count (List.Pairwise.filter _ h.1) (fillings_spec _ _ _).1 assemble extract
  · rintro ⟨p,q⟩ hz
    obtain ⟨hm,hf⟩ := List.mem_filter.mp hz
    obtain ⟨hs,hp,hq,hw⟩ := (h.2 _).mp hm
    have hl := leg_lt hs hcd
    exact ⟨List.mem_filter.mpr ⟨((grids_spec _ _).2 _).mpr
      ⟨assemble_shape hs hcd,(assemble_weight hl).trans hw⟩,
      (assemble_valid hl).mpr ⟨hp,hq,(pass_iff hba hcd hs).mp hf⟩⟩,assemble_left hl⟩
  · intro g hg
    obtain ⟨hm,hv⟩ := List.mem_filter.mp hg
    obtain ⟨hs,hw⟩ := ((grids_spec _ _).2 _).mp hm
    obtain ⟨p,q,hs',rfl⟩ := assemble_form ha hb hcd hs
    have hl := leg_lt hs' hcd
    obtain ⟨hp,hq,ht⟩ := (assemble_valid hl).mp hv
    rw [assemble_left hl]
    exact ⟨List.mem_filter.mpr ⟨(h.2 _).mpr
      ⟨hs',hp,hq,(assemble_weight hl).symm.trans hw⟩,(pass_iff hba hcd hs').mpr ht⟩,rfl⟩

/-- Two-hook Giambelli formula in the original positive tableau semantics.
The case C = 0 is included and covers the two large parts of Tom §3. -/
theorem rank_two (A B C D : Nat) (hb : 1 ≤ B) (hba : B < A) (hcd : C < D) (w : Row) :
    hookDet A B C D w = (tomCoeff straight (BShape A B C D) w : Int) := by
  have h := (List.filter_append_perm isBad (allPairs A B C D w)).length_eq
  rw [List.length_append,bad_count hb hba hcd,good_count hb hba hcd] at h
  simp only [allPairs,List.length_map] at h
  rw [tom_eq_coeff,hookDet,blockCoeff,blockCoeff]
  omega

theorem english : GiambelliTwo := by
  intro A B C D h
  exact rank_two A B C D (Nat.le_trans (by decide) h.1) h.2.1 h.2.2.2

theorem six_families {α β : Row} {A B C D : Nat} (hp : BParams A B C D)
    (hα : Composition α) (hβ : Composition β) (m : BRows α β A B C D) :
    TomNear α β (BShape A B C D) :=
  Families.sufficient english hp hα hβ m

end Tom41.Giambelli
