import Tom41.DegreeCore

/-!
# A saturated colour class

When a colour occurs at least as many times as the size of the determinant,
pair its smallest available parameters first. The remaining two rectangles
have opposite colours on the two sides. Strict rearrangement within each
rectangle detects a surviving monomial, even if the two rectangles have
some equal hook indices.
-/
namespace Tom41.Degree
open Cut Descent Sumset Paths Witness

abbrev Edges := List (Nat × Nat)
abbrev rows (p : Edges) := p.map Prod.fst
abbrev cols (p : Edges) := p.map Prod.snd
def label (z : Nat × Nat) := z.1 + z.2 + 1
abbrev labels (p : Edges) := p.map label

theorem left_zip {u v : Row} (h : u.length = v.length) : rows (u.zip v) = u :=
  List.map_fst_zip (Nat.le_of_eq h)

theorem right_zip {u v : Row} (h : u.length = v.length) : cols (u.zip v) = v :=
  List.map_snd_zip (Nat.le_of_eq h.symm)

theorem labels_zip (u v : Row) : labels (u.zip v) = indices u v := by
  rw [labels,List.map_zip_eq_zipWith];rfl

theorem cut_mem {α : Type} {a : α} {l : List α} (h : a ∈ l) :
    ∃ t, l.Perm (a::t) := by
  obtain ⟨x,y,rfl⟩ := List.append_of_mem h
  exact ⟨_,List.perm_middle⟩

theorem sort_rows {p : Edges} {u : Row} (h : (rows p).Perm u) :
    ∃ q, p.Perm q ∧ rows q = u := by
  induction u generalizing p with
  | nil =>
    have he : p = [] := by simpa [rows] using h
    exact ⟨[],by rw [he],rfl⟩
  | cons a u ih =>
    obtain ⟨⟨x,y⟩,hm,hx⟩ := List.mem_map.mp (h.mem_iff.mpr (by simp : a ∈ a::u))
    change x = a at hx
    subst x
    obtain ⟨t,ht⟩ := cut_mem hm
    have hp : (rows t).Perm u := ((ht.map Prod.fst).symm.trans h).cons_inv
    obtain ⟨q,hq,he⟩ := ih hp
    exact ⟨(a,y)::q,ht.trans (.cons _ hq),by simp [rows] at *;exact he⟩

theorem cols_unique {u v w : Row} (hu : Inc u) (hv : u.length = v.length)
    (hw : u.length = w.length) (he : (u.zip v).Perm (u.zip w)) : v = w := by
  have hp (t : Row) (ht : u.length = t.length) :
      (u.zip t).Pairwise (fun x y => x.1 < y.1) := by
    have hh : Inc (rows (u.zip t)) := by rwa [left_zip ht]
    exact List.pairwise_map.mp hh
  have eq := he.eq_of_pairwise (fun a b _ _ h1 h2 => by omega) (hp v hv) (hp w hw)
  rw [← right_zip hv,← right_zip hw,eq]

def Forced (p : Edges) : Prop :=
  ∀ q, (rows q).Perm (rows p) → (cols q).Perm (cols p) → (labels q).Perm (labels p) → q.Perm p

theorem Forced.protected {p : Edges} {u v : Row} (h : Forced p) (hu : Inc u) (hv : Inc v)
    (h1 : (rows p).Perm u) (h2 : (cols p).Perm v) :
    ∃ t s, Protected u v t s ∧ (indices u t).Perm (labels p) := by
  obtain ⟨q,hq,he⟩ := sort_rows h1
  let t := cols q
  have hq' : q = u.zip t := List.zip_of_prod he rfl
  have hl : u.length = t.length := by rw [← he];simp [rows,t,cols]
  have ht : t.Perm v := (hq.symm.map Prod.snd).trans h2
  have hk := hq.symm.map label
  change (labels q).Perm (labels p) at hk
  rw [hq',labels_zip] at hk
  have hr : Rigid u t := by
    intro w hw hw'
    have hwv := hl.trans hw.length_eq.symm
    have hc : (u.zip w).Perm p := by
      apply h
      · rwa [left_zip hwv, List.perm_comm]
      · rw [right_zip hwv]
        exact hw.trans (ht.trans h2.symm)
      · rw [labels_zip]
        exact hw'.trans hk
    exact cols_unique hu hwv hl (hc.trans (hq.trans (List.Perm.of_eq hq')))
  obtain ⟨s,hs⟩ := protected_of_rigid hv ht hr
  exact ⟨t,s,hs,hk⟩

def sq (x : Nat) := x*x
def score (q : Edges) := ((labels q).map sq).sum

theorem score_perm {p q : Edges} (h : (labels p).Perm (labels q)) : score p = score q :=
  perm_sum (h.map sq)

theorem score_cons (x y : Nat) (q : Edges) :
    score ((x,y)::q) = sq (x+y+1) + score q := rfl

theorem score_join (p q : Edges) : score (p++q) = score p + score q := by
  simp [score,labels]

theorem cross_lt {a b x y : Nat} (ha : a < b) (hx : x < y) :
    sq (a+y+1) + sq (b+x+1) < sq (a+x+1)+sq (b+y+1) := by
  unfold sq
  have h1 := Nat.mul_pos (show 0 < b-a by omega) (show 0 < y-x by omega)
  have : (a+y+1)*(a+y+1)+(b+x+1)*(b+x+1)+2*((b-a)*(y-x)) =
      (a+x+1)*(a+x+1)+(b+y+1)*(b+y+1) := by
    have h2 : b = a+(b-a) := by omega
    have h3 : y = x+(y-x) := by omega
    generalize b-a = s at *
    generalize y-x = t at *
    rw [h2,h3]
    grind
  omega

/-- Swapping two crossed edges strictly increases the sum of squares.
This is the strict rearrangement step for each dense block. -/
theorem rearrange {u v : Row} {q : Edges} (hu : Inc u) (hv : Inc v)
    (hl : u.length = v.length) (hs : (rows q).Perm u) (ht : (cols q).Perm v) :
    score q ≤ score (u.zip v) ∧ (score q = score (u.zip v) → q.Perm (u.zip v)) := by
  induction u generalizing v q with
  | nil =>
    have he : q = [] := by simpa [rows] using hs
    subst q;simp
  | cons x u ih =>
    cases v with
    | nil => simp at hl
    | cons y v =>
      obtain ⟨hx,hu⟩ := List.pairwise_cons.mp hu
      obtain ⟨hy,hv⟩ := List.pairwise_cons.mp hv
      obtain ⟨⟨x',b⟩,he,hx'⟩ := List.mem_map.mp (hs.mem_iff.mpr (by simp : x ∈ x::u))
      change x' = x at hx'
      subst x'
      obtain ⟨q',hq⟩ := cut_mem he
      have hr : (rows q').Perm u := ((hq.map Prod.fst).symm.trans hs).cons_inv
      have hc : (b::cols q').Perm (y::v) := (hq.map Prod.snd).symm.trans ht
      have heq := score_perm (hq.map label)
      rw [heq,List.zip_cons_cons,score_cons,score_cons]
      by_cases hb : b = y
      · subst b
        obtain ⟨hle,heq'⟩ := ih hu hv (Nat.succ.inj hl) hr hc.cons_inv
        exact ⟨by omega,fun h => hq.trans (.cons _ (heq' (by omega)))⟩
      · have hm : y ∈ cols q' :=
          (List.mem_cons.mp (hc.mem_iff.mpr (by simp : y ∈ y::v))).resolve_left (Ne.symm hb)
        obtain ⟨⟨a,y'⟩,hm',hy'⟩ := List.mem_map.mp hm
        change y' = y at hy'
        subst y'
        obtain ⟨l,he'⟩ := cut_mem hm'
        have ha := hx a (hr.mem_iff.mp (List.mem_map.mpr ⟨_,hm',rfl⟩))
        have hb' := hy b ((List.mem_cons.mp (hc.mem_iff.mp (by simp : b ∈ b::cols q'))).resolve_left hb)
        have hru : (rows ((a,b)::l)).Perm u := (he'.symm.map Prod.fst).trans hr
        have hcv : (cols ((a,b)::l)).Perm v := by
          have h : (b::y::cols l).Perm (y::v) := (List.Perm.cons b (he'.symm.map Prod.snd)).trans hc
          exact ((List.Perm.swap b y _).trans h).cons_inv
        have hi := (ih hu hv (Nat.succ.inj hl) hru hcv).1
        rw [score_cons] at hi
        have ht' := score_perm (he'.map label)
        rw [ht',score_cons]
        have := cross_lt ha hb'
        exact ⟨by omega,by intro;omega⟩

theorem touch_iff {d : Nat} (hd : 0 < d) (a : Nat) (p : Edges) :
    Touched d a p ↔ offCount d (labels p) = cost d a (rows p) (cols p) := by
  have hzip : p = (rows p).zip (cols p) := List.zip_of_prod rfl rfl
  have hh := (cost_bound hd a (u:=rows p) (v:=cols p) (by simp [rows,cols])).2
  rw [← labels_zip,← hzip] at hh
  exact hh.symm

theorem touch_transfer {p q : Edges} {d a : Nat} (hd : 0 < d) (h : Touched d a p)
    (hr : (rows q).Perm (rows p)) (hc : (cols q).Perm (cols p))
    (he : (labels q).Perm (labels p)) : Touched d a q := by
  rw [touch_iff hd,offCount_perm _ he,cost_perm _ _ hr hc]
  exact (touch_iff hd _ _).mp h

theorem Forced.prepend {p : Edges} {d a x y : Nat} (hd : 0 < d)
    (h : Forced p) (ht : Touched d a p) (hx : row d x = a) (hy : col d y = a)
    (hu : ∀ i ∈ rows p, row d i = a → x < i)
    (hv : ∀ j ∈ cols p, col d j = a → y < j) :
    Forced ((x,y)::p) := by
  intro q hr hc he
  have hq : Touched d a q := by
    apply touch_transfer hd _ hr hc he
    intro e hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact Or.inl hx
    · exact ht _ hm
  obtain ⟨⟨i,j⟩,hm,hij⟩ := List.mem_map.mp
    (he.mem_iff.mpr (by simp [labels,label] : x+y+1 ∈ labels ((x,y)::p)))
  change i+j+1 = x+y+1 at hij
  have h1 : row d i = col d j := (grid_eq hd).mp
    (by rw [hij];exact (grid_eq hd).mpr (hx.trans hy.symm))
  have h2 : row d i = a ∨ col d j = a := hq _ hm
  have hi : x ≤ i := by
    rcases List.mem_cons.mp (hr.mem_iff.mp (List.mem_map.mpr ⟨_,hm,rfl⟩)) with h0|h0
    · exact Nat.le_of_eq h0.symm
    · exact Nat.le_of_lt (hu _ h0 (by omega))
  have hj : y ≤ j := by
    rcases List.mem_cons.mp (hc.mem_iff.mp (List.mem_map.mpr ⟨_,hm,rfl⟩)) with h0|h0
    · exact Nat.le_of_eq h0.symm
    · exact Nat.le_of_lt (hv _ h0 (by omega))
  have e1 : i = x := by omega
  have e2 : j = y := by omega
  subst i j
  obtain ⟨l,hl⟩ := cut_mem hm
  apply hl.trans
  exact .cons _ (h l ((hl.symm.map _).trans hr).cons_inv
    ((hl.symm.map _).trans hc).cons_inv ((hl.symm.map _).trans he).cons_inv)

structure Block (f : Nat → Nat) (a : Nat) (ordinary exceptional : Row) : Prop where
  ordered : Inc ordinary
  special : Inc exceptional
  same : ∀ i ∈ ordinary, f i = a
  diff : ∀ i ∈ exceptional, f i ≠ a

theorem Block.left {f : Nat → Nat} {a : Nat} {o e t : Row} (h : Block f a o e)
    (ht : t.Perm (o++e)) : (usual f a t).Perm o := by
  have ho : usual f a o = o := List.filter_eq_self.mpr (fun x hx => beq_iff_eq.mpr (h.same _ hx))
  have he : usual f a e = [] := List.filter_eq_nil_iff.mpr (fun x hx he => h.diff x hx (beq_iff_eq.mp he))
  have hh : (usual f a t).Perm (usual f a (o++e)) := ht.filter _
  have h0 : usual f a (o++e) = usual f a o ++ usual f a e := List.filter_append _ _
  rwa [h0,ho,he,List.append_nil] at hh

theorem Block.right {f : Nat → Nat} {a : Nat} {o e t : Row} (h : Block f a o e)
    (ht : t.Perm (o++e)) : (rare f a t).Perm e := by
  have ho : rare f a o = [] := List.filter_eq_nil_iff.mpr (fun x hx => by simp [h.same _ hx])
  have he : rare f a e = e := List.filter_eq_self.mpr (fun x hx => by simp [h.diff _ hx])
  have hh : (rare f a t).Perm (rare f a (o++e)) := ht.filter _
  have h0 : rare f a (o++e) = rare f a o ++ rare f a e := List.filter_append _ _
  rwa [h0,ho,he,List.nil_append] at hh

/-- The two exceptional blocks of a top-degree matching use disjoint
sets of parameters, whether or not their hook lengths overlap. -/
theorem forced_cross {d a : Nat} {u v e f : Row} (hd : 0 < d)
    (hu : Block (row d) a u e) (hv : Block (col d) a v f)
    (h1 : u.length = f.length) (h2 : e.length = v.length) :
    Forced (u.zip f ++ e.zip v) := by
  intro q hr hc he
  have hr' : (rows q).Perm (u++e) := by
    apply hr.trans
    apply List.Perm.of_eq
    change (u.zip f ++ e.zip v).map Prod.fst = _
    rw [List.map_append, List.map_fst_zip (Nat.le_of_eq h1), List.map_fst_zip (Nat.le_of_eq h2)]
  have hc' : (cols q).Perm (v++f) := by
    apply hc.trans
    apply List.Perm.trans _ List.perm_append_comm
    apply List.Perm.of_eq
    change (u.zip f ++ e.zip v).map Prod.snd = _
    rw [List.map_append, List.map_snd_zip (Nat.le_of_eq h1.symm), List.map_snd_zip (Nat.le_of_eq h2.symm)]
  let P := fun z : Nat × Nat => row d z.1 == a
  let A := q.filter P
  let B := q.filter (fun z => !P z)
  have hq : (A++B).Perm q := List.filter_append_perm P _
  have hA : (rows A).Perm u := by
    have hh := hu.left hr'
    rw [usual,rows,List.filter_map] at hh
    exact hh
  have hB : (rows B).Perm e := by
    have hh := hu.right hr'
    rw [rare,rows,List.filter_map] at hh
    exact hh
  have hall : ∀ x ∈ labels (u.zip f ++ e.zip v), ¬ d ∣ x := by
    intro x hx
    obtain ⟨⟨i,j⟩,hm,rfl⟩ := List.mem_map.mp hx
    change ¬ d ∣ i+j+1
    rw [grid_eq hd]
    rcases List.mem_append.mp hm with hm|hm
    · have hi : i ∈ rows (u.zip f) := List.mem_map.mpr ⟨_,hm,rfl⟩
      have hj : j ∈ cols (u.zip f) := List.mem_map.mpr ⟨_,hm,rfl⟩
      rw [left_zip h1] at hi
      rw [right_zip h1] at hj
      rw [hu.same i hi]
      exact Ne.symm (hv.diff _ hj)
    · have hi : i ∈ rows (e.zip v) := List.mem_map.mpr ⟨_,hm,rfl⟩
      have hj : j ∈ cols (e.zip v) := List.mem_map.mpr ⟨_,hm,rfl⟩
      rw [left_zip h2] at hi
      rw [right_zip h2] at hj
      rw [hv.same _ hj]
      exact hu.diff _ hi
  have hac : (cols A).Perm f := by
    have hh := hv.right hc'
    have hi : ∀ i ∈ A, col d i.2 ≠ a := by
      intro i hi
      obtain ⟨hm,hP⟩ := List.mem_filter.mp hi
      have hn := hall (label i) (he.mem_iff.mp (List.mem_map.mpr ⟨_,hm,rfl⟩))
      intro h
      exact hn ((grid_eq hd).mpr ((beq_iff_eq.mp hP).trans h.symm))
    have hlen : A.length = f.length := by simpa [rows,h1] using hA.length_eq
    have hsub : (cols A).Sublist (rare (col d) a (cols q)) := by
      have hl : rare (col d) a (cols A) = cols A := by
        apply List.filter_eq_self.mpr
        intro x hx
        obtain ⟨i,he,rfl⟩ := List.mem_map.mp hx
        simp [hi i he]
      rw [← hl]
      exact (List.filter_sublist.map Prod.snd).filter _
    have he := hsub.eq_of_length (by rw [hh.length_eq];simp [cols,hlen])
    exact (List.Perm.of_eq he).trans hh
  have hbc : (cols B).Perm v := by
    have hh := ((hq.map Prod.snd).trans hc').trans List.perm_append_comm
    simp only [List.map_append] at hh
    have heq := (hac.symm.append_right (cols B)).trans hh
    apply List.perm_iff_count.mpr
    intro x
    have := List.perm_iff_count.mp heq x
    simp at this
    exact this
  obtain ⟨ha,ha'⟩ := rearrange hu.ordered hv.special h1 hA hac
  obtain ⟨hb,hb'⟩ := rearrange hu.special hv.ordered h2 hB hbc
  have ht := score_perm ((hq.map label).trans he)
  rw [score_join,score_join] at ht
  exact hq.symm.trans ((ha' (by omega)).append (hb' (by omega)))


theorem separated {d x y : Nat} (_hd : 0 < d) (hlt : x < y) (he : x%d = y%d) :
    d ≤ y := by
  apply Nat.le_of_not_lt
  intro h
  rw [Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (by omega)] at he
  omega

theorem block_tail {a x : Nat} {f : Nat → Nat} {u e : Row} (h : Block f a (x::u) e) :
    Block f a u e :=
  ⟨(List.pairwise_cons.mp h.ordered).2,h.special,
    fun i hi => h.same i (List.mem_cons_of_mem _ hi),h.diff⟩

theorem below_block {a x : Nat} {f : Nat → Nat} {u e w : Row}
    (h : Block f a (x::u) e) (hw : w.Perm (u++e)) :
    ∀ i ∈ w, f i = a → x < i := by
  intro i hi hia
  rcases List.mem_append.mp (hw.mem_iff.mp hi) with hm|hm
  · exact (List.pairwise_cons.mp h.ordered).1 i hm
  · exact False.elim (h.diff i hm hia)

def Large (d : Nat) (l : Row) := ∀ x ∈ l, ¬d ∣ x → d ≤ x

theorem matching {d a k : Nat} {u v e f : Row} (hd : 0 < d)
    (hu : Block (row d) a u e) (hv : Block (col d) a v f)
    (h1 : u.length = k+f.length) (h2 : v.length = k+e.length) :
    ∃ p, Forced p ∧ (rows p).Perm (u++e) ∧ (cols p).Perm (v++f) ∧ Touched d a p ∧
      ((0 < k ∨ ((∀ i ∈ u, d ≤ i) ∧ (∀ j ∈ v, d ≤ j))) → Large d (labels p)) := by
  induction k generalizing u v with
  | zero =>
    rw [Nat.zero_add] at h1 h2
    let p := u.zip f ++ e.zip v
    have hh : ∀ z ∈ p, z.1 ∈ u ∨ z.2 ∈ v := by
      intro z hz
      rcases List.mem_append.mp hz with hm|hm
      · have he : z.1 ∈ rows (u.zip f) := List.mem_map.mpr ⟨_,hm,rfl⟩
        rw [left_zip h1] at he
        exact Or.inl he
      · have he : z.2 ∈ cols (e.zip v) := List.mem_map.mpr ⟨_,hm,rfl⟩
        rw [right_zip h2.symm] at he
        exact Or.inr he
    refine ⟨p,forced_cross hd hu hv h1 h2.symm,?_,?_,?_,?_⟩
    · simp only [p,rows,List.map_append,List.map_fst_zip (Nat.le_of_eq h1),
        List.map_fst_zip (Nat.le_of_eq h2.symm),List.Perm.refl]
    · simp only [p,cols,List.map_append,List.map_snd_zip (Nat.le_of_eq h1.symm),
        List.map_snd_zip (Nat.le_of_eq h2)]
      exact List.perm_append_comm
    · intro z hz
      exact (hh _ hz).imp (hu.same _) (hv.same _)
    · intro hp x hx _
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
      obtain ⟨h3,h4⟩ := hp.resolve_left (Nat.lt_irrefl _)
      unfold label
      rcases hh _ hz with hm|hm
      · have := h3 _ hm;omega
      · have := h4 _ hm;omega
  | succ k ih =>
    match u,v with
    | [],_ => simp at h1;omega
    | _,[] => simp at h2;omega
    | x::u,y::v =>
      simp only [List.length_cons] at h1 h2
      have hx := hu.same x (by simp)
      have hy := hv.same y (by simp)
      obtain ⟨p,hp,hr,hc,ht,hbig⟩ := ih (block_tail hu) (block_tail hv) (by omega) (by omega)
      have hf := hp.prepend hd ht hx hy (below_block hu hr) (below_block hv hc)
      refine ⟨(x,y)::p,hf,.cons x hr,.cons y hc,?_,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hm
        · exact Or.inl hx
        · exact ht _ hm
      · intro _ i hi hn
        rcases List.mem_cons.mp hi with he|hm
        · exact False.elim (hn (by rw [he];exact (grid_eq hd).mpr (hx.trans hy.symm)))
        · apply hbig _ i hm hn
          right
          constructor
          · intro z hz
            have he := hu.same z (List.mem_cons_of_mem _ hz)
            exact separated hd ((List.pairwise_cons.mp hu.ordered).1 _ hz) (hx.trans he.symm)
          · intro z hz
            have he := hv.same z (List.mem_cons_of_mem _ hz)
            apply separated hd ((List.pairwise_cons.mp hv.ordered).1 _ hz)
            unfold col at hy he
            have := Nat.mod_lt z hd
            have := Nat.mod_lt y hd
            omega

theorem block_of_filter {u : Row} (hu : Inc u) (f : Nat → Nat) (a : Nat) :
    Block f a (usual f a u) (rare f a u) := by
  refine ⟨hu.filter _,hu.filter _,?_,?_⟩
  · intro i hi
    exact beq_iff_eq.mp (List.mem_filter.mp hi).2
  · intro i hi
    exact bne_iff_ne.mp (List.mem_filter.mp hi).2

theorem large_count {d : Nat} {l : Row} (h : Large d l) :
    largeOffCount d l = offCount d l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have ht := ih (fun i hi => h i (List.mem_cons_of_mem x hi))
    rw [off_cons,← ht]
    by_cases hx : d ∣ x
    · simp [largeOffCount,hx]
    · have := h x (by simp) hx
      simp [largeOffCount,hx,this]

/-- With at least n occurrences of one colour, the exact degree is
the number of exceptions. With more than n, the same degree is reached
using only off-grid variables of index at least d. -/
theorem saturated {d a : Nat} {u v : Row} (hd : 0 < d) (hu : Inc u) (hv : Inc v)
    (hl : u.length = v.length) (hcost : cost d a u v ≤ u.length) :
    ∃ p s, Protected u v p s ∧ offCount d (indices u p) = cost d a u v ∧
      (cost d a u v < u.length → largeOffCount d (indices u p) = cost d a u v) := by
  have hr := usual_rare (row d) a u
  have hc := usual_rare (col d) a v
  have h1 := hr.length_eq
  have h2 := hc.length_eq
  rw [List.length_append] at h1 h2
  let k := u.length - cost d a u v
  obtain ⟨p,hf,hp,hp',ht,hbig⟩ := matching (k:=k) hd
    (block_of_filter hu (row d) a) (block_of_filter hv (col d) a)
    (by unfold k cost; unfold cost at hcost;omega)
    (by unfold k cost; unfold cost at hcost;omega)
  have hr' := hp.trans hr
  have hc' := hp'.trans hc
  obtain ⟨t,s,ht',he⟩ := hf.protected hu hv hr' hc'
  have ho : offCount d (labels p) = cost d a u v := by
    rw [(touch_iff hd _ p).mp ht,cost_perm _ _ hr' hc']
  refine ⟨t,s,ht',(offCount_perm d he).trans ho,?_⟩
  intro h
  rw [large_perm d he,large_count (hbig (Or.inl (by unfold k;omega))),ho]

end Tom41.Degree
