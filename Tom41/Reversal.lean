import Tom41.Pairs

/-!
# The ribbon product and reversal for arbitrary row lengths

This gives a direct tableau proof of the product in §2 of the English
paper. Relax the single comparison between two blocks of rows. If that
comparison fails, read the lower boundary row before the upper one to
form a single weakly increasing row. The two outer comparisons survive.
Swapping the two independent blocks and inducting on the number of rows
then proves reversal without any bound on weight or alphabet.
-/

namespace Tom41.Tableaux
open Diagram

abbrev Blocks := Grid × Grid

private def separate (n : Nat) (t : Grid) : Blocks := (t.take n, t.drop n)
private def concatenate (z : Blocks) : Grid := z.1 ++ z.2

private theorem separate_cat {u v : Grid} {s : Row} (hu : u.map List.length = s) :
    separate s.length (u ++ v) = (u,v) := by
  have he : s.length = u.length := by rw [← hu, List.length_map]
  simp only [separate,he,List.take_left,List.drop_left]

/-- Each possible pair of fillings is listed once at total weight w.
The comparison at the boundary of the two fillings is omitted. -/
def blockFillings (s t w : Row) : List Blocks :=
  ((grids (s ++ t) w).map (separate s.length)).filter fun z =>
    valid ribbon z.1 && valid ribbon z.2

theorem block_nodup (s t w : Row) : (blockFillings s t w).Nodup := by
  apply List.Pairwise.filter
  apply mapped_nodup (g := concatenate) (grids_spec _ _).1
  intro x _
  exact List.take_append_drop _ _

theorem block_mem {s t w : Row} {u v : Grid} :
    (u,v) ∈ blockFillings s t w ↔
    u.map List.length = s ∧ v.map List.length = t ∧ (u.flatten ++ v.flatten).Perm w ∧
    valid ribbon u = true ∧ valid ribbon v = true := by
  simp only [blockFillings,List.mem_filter,List.mem_map,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨x,hg,he⟩,h⟩
    obtain ⟨hs,hp⟩ := ((grids_spec _ _).2 _).mp hg
    obtain ⟨p,q,rfl,hp',hq⟩ := List.map_eq_append_iff.mp hs
    rw [separate_cat hp'] at he
    cases he
    exact ⟨hp',hq,by simpa only [List.flatten_append] using hp,h⟩
  · rintro ⟨hu,hv,hp,h⟩
    refine ⟨⟨u ++ v, ((grids_spec _ _).2 _).mpr ?_,separate_cat hu⟩,h⟩
    exact ⟨by rw [List.map_append,hu,hv], by rw [List.flatten_append]; exact hp⟩

/-- Coefficient of the product of two ribbon series. -/
def blockCoeff (s t w : Row) : Nat := (blockFillings s t w).length

theorem block_swap (s t w : Row) : blockCoeff s t w = blockCoeff t s w := by
  apply same_count (block_nodup _ _ _) (block_nodup _ _ _) Prod.swap Prod.swap
  all_goals
    rintro ⟨u,v⟩ h
    obtain ⟨hu,hv,hp,vu,vv⟩ := block_mem.mp h
    exact ⟨block_mem.mpr ⟨hv,hu,List.perm_append_comm.trans hp,vv,vu⟩,rfl⟩

private theorem filling_mem {s w : Row} {u : Grid} :
    u ∈ fillings ribbon s w ↔
    (u.map List.length = s ∧ u.flatten.Perm w) ∧ valid ribbon u = true := by
  rw [fillings, List.mem_filter, (grids_spec s w).2]

private theorem fibre_length (s t w z : Row) (u : Grid)
    (hu : u.map List.length = s) (vu : valid ribbon u = true)
    (h : (u.flatten ++ z).Perm w) :
    ((blockFillings s t w).filter (fun uv => uv.1 == u)).length = coeff ribbon t z := by
  apply same_count (List.Pairwise.filter _ (block_nodup _ _ _))
    (fillings_spec _ _ _).1 Prod.snd (fun v => (u,v))
  · rintro ⟨x,v⟩ hf
    obtain ⟨hm,he⟩ := List.mem_filter.mp hf
    have : x = u := eq_of_beq he
    subst x
    obtain ⟨_,hv,hp,_,vv⟩ := block_mem.mp hm
    exact ⟨filling_mem.mpr ⟨⟨hv,(List.perm_append_left_iff _).mp (hp.trans h.symm)⟩,vv⟩,rfl⟩
  · intro v hv
    obtain ⟨⟨hs,hp⟩,vv⟩ := filling_mem.mp hv
    exact ⟨List.mem_filter.mpr ⟨block_mem.mpr
      ⟨hu,hs,(hp.append_left _).trans h,vu,vv⟩, by simp⟩,rfl⟩

/-- Equal coefficient functions are interchangeable in the second block.
The fibre above a fixed first tableau is a single coefficient. -/
theorem block_congr_right (s t t' w : Row)
    (he : ∀ z, coeff ribbon t z = coeff ribbon t' z) :
    blockCoeff s t w = blockCoeff s t' w := by
  have p : ((blockFillings s t w).map Prod.fst).Perm
      ((blockFillings s t' w).map Prod.fst) := by
    apply List.perm_iff_count.mpr
    intro u
    simp only [List.count_eq_countP,List.countP_map]
    simp only [List.countP_eq_length_filter,Function.comp_def]
    by_cases h : ∃ z, u.map List.length = s ∧ valid ribbon u = true ∧
        (u.flatten ++ z).Perm w
    · obtain ⟨z,hu,vu,hp⟩ := h
      rw [fibre_length s t w z u hu vu hp, fibre_length s t' w z u hu vu hp, he]
    · have empty (r : Row) :
          (blockFillings s r w).filter (fun uv => uv.1 == u) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        rintro ⟨x,v⟩ hf
        obtain ⟨hm,heq⟩ := List.mem_filter.mp hf
        have : x = u := eq_of_beq heq
        subst x
        obtain ⟨hu,_,hp,vu,_⟩ := block_mem.mp hm
        exact h ⟨v.flatten,hu,vu,hp⟩
      rw [empty t,empty t']
  simpa only [blockCoeff,List.length_map] using p.length_eq

/-! ## The boundary comparison -/

private theorem cols_split (u v : Grid) (x : Row) :
    cols ribbon (u ++ x :: v) = (cols ribbon (u ++ [x]) && cols ribbon (x :: v)) := by
  induction u with
  | nil => rfl
  | cons r u ih =>
    cases u with
    | nil => simp [cols]
    | cons p u =>
      simp only [List.cons_append,cols] at ih ⊢
      rw [ih, Bool.and_assoc]

private theorem cols_upper (u : Grid) (x y : Row) (hx : 0 < x.length) :
    cols ribbon (u ++ [y ++ x]) = cols ribbon (u ++ [x]) := by
  have e : (y ++ x).drop (offset ribbon (y ++ x)) = x.drop (offset ribbon x) := by
    simp only [offset]
    rw [List.length_append, show y.length + x.length - 1 = y.length + (x.length-1) by omega,
      ← List.drop_drop, List.drop_left]
  induction u with
  | nil => rfl
  | cons z u ih =>
    cases u with
    | nil => simp [cols, e]
    | cons p u =>
      simp only [List.cons_append,cols] at ih ⊢
      rw [ih]

private theorem cols_lower (v : Grid) (x y : Row) (hy : 0 < y.length) :
    cols ribbon ((y ++ x) :: v) = cols ribbon (y :: v) := by
  cases v with
  | nil => rfl
  | cons r v =>
    have e : (r.drop (offset ribbon r)).length ≤ 1 := by simp [offset]; omega
    cases y with
    | nil => simp at hy
    | cons b y =>
      simp only [cols,List.cons_append]
      generalize r.drop (offset ribbon r) = z at e ⊢
      match z with
      | [] | [_] => simp [ltZip]
      | _ :: _ :: _ => simp at e

private theorem valid_join (u v : Grid) (x y : Row) :
    valid ribbon ((u ++ [x]) ++ y :: v) = true ↔
    valid ribbon (u ++ [x]) = true ∧ valid ribbon (y :: v) = true ∧
    passes ribbon (x,y) = true := by
  rw [List.append_assoc, List.singleton_append]
  simp only [valid, Bool.and_eq_true, rows, List.all_append, List.all_cons, List.all_nil,
    cols_split u (y :: v) x, cols, passes]
  grind

private theorem valid_merge (u v : Grid) (x y : Row)
    (hx : 0 < x.length) (hy : 0 < y.length) :
    valid ribbon (u ++ (y ++ x) :: v) = true ↔
    valid ribbon (u ++ [x]) = true ∧ valid ribbon (y :: v) = true ∧
    passes ribbon (x,y) = false := by
  have h : Weak (y ++ x) ↔ Weak x ∧ Weak y ∧ passes ribbon (x,y) = false := by
    constructor
    · intro hs
      obtain ⟨h₁,h₂,_⟩ := List.pairwise_append.mp hs
      exact ⟨h₂,h₁,(ribbon_failed h₂ h₁ hx hy).mpr hs⟩
    · rintro ⟨h₁,h₂,h₃⟩
      exact (ribbon_failed h₁ h₂ hx hy).mp h₃
  unfold Weak at h
  rw [valid,cols_split u v _,cols_upper u x y hx,cols_lower v x y hy]
  simp only [valid, Bool.and_eq_true, rows, List.all_append, List.all_cons, List.all_nil,
    decide_eq_true_eq,h]
  grind

private theorem last_boundary {u : Grid} {s : Row} {a : Nat}
    (hu : u.map List.length = s ++ [a]) :
    ∃ p x, u = p ++ [x] ∧ p.map List.length = s ∧ x.length = a := by
  obtain ⟨p,r,rfl,hp,hr⟩ := List.map_eq_append_iff.mp hu
  obtain ⟨x,rfl,hx⟩ := List.map_eq_singleton_iff.mp hr
  exact ⟨p,x,rfl,hp,hx⟩

private def fits (z : Blocks) := valid ribbon (concatenate z)

private theorem good_count (s t w : Row) (a b : Nat) :
    ((blockFillings (s ++ [a]) (b :: t) w).filter fits).length =
      coeff ribbon ((s ++ [a]) ++ b :: t) w := by
  apply same_count (List.Pairwise.filter _ (block_nodup _ _ _))
    (fillings_spec _ _ _).1 concatenate (separate (s ++ [a]).length)
  · rintro ⟨u,v⟩ h
    obtain ⟨hm,hf⟩ := List.mem_filter.mp h
    obtain ⟨hu,hv,hp,_⟩ := block_mem.mp hm
    exact ⟨filling_mem.mpr ⟨⟨by simp [concatenate,hu,hv],
      by simpa only [concatenate,List.flatten_append] using hp⟩,hf⟩,separate_cat hu⟩
  · intro z hz
    obtain ⟨⟨hs,hp⟩,hv⟩ := filling_mem.mp hz
    obtain ⟨u,v,rfl,hu,hv'⟩ := List.map_eq_append_iff.mp hs
    rw [separate_cat hu]
    refine ⟨List.mem_filter.mpr ⟨block_mem.mpr ⟨hu,hv',?_,?_⟩,hv⟩,rfl⟩
    · simpa only [List.flatten_append] using hp
    · obtain ⟨p,x,rfl,_,_⟩ := last_boundary hu
      obtain ⟨y,q,rfl,_,_⟩ := List.map_eq_cons_iff.mp hv'
      have h := (valid_join p q x y).mp hv
      exact ⟨h.1,h.2.1⟩

private def glue (z : Blocks) : Grid :=
  z.1.dropLast ++ ((z.2.headD [] ++ z.1.getLast?.getD []) :: z.2.tail)

private def unglue (n b : Nat) (z : Grid) : Blocks :=
  let yz := (z.drop n).headD []
  (z.take n ++ [yz.drop b], yz.take b :: (z.drop n).tail)

private theorem glue_eq (u v : Grid) (x y : Row) :
    glue (u ++ [x], y :: v) = u ++ (y ++ x) :: v := by
  simp [glue]

private theorem unglue_eq (u v : Grid) (z : Row) (b : Nat) :
    unglue u.length b (u ++ z :: v) = (u ++ [z.drop b], z.take b :: v) := by
  simp [unglue]

private theorem merge_weight (u v : Grid) (x y : Row) :
    (u ++ (y ++ x) :: v).flatten.Perm ((u ++ [x]).flatten ++ (y :: v).flatten) := by
  have h := ((List.perm_append_comm (l₁ := y) (l₂ := x)).append_right v.flatten).append_left
    u.flatten
  simpa [List.append_assoc] using h

private theorem bad_count {a b : Nat} (ha : 0 < a) (hb : 0 < b) (s t w : Row) :
    ((blockFillings (s ++ [a]) (b :: t) w).filter (fun z => !fits z)).length =
      coeff ribbon (s ++ (a+b) :: t) w := by
  apply same_count (List.Pairwise.filter _ (block_nodup _ _ _))
    (fillings_spec _ _ _).1 glue (unglue s.length b)
  · rintro ⟨u,v⟩ h
    obtain ⟨hm,hf⟩ := List.mem_filter.mp h
    obtain ⟨hu,hv,hw,vu,vv⟩ := block_mem.mp hm
    obtain ⟨p,x,rfl,hp,hx⟩ := last_boundary hu
    obtain ⟨y,q,rfl,hy,hq⟩ := List.map_eq_cons_iff.mp hv
    have hlen : s.length = p.length := by rw [← hp,List.length_map]
    have failed : passes ribbon (x,y) = false := by
      cases e : passes ribbon (x,y) with
      | false => rfl
      | true =>
        have he := (valid_join p q x y).mpr ⟨vu,vv,e⟩
        change (!valid ribbon ((p ++ [x]) ++ y :: q)) = true at hf
        rw [he] at hf
        contradiction
    rw [glue_eq]
    refine ⟨filling_mem.mpr ⟨⟨?_,(merge_weight p q x y).trans hw⟩,?_⟩,?_⟩
    · simp [hp,hq,hx,hy,Nat.add_comm]
    · exact (valid_merge p q x y (by omega) (by omega)).mpr ⟨vu,vv,failed⟩
    · rw [hlen, unglue_eq, ← hy, List.drop_left, List.take_left]
  · intro z hz
    obtain ⟨⟨hs,hw⟩,hz'⟩ := filling_mem.mp hz
    obtain ⟨p,r,rfl,hp,hr⟩ := List.map_eq_append_iff.mp hs
    obtain ⟨l,q,rfl,hl,hq⟩ := List.map_eq_cons_iff.mp hr
    have hlen : s.length = p.length := by rw [← hp,List.length_map]
    let x := l.drop b
    let y := l.take b
    have hx : x.length = a := by simp [x,hl]
    have hy : y.length = b := by simp [y,hl]
    have e : y ++ x = l := List.take_append_drop _ _
    have hm := (valid_merge p q x y (by omega) (by omega)).mp (by rw [e]; exact hz')
    rw [hlen, unglue_eq]
    change (p ++ [x],y :: q) ∈ _ ∧ glue (p ++ [x],y :: q) = _
    refine ⟨List.mem_filter.mpr ⟨block_mem.mpr ⟨?_,?_,?_,hm.1,hm.2.1⟩,?_⟩,?_⟩
    · simp [hp,hx]
    · simp [hy,hq]
    · exact (merge_weight p q x y).symm.trans (by rw [e]; exact hw)
    · have bad : valid ribbon ((p ++ [x]) ++ y :: q) ≠ true := by
        intro h
        have hh := ((valid_join p q x y).mp h).2.2
        rw [hm.2.2] at hh
        contradiction
      simpa [fits,concatenate] using bad
    · rw [glue_eq,e]

/-- The general ribbon product, with positive parts a,b at the junction.
No restrictions are placed on the remaining parts of either shape. -/
theorem ribbon_product {a b : Nat} (ha : 0 < a) (hb : 0 < b) (s t w : Row) :
    blockCoeff (s ++ [a]) (b :: t) w =
      coeff ribbon ((s ++ [a]) ++ b :: t) w + coeff ribbon (s ++ (a+b) :: t) w := by
  have h := (List.filter_append_perm fits (blockFillings (s ++ [a]) (b :: t) w)).length_eq
  rw [List.length_append,good_count,bad_count ha hb] at h
  exact h.symm

/-- Reversal leaves every coefficient unchanged. The induction uses the
same relaxed product at either end, so the contribution from the merged
row cancels. The empty list is included for convenience. -/
theorem coeff_reverse (s : Row) (hs : ∀ x ∈ s, 0 < x) (w : Row) :
    coeff ribbon s.reverse w = coeff ribbon s w := by
  match s with
  | [] => rfl
  | [_] => rfl
  | a :: b :: t =>
    have ha := hs a (by simp)
    have hb := hs b (by simp)
    have ht : ∀ x ∈ t, 0 < x := fun x hx => hs x (by simp [hx])
    have ht' : ∀ x ∈ b :: t, 0 < x := fun x hx => hs x (List.mem_cons_of_mem _ hx)
    have hm : ∀ x ∈ (a+b) :: t, 0 < x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · omega
      · exact ht x h
    have ih₁ := coeff_reverse (b :: t) ht'
    have ih₂ := coeff_reverse ((a+b) :: t) hm w
    have e := block_congr_right [a] (b :: t).reverse (b :: t) w ih₁
    rw [block_swap, List.reverse_cons] at e
    have left := ribbon_product hb ha t.reverse [] w
    have right := ribbon_product ha hb [] t w
    change blockCoeff [a] (b :: t) w =
      coeff ribbon (a :: b :: t) w + coeff ribbon ((a+b) :: t) w at right
    rw [left,right,Nat.add_comm b a] at e
    rw [List.reverse_cons] at ih₂
    rw [ih₂] at e
    rw [List.reverse_cons,List.reverse_cons]
    exact Nat.add_right_cancel e
termination_by s.length
decreasing_by all_goals simp

theorem tomCoeff_reverse (s : Row) (hs : ∀ x ∈ s, 0 < x) (w : Row) :
    tomCoeff ribbon s.reverse w = tomCoeff ribbon s w := by
  rw [tom_eq_coeff, tom_eq_coeff, coeff_reverse s hs]

/-- α and β may be reversed independently while the sign is fixed. -/
theorem near_reversals {α β ν α' β' : Row} (hα : ∀ x ∈ α, 0 < x) (hβ : ∀ x ∈ β, 0 < x)
    (ea : α' = α ∨ α' = α.reverse) (eb : β' = β ∨ β' = β.reverse) :
    Near α' β' ν ↔ Near α β ν := by
  have ha (w : Row) : coeff ribbon α' w = coeff ribbon α w := by
    rcases ea with rfl | rfl
    · rfl
    · exact coeff_reverse α hα w
  have hb (w : Row) : coeff ribbon β' w = coeff ribbon β w := by
    rcases eb with rfl | rfl
    · rfl
    · exact coeff_reverse β hβ w
  simp only [Near,ha,hb]

/-! ## Identification with the Cauchy product

The splitting sum ranges over weakly increasing representatives of
factor monomials, not over subsets of labelled copies of a letter.
Thus a factorization of a monomial occurs exactly once.
-/

theorem count_by {X Y : Type} [BEq Y] [LawfulBEq Y]
    (xs : List X) (ys : List Y) (f : X → Y)
    (hd : ys.Nodup) (hc : ∀ x ∈ xs, f x ∈ ys) :
    xs.length = (ys.map fun y => (xs.filter (fun x => f x == y)).length).sum := by
  induction ys generalizing xs with
  | nil =>
    have h : xs = [] := List.eq_nil_iff_forall_not_mem.mpr (fun x hx => by
      have := hc x hx
      contradiction)
    simp [h]
  | cons b ys ih =>
    obtain ⟨hb,ht⟩ := List.nodup_cons.mp hd
    let rest := xs.filter (fun x => !(f x == b))
    have cover : ∀ x ∈ rest, f x ∈ ys := by
      intro x hx
      obtain ⟨hm,he⟩ := List.mem_filter.mp hx
      rcases List.mem_cons.mp (hc x hm) with h | h
      · simp [h] at he
      · exact h
    have e : (ys.map fun y => (rest.filter (fun x => f x == y)).length) =
        (ys.map fun y => (xs.filter (fun x => f x == y)).length) := by
      apply List.map_congr_left
      intro y hy
      have hne : y ≠ b := by rintro rfl; contradiction
      unfold rest
      rw [List.filter_filter]
      apply congrArg List.length
      apply List.filter_congr
      intro x _
      by_cases h : f x = y
      · simp [h,hne]
      · simp [h]
    have el := ih rest ht cover
    rw [e] at el
    have ep := (List.filter_append_perm (fun x => f x == b) xs).length_eq
    rw [List.length_append] at ep
    rw [List.map_cons,List.sum_cons,← el]
    exact ep.symm

def ordered (w : Row) : Row := w.mergeSort (fun a b => decide (a ≤ b))

theorem ordered_weak (w : Row) : Weak (ordered w) := by
  have h := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (by simp; omega) (by simp; omega) w
  simpa only [Weak,ordered,decide_eq_true_eq] using h

theorem ordered_perm (w : Row) : (ordered w).Perm w := List.mergeSort_perm _ _

theorem ordered_eq {w z : Row} (hz : Weak z) : ordered w = z ↔ w.Perm z := by
  constructor
  · rintro rfl
    exact (ordered_perm _).symm
  · intro p
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm)
      (ordered_weak w) hz ((ordered_perm w).trans p)

private def splitWeight (z : Blocks) : Pair := (ordered z.1.flatten,ordered z.2.flatten)

private theorem split_mem {s t w : Row} {z : Blocks} (h : z ∈ blockFillings s t w) :
    splitWeight z ∈ pairs s.sum t.sum w := by
  obtain ⟨u,v⟩ := z
  obtain ⟨hu,hv,hp,_⟩ := block_mem.mp h
  apply ((pairs_spec _ _ _).2 _).mpr
  refine ⟨?_,?_,?_,ordered_weak _,ordered_weak _⟩
  · change (ordered u.flatten).length = _
    rw [(ordered_perm _).length_eq,List.length_flatten,hu]
  · change (ordered v.flatten).length = _
    rw [(ordered_perm _).length_eq,List.length_flatten,hv]
  · exact ((ordered_perm _).append (ordered_perm _)).trans hp

private theorem weight_mem {s t w x y : Row} (hxy : GoodPair s.sum t.sum w (x,y))
    {u v : Grid} :
    (u,v) ∈ (blockFillings s t w).filter (fun z => splitWeight z == (x,y)) ↔
    u ∈ fillings ribbon s x ∧ v ∈ fillings ribbon t y := by
  obtain ⟨_,_,hp,hx,hy⟩ := hxy
  change Weak x at hx
  change Weak y at hy
  simp only [List.mem_filter,block_mem,beq_iff_eq,splitWeight,Prod.mk.injEq,
    ordered_eq hx,ordered_eq hy,filling_mem]
  constructor
  · rintro ⟨⟨hu,hv,_,vu,vv⟩,px,py⟩
    exact ⟨⟨⟨hu,px⟩,vu⟩,⟨hv,py⟩,vv⟩
  · rintro ⟨⟨⟨hu,px⟩,vu⟩,⟨⟨hv,py⟩,vv⟩⟩
    exact ⟨⟨hu,hv,(px.append py).trans hp,vu,vv⟩,px,py⟩

private theorem weight_length {s t w x y : Row} (hxy : GoodPair s.sum t.sum w (x,y)) :
    ((blockFillings s t w).filter (fun z => splitWeight z == (x,y))).length =
      coeff ribbon s x * coeff ribbon t y := by
  let zs := (blockFillings s t w).filter (fun z => splitWeight z == (x,y))
  have cover : ∀ z ∈ zs, z.1 ∈ fillings ribbon s x := by
    rintro ⟨u,v⟩ hm
    exact ((weight_mem hxy).mp hm).1
  have e := count_by zs (fillings ribbon s x) Prod.fst (fillings_spec _ _ _).1 cover
  have hmap : ((fillings ribbon s x).map fun u => (zs.filter (fun z => z.1 == u)).length) =
      (fillings ribbon s x).map (fun _ => coeff ribbon t y) := by
    apply List.map_congr_left
    intro u hu
    apply same_count (List.Pairwise.filter _ (List.Pairwise.filter _ (block_nodup _ _ _)))
      (fillings_spec _ _ _).1 Prod.snd (fun v => (u,v))
    · rintro ⟨p,q⟩ h
      obtain ⟨hm,he⟩ := List.mem_filter.mp h
      have : p = u := eq_of_beq he
      subst p
      exact ⟨((weight_mem hxy).mp hm).2,rfl⟩
    · intro v hv
      exact ⟨List.mem_filter.mpr ⟨(weight_mem hxy).mpr ⟨hu,hv⟩,by simp⟩,rfl⟩
  rw [hmap,List.map_const',List.sum_replicate_nat] at e
  exact e

/-- The relaxed count is the ordinary convolution of coefficients over
all pairs of monomials of the required degrees whose product is w. -/
theorem blockCoeff_eq_sum (s t w : Row) :
    blockCoeff s t w =
      ((pairs s.sum t.sum w).map fun xy =>
        coeff ribbon s xy.1 * coeff ribbon t xy.2).sum := by
  rw [blockCoeff, count_by _ _ splitWeight (pairs_spec s.sum t.sum w).1
    (fun _ h => split_mem h)]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨x,y⟩ h
  exact weight_length (((pairs_spec _ _ _).2 _).mp h)

/-- Ribbon product in the original tableau semantics, coefficient by
coefficient. Both sides use Tom's positive-integer alphabet. -/
theorem tom_ribbon_product {a b : Nat} (ha : 0 < a) (hb : 0 < b) (s t w : Row) :
    ((pairs (s ++ [a]).sum (b :: t).sum w).map fun xy =>
        tomCoeff ribbon (s ++ [a]) xy.1 * tomCoeff ribbon (b :: t) xy.2).sum =
    tomCoeff ribbon ((s ++ [a]) ++ b :: t) w + tomCoeff ribbon (s ++ (a+b) :: t) w := by
  simp only [tom_eq_coeff]
  rw [← blockCoeff_eq_sum,ribbon_product ha hb]

/-- The same independent reversal rule on signed differences of series
defined directly by Tom's semistandard tableaux. -/
theorem tomNear_reversals {α β ν α' β' : Row} (hα : ∀ x ∈ α, 0 < x) (hβ : ∀ x ∈ β, 0 < x)
    (ea : α' = α ∨ α' = α.reverse) (eb : β' = β ∨ β' = β.reverse) :
    TomNear α' β' ν ↔ TomNear α β ν := by
  rw [near_iff,near_iff]
  exact near_reversals hα hβ ea eb

end Tom41.Tableaux
