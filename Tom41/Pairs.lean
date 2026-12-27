import Tom41.Tableaux
/-! # Two-row products and the complement of a ribbon
Tom (3.1) and (3.2) at d = 0. The following auxiliary counts keep
track of the order of the two rows. -/
namespace Tom41.Tableaux
open Diagram

abbrev Pair := Row × Row
abbrev Weak (x : Row) := x.Pairwise (· ≤ ·)
def GoodPair (a b : Nat) (w : Row) (z : Pair) : Prop :=
  z.1.length = a ∧ z.2.length = b ∧ (z.1 ++ z.2).Perm w ∧ Weak z.1 ∧ Weak z.2

def pairOf : Grid → Pair
  | [x,y] => (x,y)
  | _ => ([],[])

def pairs (a b : Nat) (w : Row) :=
  ((grids [a,b] w).filter rows).map pairOf

theorem twoRows {t : Grid} {a b : Nat} (h : t.map List.length = [a,b]) :
    ∃ x y, t = [x,y] ∧ x.length = a ∧ y.length = b := by
  match t with
  | [x,y] => exact ⟨x,y,rfl,by simpa using h⟩
  | [] | [_] | _::_::_::_ => simp at h

theorem pairs_spec (a b : Nat) (w : Row) :
    ListsExactly (GoodPair a b w) (pairs a b w) := by
  constructor
  · apply mapped_nodup (g := fun z => [z.1,z.2]) (List.Pairwise.filter _ (grids_spec _ _).1)
    intro t ht
    obtain ⟨x,y,rfl,_,_⟩ := twoRows (((grids_spec _ _).2 t).mp (List.mem_filter.mp ht).1).1
    rfl
  · rintro ⟨x,y⟩
    simp only [pairs, List.mem_map,List.mem_filter]
    constructor
    · rintro ⟨t,⟨hm,hr⟩,he⟩
      obtain ⟨hs,hp⟩ := ((grids_spec _ _).2 _).mp hm
      obtain ⟨u,v,rfl,h1,h2⟩ := twoRows hs
      simp [pairOf] at he
      obtain ⟨rfl,rfl⟩ := he
      simp [rows] at hr
      exact ⟨h1,h2,by simpa using hp,hr⟩
    · rintro ⟨h1,h2,hp,hx,hy⟩
      exact ⟨[x,y],⟨((grids_spec _ _).2 _).mpr ⟨by simp [h1,h2],by simpa using hp⟩,
        by simp [rows,show Weak x from hx,show Weak y from hy]⟩,rfl⟩

theorem swapGood {a b : Nat} {w : Row} {z : Pair} (h : GoodPair a b w z) :
    GoodPair b a w z.swap := by
  obtain ⟨ha,hb,hp,hx,hy⟩ := h
  exact ⟨hb,ha,List.perm_append_comm.trans hp,hy,hx⟩

theorem same_count {α β : Type} {s : List α} {t : List β}
    (hs : s.Nodup) (ht : t.Nodup) (f : α → β) (g : β → α)
    (hf : ∀ x ∈ s, f x ∈ t ∧ g (f x) = x)
    (hg : ∀ y ∈ t, g y ∈ s ∧ f (g y) = y) : s.length = t.length := by
  have hd := mapped_nodup (f:=f) (g:=g) hs (fun x hx => (hf x hx).2)
  have h : (s.map f).Perm t := by
    apply (List.perm_ext_iff_of_nodup hd ht).mpr
    intro y
    rw [List.mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩; exact (hf x hx).1
    · intro hy; exact ⟨g y,hg y hy⟩
  simpa using h.length_eq

theorem pairs_swap (a b : Nat) (w : Row) : (pairs a b w).length = (pairs b a w).length := by
  apply same_count (pairs_spec _ _ _).1 (pairs_spec _ _ _).1 Prod.swap Prod.swap
  all_goals
    intro z hz
    exact ⟨((pairs_spec _ _ _).2 _).mpr (swapGood (((pairs_spec _ _ _).2 _).mp hz)), rfl⟩

def passes (k : Diagram) (z : Pair) : Bool := ltZip z.1 (z.2.drop (offset k z.2))
def rejected (k : Diagram) (a b : Nat) (w : Row) :=
  (pairs a b w).filter fun z => !passes k z

theorem pairs_split (k : Diagram) (a b : Nat) (w : Row) :
    (pairs a b w).length = coeff k [a,b] w + (rejected k a b w).length := by
  have h := (List.filter_append_perm (passes k) (pairs a b w)).length_eq
  rw [List.length_append] at h
  have he : ((pairs a b w).filter (passes k)).length = (fillings k [a,b] w).length := by
    apply same_count (List.Pairwise.filter _ (pairs_spec _ _ _).1)
      (fillings_spec _ _ _).1 (fun z => [z.1,z.2]) pairOf
    · rintro ⟨u,l⟩ hz
      obtain ⟨hm,hp⟩ := List.mem_filter.mp hz
      obtain ⟨hu,hl,hw,hx,hy⟩ := ((pairs_spec _ _ _).2 _).mp hm
      refine ⟨List.mem_filter.mpr ⟨((grids_spec _ _).2 _).mpr ⟨by simp [hu,hl], by simpa using hw⟩,?_⟩,rfl⟩
      simp only [valid, Bool.and_eq_true]
      exact ⟨by simp [rows,hx,hy],by simpa [cols,passes] using hp⟩
    · intro t ht
      obtain ⟨hm,hv⟩ := List.mem_filter.mp ht
      obtain ⟨hs,hp⟩ := ((grids_spec _ _).2 _).mp hm
      obtain ⟨x,y,rfl,ha,hb⟩ := twoRows hs
      simp [valid,rows,cols] at hv
      refine ⟨List.mem_filter.mpr ⟨((pairs_spec _ _ _).2 _).mpr ?_,hv.2⟩,rfl⟩
      exact ⟨ha,hb,by simpa [pairOf] using hp,hv.1⟩
  rw [he] at h
  exact h.symm

theorem ribbon_failed {x y : Row} (hx : Weak x) (hy : Weak y)
    (h1 : 0 < x.length) (h2 : 0 < y.length) :
    passes ribbon (x,y) = false ↔ Weak (y ++ x) := by
  have hn : y ≠ [] := by intro e; simp [e] at h2
  have hlast := List.getLast?_eq_some_getLast hn
  generalize y.getLast hn = v at hlast
  obtain ⟨ys,rfl⟩ := List.getLast?_eq_some_iff.mp hlast
  cases x with
  | nil => simp at h1
  | cons u us =>
    have eq : passes ribbon (u::us,ys ++ [v]) = false ↔ v ≤ u := by
      simp [passes,offset,ltZip]
    rw [eq,Weak,List.pairwise_append]
    constructor
    · intro h
      refine ⟨hy,hx,?_⟩
      intro a ha b hb
      have hv : a ≤ v := by
        rcases List.mem_append.mp ha with h'|h'
        · exact (List.pairwise_append.mp hy).2.2 a h' v (by simp)
        · simp at h'; omega
      have hu : u ≤ b := by
        rcases List.mem_cons.mp hb with h'|h'
        · omega
        · exact (List.pairwise_cons.mp hx).1 b h'
      omega
    · exact fun h => h.2.2 v (by simp) u (by simp)

def joinPair (z : Pair) := [z.2 ++ z.1]
def splitPair (b : Nat) (t : Grid) : Pair := (t.flatten.drop b,t.flatten.take b)

theorem ribbon_complement {a b : Nat} (ha : 0 < a) (hb : 0 < b) (w : Row) :
    (rejected ribbon a b w).length = coeff straight [a+b] w := by
  apply same_count (List.Pairwise.filter _ (pairs_spec _ _ _).1)
    (fillings_spec _ _ _).1 joinPair (splitPair b)
  · rintro ⟨x,y⟩ h
    obtain ⟨hm,hf⟩ := List.mem_filter.mp h
    obtain ⟨hx,hy,hp,hu,hl⟩ := ((pairs_spec _ _ _).2 _).mp hm
    change x.length = a at hx
    change y.length = b at hy
    have hs := (ribbon_failed hu hl (hx.symm ▸ ha) (hy.symm ▸ hb)).mp (by simpa using hf)
    constructor
    · apply List.mem_filter.mpr
      refine ⟨((grids_spec _ _).2 _).mpr ⟨?_,?_⟩,?_⟩
      · simp [joinPair,hx,hy,Nat.add_comm]
      · simpa [joinPair] using (List.perm_append_comm.trans hp)
      · simp [valid,rows,cols,joinPair,hs]
    · simp [splitPair,joinPair,← hy]
  · intro t hm
    obtain ⟨⟨hs,hp⟩,hr,_⟩ := ((fillings_spec _ _ _).2 t).mp hm
    have one : ∃ z, t = [z] := List.length_eq_one_iff.mp (by simpa using congrArg List.length hs)
    obtain ⟨z,rfl⟩ := one
    simp at hs hp
    have hw : Weak z := by simpa [rows] using (rows_iff _).mpr hr
    have hu : Weak (z.drop b) := List.Pairwise.sublist (List.drop_sublist _ _) hw
    have hl : Weak (z.take b) := List.Pairwise.sublist (List.take_sublist _ _) hw
    have hu' : (z.drop b).length = a := by simp [hs]
    have hl' : (z.take b).length = b := by simp [hs]
    simp only [splitPair, List.flatten_cons, List.flatten_nil, List.append_nil]
    constructor
    · apply List.mem_filter.mpr
      constructor
      · apply ((pairs_spec _ _ _).2 _).mpr
        refine ⟨hu',hl',List.perm_append_comm.trans ?_,hu,hl⟩
        simpa using hp
      · have h := (ribbon_failed hu hl (by omega) (by omega)).mpr (by simpa using hw)
        simp [h]
    · simp [joinPair]

theorem product_two_rows {a b : Nat} (ha : 0 < a) (hb : 0 < b) (w : Row) :
    (pairs a b w).length = coeff ribbon [a,b] w + coeff straight [a+b] w := by
  rw [pairs_split ribbon, ribbon_complement ha hb]

theorem reverse_two_rows {a b : Nat} (ha : 0 < a) (hb : 0 < b) (w : Row) :
    coeff ribbon [a,b] w = coeff ribbon [b,a] w := by
  have h := pairs_swap a b w
  rw [product_two_rows ha hb, product_two_rows hb ha,Nat.add_comm b a] at h
  omega

end Tom41.Tableaux
