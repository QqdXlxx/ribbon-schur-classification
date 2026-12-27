import Tom41.Cut
import Tom41.Reversal

/-!
# Ordered complete homogeneous expansion, English paper §2

The finite list `cutSubsets w` has exactly one word per subset of the
original cuts, including the empty subset. `hMonomial α z` is the
coefficient of the monomial z in the ordered product of complete
homogeneous functions indexed by α. Its definition uses only monomial
splittings and the coefficients of a single complete homogeneous function.

The proof transports the signed ordered expansion to the tableau
definition via the two-block product. It does not assume algebraic
independence of complete homogeneous functions.
-/

namespace Tom41.Tableaux

open Cut Diagram

/-- All cut subsets, keeping the original weight. -/
def cutSubsets : Word → List Word
  | [] => [[]]
  | false :: w => (cutSubsets w).map (false :: ·)
  | true :: w => (cutSubsets w).map (true :: ·) ++ (cutSubsets w).map (false :: ·)

theorem cutSubsets_nodup (w : Word) : (cutSubsets w).Nodup := by
  induction w with
  | nil => simp [cutSubsets]
  | cons b w ih =>
    have h (x : Bool) : ((cutSubsets w).map (x :: ·)).Nodup :=
      mapped_nodup (g := List.tail) ih (fun _ _ => rfl)
    cases b with
    | false => exact h false
    | true =>
      apply List.nodup_append.mpr
      refine ⟨h true,h false,?_⟩
      intro u hu v hv
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
      simp

theorem mem_cutSubsets {w v : Word} : v ∈ cutSubsets w ↔ mask w v = true := by
  induction w generalizing v with
  | nil => cases v <;> simp [cutSubsets,mask]
  | cons b w ih =>
    cases b <;> cases v with
    | nil => simp [cutSubsets,mask]
    | cons d v => cases d <;> simp [cutSubsets,mask,ih]

theorem cutSubsets_spec (w : Word) : ListsExactly (fun v => mask w v = true) (cutSubsets w) :=
  ⟨cutSubsets_nodup _, fun _ => mem_cutSubsets⟩

theorem cutSubsets_size (w : Word) : (cutSubsets w).length = 2 ^ w.count true := by
  induction w with
  | nil => simp [cutSubsets]
  | cons b w ih => cases b <;> simp [cutSubsets,ih,Nat.pow_succ,Nat.mul_two]

private def prefixGaps (n : Nat) : Word := List.replicate n false

private theorem masks_prefix (n : Nat) (w : Word) :
    cutSubsets (prefixGaps n ++ w) =
      (cutSubsets w).map (fun v => prefixGaps n ++ v) := by
  induction n with
  | zero => simp [prefixGaps]
  | succ n ih =>
    rw [show prefixGaps (n+1) = false :: prefixGaps n from List.replicate_succ]
    simp only [List.cons_append,cutSubsets,ih,List.map_map,Function.comp_def]

private theorem masks_empty (n : Nat) : cutSubsets (prefixGaps n) = [prefixGaps n] := by
  simpa [cutSubsets] using masks_prefix n []

private theorem coeff_empty (n : Nat) :
    ribbonCoeff (prefixGaps n) (prefixGaps n) = 1 := by
  have h : mask (prefixGaps n) (prefixGaps n) = true :=
    (mask_iff _ _).mpr ⟨rfl,fun _ h => h⟩
  unfold ribbonCoeff chiCoeff
  rw [ite_eq_left h]
  simp [prefixGaps,List.count_replicate]

private theorem coeff_prefix (n : Nat) (w v : Word) :
    ribbonCoeff (prefixGaps n ++ w) (prefixGaps n ++ v) = ribbonCoeff w v := by
  have h : chiCoeff (prefixGaps n) (prefixGaps n) = 1 := by
    simpa [ribbonCoeff,prefixGaps,List.count_replicate] using coeff_empty n
  rw [ribbonCoeff, chiCoeff_append (w := prefixGaps n) (v := prefixGaps n) rfl, h,
    List.count_append]
  simp [prefixGaps,List.count_replicate,ribbonCoeff]

private theorem coeff_keep (n : Nat) (w v : Word) :
    ribbonCoeff (prefixGaps n ++ true :: w) (prefixGaps n ++ true :: v) = ribbonCoeff w v := by
  rw [coeff_prefix,ribbonCoeff,chiCoeff_cons,List.count_cons_self,Int.pow_succ]
  simp [ribbonCoeff,Int.neg_mul,Int.mul_neg]

private theorem coeff_delete (n : Nat) (w v : Word) :
    ribbonCoeff (prefixGaps n ++ true :: w) (prefixGaps n ++ false :: v) =
      -ribbonCoeff (prefixGaps n ++ false :: w) (prefixGaps n ++ false :: v) := by
  rw [coeff_prefix,coeff_prefix,ribbonCoeff, ribbonCoeff,chiCoeff_cons,chiCoeff_cons,
    List.count_cons_self,Int.pow_succ]
  simp [Int.neg_mul]

private theorem decode_keep (a : Nat) (ha : 0 < a) (w : Word) :
    decode (prefixGaps (a-1) ++ true :: w) = a :: decode w := by
  have h := decode_zeros (w := true :: w) (a := 1) (r := decode w) rfl (a-1)
  rw [show 1 + (a-1) = a by omega] at h
  exact h

/-- Every monomial of total degree a occurs once in h_a. -/
def hSingle (a : Nat) (z : Row) : Int := if z.length = a then 1 else 0

private theorem single_sorted {z : Row} (hz : Weak z) :
    coeff ribbon [z.length] z = 1 := by
  have e : (fillings ribbon [z.length] z).Perm [[z]] := by
    apply (List.perm_ext_iff_of_nodup (fillings_spec _ _ _).1 (by simp)).mpr
    intro t
    simp only [fillings,List.mem_filter,(grids_spec _ _).2,List.mem_singleton]
    constructor
    · rintro ⟨⟨hs,hp⟩,hv⟩
      obtain ⟨y,rfl,_⟩ := List.map_eq_singleton_iff.mp hs
      have hy : Weak y := by simpa [valid,rows,cols] using hv
      have ey : y = z := List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm)
        hy hz (by simpa using hp)
      rw [ey]
    · rintro rfl
      exact ⟨⟨rfl,by simp⟩,by simp [valid,rows,cols,hz]⟩
  exact e.length_eq

theorem single_eq_h (a : Nat) (z : Row) : (coeff ribbon [a] z : Int) = hSingle a z := by
  by_cases he : z.length = a
  · have p := ordered_perm z
    have ht := single_sorted (ordered_weak z)
    rw [p.length_eq,he,coeff_perm _ _ p] at ht
    simp [hSingle,he,ht]
  · rw [homogeneous _ _ _ (by simpa using he)]
    simp [hSingle,he]

/-- Multiplication by h_a on a series of degree n, evaluated at z.
Each split in `pairs a n z` has exactly one left filling by single_eq_h. -/
def hTimes (a n : Nat) (f : Row → Int) (z : Row) : Int :=
  ((pairs a n z).map fun p => f p.2).sum

/-- A product of h's evaluated by repeated Cauchy multiplication. -/
def hMonomial : Row → Row → Int
  | [], z => hSingle 0 z
  | [a], z => hSingle a z
  | a :: b :: t, z => hTimes a (b :: t).sum (hMonomial (b :: t)) z

private theorem hMonomial_cons (a : Nat) {s : Row} (h : s ≠ []) (z : Row) :
    hMonomial (a :: s) z = hTimes a s.sum (hMonomial s) z := by
  cases s with
  | nil => contradiction
  | cons => rfl

private theorem nat_sum_int {X : Type} (xs : List X) (f : X → Nat) :
    ((xs.map f).sum : Int) = (xs.map (fun x => (f x : Int))).sum := by
  induction xs <;> simp_all [Int.natCast_add]

theorem hTimes_ribbon (a : Nat) (s z : Row) :
    hTimes a s.sum (fun y => (coeff ribbon s y : Int)) z =
      (blockCoeff [a] s z : Int) := by
  rw [blockCoeff_eq_sum,nat_sum_int]
  simp only [List.sum_cons,List.sum_nil,Nat.add_zero,hTimes]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  have hl := (((pairs_spec _ _ _).2 _).mp hp).1
  rw [Int.natCast_mul,single_eq_h]
  simp [hSingle,hl]

private theorem sum_neg {X : Type} (xs : List X) (f : X → Int) :
    (xs.map (fun x => -f x)).sum = -(xs.map f).sum := by
  induction xs <;> simp_all [Int.neg_add]

private theorem hTimes_add (a n : Nat) (f g : Row → Int) (z : Row) :
    hTimes a n (fun t => f t + g t) z = hTimes a n f z + hTimes a n g z := by
  unfold hTimes
  induction pairs a n z with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

private theorem hTimes_scale (a n : Nat) (k : Int) (f : Row → Int) (z : Row) :
    hTimes a n (fun t => k * f t) z = k * hTimes a n f z := by
  unfold hTimes
  induction pairs a n z with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,ih,Int.mul_add]

private theorem hTimes_sum (a n : Nat) (vs : List Word) (f : Word → Row → Int) (z : Row) :
    hTimes a n (fun y => (vs.map (fun v => f v y)).sum) z =
      (vs.map (fun v => hTimes a n (f v) z)).sum := by
  induction vs with
  | nil =>
    unfold hTimes
    induction pairs a n z <;> simp_all
  | cons v vs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [hTimes_add,ih]

/-- The image of the signed ordered coefficient vector, evaluated at z. -/
def coarseningSum (w : Word) (z : Row) : Int :=
  ((cutSubsets w).map (fun v => ribbonCoeff w v * hMonomial (decode v) z)).sum

private theorem sum_keep (a : Nat) (ha : 0 < a) (w : Word) (z : Row) :
    ((cutSubsets w).map (fun v =>
      ribbonCoeff (prefixGaps (a-1) ++ true :: w) (prefixGaps (a-1) ++ true :: v) *
        hMonomial (decode (prefixGaps (a-1) ++ true :: v)) z)).sum =
      hTimes a (w.length + 1) (coarseningSum w) z := by
  unfold coarseningSum
  rw [hTimes_sum a _ _ (fun v y => ribbonCoeff w v * hMonomial (decode v) y)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v hv
  have hl := ((mask_iff w v).mp (mem_cutSubsets.mp hv)).1
  rw [coeff_keep,decode_keep a ha,hMonomial_cons _ (decode_valid _).1,decode_sum,
      hTimes_scale,hl]

private theorem sum_deleted (n : Nat) (w : Word) (z : Row) :
    ((cutSubsets w).map (fun v =>
      ribbonCoeff (prefixGaps n ++ true :: w) (prefixGaps n ++ false :: v) *
        hMonomial (decode (prefixGaps n ++ false :: v)) z)).sum =
      -coarseningSum (prefixGaps n ++ false :: w) z := by
  rw [coarseningSum,masks_prefix]
  simp only [cutSubsets,List.map_map,Function.comp_def,coeff_delete,Int.neg_mul]
  exact sum_neg _ _

/-- The two sublists are distinguished by whether the first cut survives.
When deleted, it introduces a minus sign. -/
theorem coarsening_cons {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (t z : Row) :
    coarseningSum (word (a :: b :: t)) z =
      hTimes a ((word (b :: t)).length + 1) (coarseningSum (word (b :: t))) z -
        coarseningSum (word ((a+b) :: t)) z := by
  have hm : word ((a+b) :: t) = prefixGaps (a-1) ++ false :: word (b :: t) :=
    word_merge [] t a b ha hb
  have hk : word (a :: b :: t) = prefixGaps (a-1) ++ true :: word (b :: t) := rfl
  rw [hm,hk,coarseningSum,masks_prefix]
  simp only [cutSubsets,List.map_append,List.map_map,Function.comp_def,List.sum_append]
  rw [sum_keep a ha,sum_deleted]
  exact Int.sub_eq_add_neg.symm

/-- Abelianization of the ribbon expansion at an arbitrary monomial. -/
theorem coeff_coarsening (s : Row) (hs : Valid s) (z : Row) :
    (coeff ribbon s z : Int) = coarseningSum (word s) z := by
  match s with
  | [] => exact False.elim (hs.1 rfl)
  | [a] =>
    rw [single_eq_h]
    change _ = coarseningSum (prefixGaps (a-1)) _
    have hd : decode (prefixGaps (a-1)) = [a] := decode_word hs
    rw [coarseningSum,masks_empty,List.map_singleton,List.sum_singleton,coeff_empty,hd]
    simp [hMonomial]
  | a :: b :: t =>
    have ha := hs.2 a (by simp)
    have hb := hs.2 b (by simp)
    have ht : Valid (b :: t) := ⟨by simp,fun i hi => hs.2 i (List.mem_cons_of_mem _ hi)⟩
    have hm : Valid ((a+b) :: t) := by
      refine ⟨by simp,?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · omega
      · exact hs.2 i (by simp [hi])
    have ih := funext (coeff_coarsening (b :: t) ht)
    have ih' := coeff_coarsening ((a+b) :: t) hm z
    rw [coarsening_cons ha hb,word_size ht,← ih,← ih',hTimes_ribbon]
    have hp : blockCoeff [a] (b :: t) z =
        coeff ribbon (a :: b :: t) z + coeff ribbon ((a+b) :: t) z :=
      ribbon_product ha hb [] t z
    rw [hp]
    omega
termination_by s.length
decreasing_by all_goals simp

/-- Tom's positive tableau coefficient equals the full integer sum over
all cut subsets with the signs of the noncommutative ribbon vector. -/
theorem tomCoeff_coarsening (s : Row) (hs : Valid s) (z : Row) :
    (tomCoeff ribbon s z : Int) =
      ((cutSubsets (word s)).map (fun v =>
        ribbonCoeff (word s) v * hMonomial (decode v) z)).sum := by
  rw [tom_eq_coeff]
  exact coeff_coarsening s hs z

/-- The ordered χ-coefficients in the manuscript have one common sign
relative to the expansion used above. -/
theorem chi_coarsening (s : Row) (hs : Valid s) (z : Row) :
    (-1 : Int)^((word s).count true) * (tomCoeff ribbon s z : Int) =
      ((cutSubsets (word s)).map (fun v =>
        chiCoeff (word s) v * hMonomial (decode v) z)).sum := by
  have cancel (i : Nat) (x : Int) : (-1 : Int)^i * ((-1 : Int)^i * x) = x := by
    induction i with
    | zero => simp
    | succ i ih => simp [Int.pow_succ,Int.neg_mul,Int.mul_neg,ih]
  rw [tomCoeff_coarsening s hs]
  induction cutSubsets (word s) with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons,List.sum_cons,Int.mul_add,ih]
    rw [ribbonCoeff,Int.mul_assoc ((-1 : Int)^_),cancel]

/-- The signed difference of ordered expansions is a statement exactly
equivalent to near-equality in the positive tableau model. -/
theorem tomNear_iff_coarsening {α β ν : Row} (ha : Valid α) (hb : Valid β) :
    TomNear α β ν ↔ ∀ z, coarseningSum (word α) z - coarseningSum (word β) z =
      (tomCoeff straight ν z : Int) := by
  unfold TomNear
  simp only [tomCoeff_coarsening α ha,tomCoeff_coarsening β hb,coarseningSum]

/-! ## Commuting the factors

A second presentation of the same convolution counts weakly increasing
rows without any column conditions. The interchange of rows gives an
actual equality for each weight, including repetitions of parts.
-/

def hGrids (s z : Row) : List Grid := (grids s z).filter rows

private theorem hGrid_mem {g : Grid} {s z : Row} :
    g ∈ hGrids s z ↔ (g.map List.length = s ∧ g.flatten.Perm z) ∧ rows g = true := by
  rw [hGrids,List.mem_filter,(grids_spec _ _).2]

private theorem hGrid_nodup (s z : Row) : (hGrids s z).Nodup :=
  List.Pairwise.filter _ (grids_spec _ _).1

private def topWeight (g : Grid) : Pair := (g.headD [],ordered g.tail.flatten)

private theorem topWeight_mem {g : Grid} {a : Nat} {s z : Row}
    (h : g ∈ hGrids (a :: s) z) : topWeight g ∈ pairs a s.sum z := by
  obtain ⟨⟨hs,hp⟩,hr⟩ := hGrid_mem.mp h
  obtain ⟨x,t,rfl,hx,ht⟩ := List.map_eq_cons_iff.mp hs
  have hsx : Weak x := by simp [rows] at hr; exact hr.1
  apply ((pairs_spec _ _ _).2 _).mpr
  refine ⟨hx,?_,?_,hsx,ordered_weak _⟩
  · change (ordered t.flatten).length = _
    rw [(ordered_perm _).length_eq,List.length_flatten,ht]
  · exact ((ordered_perm _).append_left x).trans hp

private theorem topWeight_count {a : Nat} {s z x y : Row}
    (h : GoodPair a s.sum z (x,y)) :
    ((hGrids (a :: s) z).filter (fun g => topWeight g == (x,y))).length =
      (hGrids s y).length := by
  obtain ⟨hx,_,hp,hw,hy⟩ := h
  change x.length = a at hx
  change (x ++ y).Perm z at hp
  change Weak x at hw
  change Weak y at hy
  apply same_count (List.Pairwise.filter _ (hGrid_nodup _ _)) (hGrid_nodup _ _)
    List.tail (List.cons x)
  · intro g hg
    obtain ⟨hm,he⟩ := List.mem_filter.mp hg
    obtain ⟨⟨hs,_⟩,hr⟩ := hGrid_mem.mp hm
    obtain ⟨u,t,rfl,_,ht⟩ := List.map_eq_cons_iff.mp hs
    simp only [topWeight,List.tail_cons,List.headD_cons,beq_iff_eq,Prod.mk.injEq,
      ordered_eq hy] at he
    obtain ⟨rfl,hp'⟩ := he
    exact ⟨hGrid_mem.mpr ⟨⟨ht,hp'⟩, (Bool.and_eq_true _ _).mp hr |>.2⟩,rfl⟩
  · intro t ht
    obtain ⟨⟨hs,hp'⟩,hr⟩ := hGrid_mem.mp ht
    refine ⟨List.mem_filter.mpr ⟨hGrid_mem.mpr ⟨⟨?_,?_⟩,?_⟩,?_⟩,rfl⟩
    · simp [hx,hs]
    · exact (hp'.append_left x).trans hp
    · simp [rows] at hr ⊢
      exact ⟨hw,hr⟩
    · simp [topWeight,(ordered_eq hy).mpr hp']

private theorem hGrid_cons (a : Nat) (s z : Row) :
    (hGrids (a :: s) z).length =
      ((pairs a s.sum z).map fun p => (hGrids s p.2).length).sum := by
  rw [count_by _ _ topWeight (pairs_spec a s.sum z).1 (fun _ h => topWeight_mem h)]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨x,y⟩ h
  exact topWeight_count (((pairs_spec _ _ _).2 _).mp h)

theorem hMonomial_eq_grids (s z : Row) :
    hMonomial s z = ((hGrids s z).length : Int) := by
  induction s generalizing z with
  | nil =>
    by_cases he : z = []
    · subst z; rfl
    · have hn : z.length ≠ 0 := by simpa using he
      simp [hMonomial,hSingle,hn,hGrids,grids]
  | cons a s ih =>
    cases s with
    | nil =>
      rw [hMonomial,← single_eq_h,coeff,fillings,hGrids]
      have he : (grids [a] z).filter (valid ribbon) = (grids [a] z).filter rows := by
        apply List.filter_congr
        intro g hg
        have hs := (((grids_spec [a] z).2 _).mp hg).1
        obtain ⟨x,rfl,_⟩ := List.map_eq_singleton_iff.mp hs
        simp [valid,cols]
      rw [he]
    | cons b t =>
      rw [hMonomial,hTimes,hGrid_cons,nat_sum_int]
      simp only [ih]

private def swapFirst : Grid → Grid
  | u :: v :: t => v :: u :: t
  | g => g

private theorem hGrid_swap {a b : Nat} {s z : Row} {g : Grid}
    (h : g ∈ hGrids (a :: b :: s) z) :
    swapFirst g ∈ hGrids (b :: a :: s) z ∧ swapFirst (swapFirst g) = g := by
  obtain ⟨⟨hs,hp⟩,hr⟩ := hGrid_mem.mp h
  obtain ⟨x,t,rfl,hx,ht⟩ := List.map_eq_cons_iff.mp hs
  obtain ⟨y,t',rfl,hy,ht'⟩ := List.map_eq_cons_iff.mp ht
  refine ⟨hGrid_mem.mpr ⟨⟨?_,?_⟩,?_⟩,rfl⟩
  · simp [swapFirst,hx,hy,ht']
  · have e := (List.perm_append_comm (l₁ := y) (l₂ := x)).append_right t'.flatten
    simp only [List.append_assoc] at e
    exact e.trans hp
  · simp only [rows,List.all_cons,Bool.and_eq_true,swapFirst] at hr ⊢
    exact ⟨hr.2.1,hr.1,hr.2.2⟩

/-- After evaluation the order of the complete homogeneous factors no
longer matters, even when some indices coincide. -/
theorem hMonomial_perm {s t : Row} (p : s.Perm t) (z : Row) :
    hMonomial s z = hMonomial t z := by
  rw [hMonomial_eq_grids,hMonomial_eq_grids]
  apply congrArg Int.ofNat
  induction p generalizing z with
  | nil => rfl
  | cons a p ih =>
    rw [hGrid_cons,hGrid_cons,p.sum_nat]
    apply congrArg List.sum
    apply List.map_congr_left
    exact fun _ _ => ih _
  | swap =>
    apply same_count (hGrid_nodup _ _) (hGrid_nodup _ _) swapFirst swapFirst
    · exact fun _ h => hGrid_swap h
    · exact fun _ h => hGrid_swap h
  | trans _ _ ih ih' => exact (ih _).trans (ih' _)

/-- Specialization at a single variable. Every product of total degree
n has coefficient one at the nth power of that variable. -/
theorem hMonomial_one_variable (s : Row) (i : Nat) :
    hMonomial s (List.replicate s.sum i) = 1 := by
  let z := List.replicate s.sum i
  let u := chunk s z
  have hlen : z.length = s.sum := List.length_replicate
  obtain ⟨hs,hz⟩ := chunk_spec (s := s) hlen
  have hu : u ∈ hGrids s z := by
    apply hGrid_mem.mpr
    refine ⟨⟨hs,by rw [show u.flatten = z from hz]⟩,?_⟩
    rw [rows,List.all_eq_true]
    intro x hx
    have he : x = List.replicate x.length i := by
      apply List.eq_replicate_of_mem
      intro b hb
      have hm : b ∈ u.flatten := List.mem_flatten.mpr ⟨x,hx,hb⟩
      rw [show u.flatten = z from hz] at hm
      exact (List.mem_replicate.mp hm).2
    rw [decide_eq_true_eq,he,List.pairwise_replicate]
    exact Or.inr (Nat.le_refl _)
  have hp : (hGrids s z).Perm [u] := by
    apply (List.perm_ext_iff_of_nodup (hGrid_nodup _ _) (by simp)).mpr
    intro v
    rw [List.mem_singleton]
    constructor
    · intro hv
      obtain ⟨⟨hs',hp'⟩,_⟩ := hGrid_mem.mp hv
      have hv' := chunk_flatten v
      rw [hs',← List.replicate_perm.mp hp'.symm] at hv'
      exact hv'.symm
    · rintro rfl
      exact hu
  rw [hMonomial_eq_grids,hp.length_eq]
  rfl

/-- All products outside the prescribed total degree contribute zero. -/
theorem hMonomial_homogeneous {s z : Row} (h : z.length ≠ s.sum) :
    hMonomial s z = 0 := by
  simp [hMonomial_eq_grids,hGrids,grids,h]

end Tom41.Tableaux
