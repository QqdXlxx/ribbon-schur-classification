import Tom41.Coarsening
import Tom41.Classification

/-!
# Linear independence of products of complete homogeneous functions

Add a new smallest letter. In a row-weak filling we may mark the first
zero in each row containing a zero. The signed sum over all markings is
zero when any zero is present. Deleting marked zeros gives the inverse
of adding an alphabet letter. At the highest possible number of marks,
every row loses one cell. This separates products with the largest number
of factors and allows induction on their total weight.
-/

namespace Tom41.Tableaux

namespace HIndep

abbrev Bits := List Bool

def total {X : Type} (xs : List X) (f : X → Int) : Int := (xs.map f).sum

@[simp] theorem tot_nil {X : Type} (f : X → Int) : total [] f = 0 := rfl
@[simp] theorem tot_cons {X : Type} (x : X) (xs : List X) (f : X → Int) :
    total (x :: xs) f = f x + total xs f := by simp [total]

theorem tot_congr {X : Type} {xs : List X} {f g : X → Int}
    (h : ∀ x ∈ xs, f x = g x) : total xs f = total xs g :=
  congrArg List.sum (List.map_congr_left h)

theorem tot_zero {X : Type} {xs : List X} {f : X → Int}
    (h : ∀ x ∈ xs, f x = 0) : total xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [tot_cons,h x (by simp),ih (fun y hy => h y (List.mem_cons_of_mem x hy)),Int.zero_add]

theorem tot_add {X : Type} (xs : List X) (f g : X → Int) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs <;> simp_all <;> omega

theorem tot_mul {X : Type} (xs : List X) (f : X → Int) (c : Int) :
    total xs (fun x => c * f x) = c * total xs f := by
  induction xs <;> simp_all [Int.mul_add]

theorem tot_neg {X : Type} (xs : List X) (f : X → Int) :
    total xs (fun x => -f x) = -total xs f := by
  induction xs <;> simp_all [Int.neg_add]

theorem tot_swap {X Y : Type} (xs : List X) (ys : List Y) (f : X → Y → Int) :
    total xs (fun x => total ys (f x)) =
      total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    rw [tot_nil]
    exact (tot_zero (fun _ _ => rfl)).symm
  | cons x xs ih =>
    simp only [tot_cons,ih,tot_add]

theorem tot_ite {X : Type} (xs : List X) (p : X → Bool) (f : X → Int) :
    total xs (fun x => if p x then f x else 0) = total (xs.filter p) f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e : p x <;> simp [e,ih]

theorem tot_one {X : Type} (xs : List X) :
    total xs (fun _ => 1) = (xs.length : Int) := by
  induction xs <;> simp_all [Int.natCast_add,Int.add_comm]

theorem tot_single (n j : Nat) (x : Int) :
    total (List.range n) (fun i => if i = j then x else 0) =
      if j < n then x else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ]
    simp only [total,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton] at *
    rw [ih]
    split <;> split <;> split <;> omega

def bits : Nat → List Bits
  | 0 => [[]]
  | n+1 => ((bits n).map (false :: ·)) ++ ((bits n).map (true :: ·))

theorem bits_length {n : Nat} {bs : Bits} (h : bs ∈ bits n) : bs.length = n := by
  induction n generalizing bs with
  | zero => simp [bits] at h; simp [h]
  | succ n ih =>
    simp only [bits,List.mem_append,List.mem_map] at h
    rcases h with ⟨b,hb,rfl⟩ | ⟨b,hb,rfl⟩ <;> simp [ih hb]

theorem tot_bits (n : Nat) (f : Bits → Int) :
    total (bits (n+1)) f = total (bits n) (fun b => f (false :: b)) +
      total (bits n) (fun b => f (true :: b)) := by
  simp only [bits,total,List.map_append,List.sum_append,List.map_map,Function.comp_def]

def smaller : Row → Bits → Row
  | x :: xs, b :: bs => (if b then x-1 else x) :: smaller xs bs
  | _, _ => []

def addZeros : Bits → Grid → Grid
  | b :: bs, r :: t => (if b then 0 :: r else r) :: addZeros bs t
  | _, _ => []

def removeZeros : Bits → Grid → Grid
  | b :: bs, r :: t => (if b then r.tail else r) :: removeZeros bs t
  | _, _ => []

def possible : Bits → Grid → Bool
  | [], [] => true
  | b :: bs, r :: t => (!b || (r.head? == some 0)) && possible bs t
  | _, _ => false

def extra (k : Nat) (z : Row) := List.replicate k 0 ++ z

def MatchesRows (s : Row) (g : Grid) : Prop :=
  g.map List.length = s ∧ rows g = true

private theorem row_cons {a : Nat} {s : Row} {r : Row} {t : Grid} :
    MatchesRows (a :: s) (r :: t) ↔
      r.length = a ∧ Weak r ∧ MatchesRows s t := by
  simp [MatchesRows,rows,Weak]
  grind

theorem add_spec {s : Row} {bs : Bits} {g : Grid} (hp : Composition s)
    (hl : bs.length = s.length) (h : MatchesRows (smaller s bs) g) :
    MatchesRows s (addZeros bs g) ∧ possible bs (addZeros bs g) = true ∧
    removeZeros bs (addZeros bs g) = g ∧
    (addZeros bs g).flatten.Perm (extra (bs.count true) g.flatten) := by
  induction s generalizing bs g with
  | nil =>
    have : bs = [] := by simpa using hl
    subst bs
    have : g = [] := by simpa [smaller] using h.1
    subst g
    exact ⟨h,rfl,rfl,List.Perm.refl _⟩
  | cons a s ih =>
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      have ha := hp a (by simp)
      cases g with
      | nil => simp [MatchesRows,smaller] at h
      | cons x g =>
        rw [smaller,row_cons] at h
        obtain ⟨hx,hw,ht⟩ := h
        obtain ⟨h₁,h₂,h₃,h₄⟩ := ih (fun i hi => hp i (List.mem_cons_of_mem a hi))
          (by simpa using hl) ht
        have p : (x ++ (addZeros bs g).flatten).Perm
            (extra (bs.count true) (x ++ g.flatten)) := by
          apply (h₄.append_left x).trans
          have e := (List.perm_append_comm (l₁ := x)
            (l₂ := List.replicate (bs.count true) 0)).append_right g.flatten
          simpa [extra,List.append_assoc] using e
        cases b with
        | false =>
          refine ⟨row_cons.mpr ⟨hx,hw,h₁⟩,?_,?_,?_⟩
          · simpa [possible,addZeros] using h₂
          · simp [removeZeros,addZeros,h₃]
          · simpa [addZeros] using p
        | true =>
          have he : (0 :: x).length = a := by simp at hx ⊢; omega
          have hw' : Weak (0 :: x) := List.pairwise_cons.mpr ⟨fun _ _ => Nat.zero_le _,hw⟩
          refine ⟨row_cons.mpr ⟨he,hw',h₁⟩,?_,?_,?_⟩
          · simpa [possible,addZeros] using h₂
          · simp [removeZeros,addZeros,h₃]
          · simpa [addZeros,extra,List.replicate_succ] using (p.cons 0)

theorem remove_spec {bs : Bits} {s : Row} {g : Grid}
    (h : MatchesRows s g) (hm : possible bs g = true) :
    MatchesRows (smaller s bs) (removeZeros bs g) ∧ addZeros bs (removeZeros bs g) = g := by
  induction g generalizing s bs with
  | nil =>
    cases bs with
    | nil => cases s <;> exact ⟨⟨rfl,rfl⟩,rfl⟩
    | cons => simp [possible] at hm
  | cons x g ih =>
    cases s with
    | nil => simp [MatchesRows] at h
    | cons a s =>
      cases bs with
      | nil => simp [possible] at hm
      | cons b bs =>
        obtain ⟨hx,hw,ht⟩ := row_cons.mp h
        rw [possible,Bool.and_eq_true] at hm
        obtain ⟨h₁,h₂⟩ := ih ht hm.2
        cases b with
        | false =>
          exact ⟨row_cons.mpr ⟨hx,hw,h₁⟩,by simp [addZeros,removeZeros,h₂]⟩
        | true =>
          cases x with
          | nil => simp at hm
          | cons i x =>
            have hi : i = 0 := by simpa using hm.1
            subst i
            have he : x.length = a-1 := by simp at hx; omega
            exact ⟨row_cons.mpr ⟨he,(List.pairwise_cons.mp hw).2,h₁⟩,
              by simp [addZeros,removeZeros,h₂]⟩

private theorem gr_mem {g : Grid} {s z : Row} :
    g ∈ hGrids s z ↔ MatchesRows s g ∧ g.flatten.Perm z := by
  rw [hGrids,List.mem_filter,(grids_spec _ _).2]
  unfold MatchesRows
  grind

private theorem gr_nodup (s z : Row) : (hGrids s z).Nodup :=
  List.Pairwise.filter _ (grids_spec _ _).1

theorem marked_count {s : Row} {bs : Bits} (hp : Composition s)
    (hl : bs.length = s.length) (z : Row) :
    total (hGrids s (extra (bs.count true) z)) (fun g => if possible bs g then 1 else 0) =
      hMonomial (smaller s bs) z := by
  rw [tot_ite,tot_one,hMonomial_eq_grids]
  apply congrArg Int.ofNat
  apply same_count (List.Pairwise.filter _ (gr_nodup _ _)) (gr_nodup _ _)
    (removeZeros bs) (addZeros bs)
  · intro g hg
    obtain ⟨hm,hf⟩ := List.mem_filter.mp hg
    obtain ⟨hr,hw⟩ := gr_mem.mp hm
    obtain ⟨hs,hinv⟩ := remove_spec hr hf
    have hperm := (add_spec hp hl hs).2.2.2
    rw [hinv] at hperm
    exact ⟨gr_mem.mpr ⟨hs,(List.perm_append_left_iff _).mp (hperm.symm.trans hw)⟩,hinv⟩
  · intro g hg
    obtain ⟨hr,hw⟩ := gr_mem.mp hg
    obtain ⟨hs,hf,hinv,hperm⟩ := add_spec hp hl hr
    exact ⟨List.mem_filter.mpr ⟨gr_mem.mpr ⟨hs,hperm.trans (hw.append_left _)⟩,hf⟩,hinv⟩

private theorem possible_bound {g : Grid} {bs : Bits} (h : possible bs g = true) :
    bs.count true ≤ g.flatten.count 0 := by
  induction bs generalizing g with
  | nil => simp
  | cons b bs ih =>
    cases g with
    | nil => simp [possible] at h
    | cons r g =>
      rw [possible,Bool.and_eq_true] at h
      have ht := ih h.2
      cases b with
      | false => simp; omega
      | true =>
        cases r with
        | nil => simp at h
        | cons i r =>
          have hi : i = 0 := by simpa using h.1
          subst i
          simp
          omega

private theorem extra_add (i j : Nat) (z : Row) :
    extra (i+j) z = extra i (extra j z) := by
  rw [extra,extra,extra,← List.replicate_append_replicate,List.append_assoc]

theorem mark_fibre {s z : Row} {bs : Bits} (hp : Composition s)
    (hl : bs.length = s.length) (hz : 0 ∉ z) (k : Nat) :
    total (hGrids s (extra k z)) (fun g => if possible bs g then 1 else 0) =
      if bs.count true < k+1 then hMonomial (smaller s bs) (extra (k-bs.count true) z)
      else 0 := by
  split
  next h =>
    rw [← marked_count hp hl,← extra_add,show bs.count true + (k-bs.count true) = k by omega]
  next h =>
    apply tot_zero
    intro g hg
    have hc := (gr_mem.mp hg).2.count_eq 0
    simp [extra,List.count_eq_zero_of_not_mem hz] at hc
    split
    next hm => have := possible_bound hm; omega
    next => rfl

private theorem rows_zero {r : Row} (hw : Weak r) (hz : 0 ∈ r) : r.head? = some 0 := by
  cases r with
  | nil => contradiction
  | cons i r =>
    rcases List.mem_cons.mp hz with e | h
    · simp [← e]
    · have := (List.pairwise_cons.mp hw).1 0 h
      have hi : i = 0 := by omega
      simp [hi]

def sign (bs : Bits) : Int := (-1 : Int)^bs.count true

/-- A nonempty set of markable rows has alternating sum zero. -/
theorem cancel_marks (g : Grid) (h : rows g = true) (hz : 0 ∈ g.flatten) :
    total (bits g.length) (fun bs => sign bs * (if possible bs g then 1 else 0)) = 0 := by
  induction g with
  | nil => simp at hz
  | cons r g ih =>
    have hw : Weak r := by simp [rows] at h; exact h.1
    have ht : rows g = true := by simp [rows] at h ⊢; exact h.2
    rw [List.length_cons,tot_bits]
    by_cases hr : 0 ∈ r
    · have he := rows_zero hw hr
      simp only [possible,he,sign,List.count_cons_self,List.count_cons_of_ne
        (by decide : false ≠ true),Int.pow_succ,Int.mul_neg_one,Int.neg_mul]
      simp [tot_neg] <;> omega
    · have he : r.head? ≠ some 0 := by
        cases r <;> simp_all <;> omega
      have hz' := (List.mem_append.mp (show 0 ∈ r ++ g.flatten from hz)).resolve_left hr
      have e : total (bits g.length) (fun _ => (0 : Int)) = 0 :=
        tot_zero (fun _ _ => rfl)
      simp [possible,he,sign,e]
      exact ih ht hz'

/-- The coefficient of t^j after formally subtracting one letter t. -/
def inverseCoeff (s : Row) (j : Nat) (z : Row) : Int :=
  total (bits s.length) fun bs =>
    if j = bs.count true then sign bs * hMonomial (smaller s bs) z else 0

theorem inverse_cancel (s z : Row) (hp : Composition s) (hz : 0 ∉ z)
    (k : Nat) (hk : 0 < k) :
    total (List.range (k+1)) (fun i => inverseCoeff s i (extra (k-i) z)) = 0 := by
  unfold inverseCoeff
  rw [tot_swap]
  have step : total (bits s.length) (fun bs =>
      total (List.range (k+1)) (fun i =>
        if i = bs.count true then sign bs * hMonomial (smaller s bs) (extra (k-i) z) else 0)) =
      total (bits s.length) (fun bs =>
        total (hGrids s (extra k z)) (fun g => sign bs * (if possible bs g then 1 else 0))) := by
    apply tot_congr
    intro bs hbs
    rw [tot_mul, mark_fibre hp (bits_length hbs) hz]
    have e := tot_single (k+1) (bs.count true)
      (sign bs * hMonomial (smaller s bs) (extra (k-bs.count true) z))
    refine Eq.trans ?_ (e.trans ?_)
    · apply tot_congr
      intro i _
      split
      next h => subst i; rfl
      next => rfl
    · split <;> simp
  rw [step,tot_swap]
  apply tot_zero
  intro g hg
  obtain ⟨⟨hs,hr⟩,hp'⟩ := gr_mem.mp hg
  have hzero : 0 ∈ g.flatten := hp'.mem_iff.mpr (by simp [extra,List.mem_replicate,Nat.ne_of_gt hk])
  rw [← show g.length = s.length by rw [← hs,List.length_map]]
  exact cancel_marks g hr hzero

theorem tot_at {X : Type} {xs : List X} {x : X} {f : X → Int}
    (hd : xs.Nodup) (hx : x ∈ xs) (hf : ∀ y ∈ xs, y ≠ x → f y = 0) :
    total xs f = f x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
    rw [tot_cons]
    by_cases h : y = x
    · subst y
      rw [tot_zero (xs := ys) (f := f) (fun z hz => hf z (List.mem_cons_of_mem _ hz)
        (by rintro rfl; contradiction)),Int.add_zero]
    · rw [hf y (by simp) h,Int.zero_add]
      exact ih hd ((List.mem_cons.mp hx).resolve_left (Ne.symm h))
        (fun z hz => hf z (List.mem_cons_of_mem _ hz))

theorem bits_distinct (n : Nat) : (bits n).Nodup := by
  induction n with
  | zero => simp [bits]
  | succ n ih =>
    have h (b : Bool) : ((bits n).map (b :: ·)).Nodup :=
      mapped_nodup (g := List.tail) ih (fun _ _ => rfl)
    apply List.nodup_append.mpr
    refine ⟨h _,h _,?_⟩
    intro u hu v hv
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
    simp

theorem bits_diag (n : Nat) (b : Bool) : List.replicate n b ∈ bits n := by
  induction n with
  | zero => simp [bits]
  | succ n ih =>
    rw [bits,List.replicate_succ]
    cases b
    · exact List.mem_append_left _ (List.mem_map_of_mem ih)
    · exact List.mem_append_right _ (List.mem_map_of_mem ih)

theorem inverse_zero (s z : Row) : inverseCoeff s 0 z = hMonomial s z := by
  have hd : smaller s (List.replicate s.length false) = s := by
    induction s <;> simp_all [smaller,List.replicate_succ]
  unfold inverseCoeff
  rw [tot_at (bits_distinct _) (bits_diag _ false)]
  · simp [hd,sign,List.count_replicate]
  · intro bs hb hne
    have hc : 0 ≠ bs.count true := by
      intro he
      apply hne
      apply List.eq_replicate_iff.mpr
      refine ⟨bits_length hb,?_⟩
      intro b hm
      cases b with
      | false => rfl
      | true => exact False.elim ((List.count_eq_zero.mp he.symm) hm)
    simp [hc]

theorem inverse_high (s z : Row) {k : Nat} (hk : s.length < k) :
    inverseCoeff s k z = 0 := by
  apply tot_zero
  intro bs hb
  have h := List.count_le_length (l := bs) (a := true)
  rw [bits_length hb] at h
  simp [show k ≠ bs.count true by omega]

theorem inverse_top (s z : Row) :
    inverseCoeff s s.length z = (-1 : Int)^s.length * hMonomial (s.map Nat.pred) z := by
  have hd : smaller s (List.replicate s.length true) = s.map Nat.pred := by
    induction s <;> simp_all [smaller,List.replicate_succ,Nat.pred_eq_sub_one]
  unfold inverseCoeff
  rw [tot_at (bits_distinct _) (bits_diag _ true)]
  · simp [hd,sign]
  · intro bs hb hne
    have hc : s.length ≠ bs.count true := by
      intro he
      apply hne
      apply List.eq_replicate_iff.mpr
      have hl := bits_length hb
      have hh := List.count_eq_length.mp (he.symm.trans hl.symm)
      exact ⟨hl,fun b h => (hh b h).symm⟩
    simp [hc]

private theorem mono_grid {s z : Row} {g : Grid} (hg : g ∈ hGrids s z)
    (f : Nat → Nat) (hf : ∀ a b, a ≤ b → f a ≤ f b) :
    relabel f g ∈ hGrids s (z.map f) := by
  obtain ⟨⟨hs,hr⟩,hp⟩ := gr_mem.mp hg
  apply gr_mem.mpr
  refine ⟨⟨(relabel_shape _ _).trans hs,?_⟩,by rw [relabel_flat]; exact hp.map f⟩
  simp only [rows,List.all_eq_true,decide_eq_true_eq] at hr ⊢
  intro x hx
  obtain ⟨r,hr',rfl⟩ := List.mem_map.mp hx
  exact List.pairwise_map.mpr ((hr r hr').imp (fun h => hf _ _ h))

theorem h_shift (s z : Row) : hMonomial s (z.map Nat.succ) = hMonomial s z := by
  rw [hMonomial_eq_grids,hMonomial_eq_grids]
  apply congrArg Int.ofNat
  apply same_count (gr_nodup _ _) (gr_nodup _ _) (relabel Nat.pred) (relabel Nat.succ)
  · intro g hg
    have hu := mono_grid hg Nat.pred (fun _ _ h => Nat.pred_le_pred h)
    refine ⟨by simpa [List.map_map,Function.comp_def] using hu,relabel_cancel ?_⟩
    intro i hi
    have h := (gr_mem.mp hg).2.mem_iff.mp hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    rfl
  · intro g hg
    exact ⟨mono_grid hg Nat.succ (fun _ _ => Nat.succ_le_succ), relabel_cancel (fun _ _ => rfl)⟩

theorem inverse_shift (s z : Row) (k : Nat) :
    inverseCoeff s k (z.map Nat.succ) = inverseCoeff s k z := by
  simp only [inverseCoeff,h_shift]

/-- Every vanishing linear combination stays zero after applying the
coefficient of the inverse alphabet substitution. The key step is
triangular in the number k of added letters. -/
theorem inverse_vanish {X : Type} {xs : List X} {s : X → Row} {c : X → Int}
    (hp : ∀ x ∈ xs, Composition (s x))
    (h : ∀ z, total xs (fun x => c x * hMonomial (s x) z) = 0)
    (k : Nat) (z : Row) : total xs (fun x => c x * inverseCoeff (s x) k z) = 0 := by
  induction k using Nat.strongRecOn generalizing z with
  | ind k ih =>
    by_cases hk : k = 0
    · subst k
      simpa only [inverse_zero] using h z
    let f := fun (x : X) (i : Nat) => c x *
      inverseCoeff (s x) i (extra (k-i) (z.map Nat.succ))
    have e : total xs (fun x => total (List.range (k+1)) (f x)) = 0 := by
      apply tot_zero
      intro x hx
      unfold f
      rw [tot_mul,inverse_cancel _ _ (hp x hx) (by simp) _ (by omega),Int.mul_zero]
    rw [tot_swap,List.range_succ] at e
    have lo : total (List.range k) (fun i => total xs (fun x => f x i)) = 0 :=
      tot_zero (fun i hi => ih i (List.mem_range.mp hi) _)
    have sumlast (g : Nat → Int) :
        total (List.range k ++ [k]) g = total (List.range k) g + g k := by
      simp [total]
    rw [sumlast,lo,Int.zero_add] at e
    simpa only [f,Nat.sub_self,extra,List.replicate_zero,List.nil_append,inverse_shift] using e

def trim (s : Row) := s.filter (fun x => !(x == 0))
def down (s : Row) := trim (s.map Nat.pred)

/-- h_0 is the multiplicative identity, including inside a product. -/
private theorem erase_zero (s z : Row) : hMonomial (0 :: s) z = hMonomial s z := by
  rw [hMonomial_eq_grids,hMonomial_eq_grids]
  apply congrArg Int.ofNat
  apply same_count (gr_nodup _ _) (gr_nodup _ _) List.tail (List.cons [])
  · intro g hg
    obtain ⟨⟨hs,hr⟩,hp⟩ := gr_mem.mp hg
    obtain ⟨x,t,rfl,hx,ht⟩ := List.map_eq_cons_iff.mp hs
    have : x = [] := List.length_eq_zero_iff.mp hx
    subst x
    exact ⟨gr_mem.mpr ⟨⟨ht,by simpa [rows] using hr⟩,hp⟩,rfl⟩
  · intro t ht
    obtain ⟨⟨hs,hr⟩,hp⟩ := gr_mem.mp ht
    exact ⟨gr_mem.mpr ⟨⟨by simp [hs],by simpa [rows] using hr⟩,hp⟩,rfl⟩

theorem trim_perm (s : Row) :
    (List.replicate (s.length-(trim s).length) 0 ++ trim s).Perm s := by
  let p := fun x : Nat => x == 0
  have u : (s.filter p ++ trim s).Perm s := List.filter_append_perm p s
  have hl := u.length_eq
  rw [List.length_append] at hl
  have he : s.filter p = List.replicate (s.length-(trim s).length) 0 := by
    apply List.eq_replicate_iff.mpr
    exact ⟨by omega, fun i hi => eq_of_beq (List.mem_filter.mp hi).2⟩
  rw [← he]
  exact u

theorem down_H (s z : Row) : hMonomial (s.map Nat.pred) z = hMonomial (down s) z := by
  have h (m : Nat) (t : Row) :
      hMonomial (List.replicate m 0 ++ t) z = hMonomial t z := by
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ,List.cons_append,erase_zero,ih]
  rw [← hMonomial_perm (trim_perm (s.map Nat.pred)),h]
  rfl

theorem down_pos (s : Row) : Composition (down s) := by
  intro i hi
  have hn := (List.mem_filter.mp hi).2
  simp at hn
  omega

theorem down_sum (s : Row) (hp : Composition s) :
    (down s).sum + s.length = s.sum := by
  have hs := (trim_perm (s.map Nat.pred)).sum_nat
  simp [List.sum_replicate_nat] at hs
  rw [down,hs]
  clear hs
  induction s with
  | nil => rfl
  | cons i s ih =>
    have hi := hp i (by simp)
    have h := ih (fun j hj => hp j (List.mem_cons_of_mem i hj))
    simp [Nat.pred_eq_sub_one]
    omega

theorem down_injective {s t : Row} (hp : Composition s) (hq : Composition t)
    (hl : s.length = t.length) (h : (down s).Perm (down t)) : s.Perm t := by
  have hlen := h.length_eq
  have pp := trim_perm (s.map Nat.pred)
  have pq := trim_perm (t.map Nat.pred)
  simp only [List.length_map] at pp pq
  change (List.replicate (s.length-(down s).length) 0 ++ down s).Perm _ at pp
  change (List.replicate (t.length-(down t).length) 0 ++ down t).Perm _ at pq
  rw [hl,hlen] at pp
  have he := (pp.symm.trans ((h.append_left _).trans pq)).map Nat.succ
  have hn (v : Row) (hpos : Composition v) : (v.map Nat.pred).map Nat.succ = v := by
    rw [List.map_map]
    have e : (v.map (Nat.succ ∘ Nat.pred)) = v.map id :=
      List.map_congr_left (fun i hi => Nat.succ_pred_eq_of_pos (hpos i hi))
    simpa only [List.map_id] using e
  rw [hn s hp,hn t hq] at he
  exact he

/-- Keep only the longest products and lower each of their indices by one. -/
theorem lower_longest {X : Type} {xs : List X} {s : X → Row} {c : X → Int}
    (hp : ∀ x ∈ xs, Composition (s x))
    (h : ∀ z, total xs (fun x => c x * hMonomial (s x) z) = 0)
    (m : Nat) (hm : ∀ x ∈ xs, (s x).length ≤ m) (z : Row) :
    total (xs.filter (fun x => (s x).length == m))
      (fun x => c x * hMonomial (down (s x)) z) = 0 := by
  have he := inverse_vanish hp h m z
  have hr : total xs (fun x => c x * inverseCoeff (s x) m z) =
      (-1 : Int)^m * total (xs.filter (fun x => (s x).length == m))
        (fun x => c x * hMonomial (down (s x)) z) := by
    rw [← tot_ite,← tot_mul]
    apply tot_congr
    intro x hx
    by_cases hl : (s x).length = m
    · rw [← hl,inverse_top,down_H]
      simp only [beq_self_eq_true,ite_true]
      exact Int.mul_left_comm _ _ _
    · have hlt : (s x).length < m := by have := hm x hx; omega
      rw [inverse_high _ _ hlt]
      simp [hl]
  rw [hr] at he
  have ne (d : Nat) : (-1 : Int)^d ≠ 0 := by
    induction d with
    | zero => decide
    | succ m ih => simp [Int.pow_succ,ih]
  exact (Int.mul_eq_zero.mp he).resolve_left (ne m)

private theorem max_length {X : Type} (s : X → Row) {xs : List X} (hne : xs ≠ []) :
    ∃ x ∈ xs, ∀ y ∈ xs, (s y).length ≤ (s x).length := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases he : xs = []
    · subst xs
      exact ⟨x,by simp,by simp⟩
    obtain ⟨m,hm,hmax⟩ := ih he
    by_cases h : (s m).length ≤ (s x).length
    · refine ⟨x,by simp,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Nat.le_refl _
      · exact Nat.le_trans (hmax y hy) h
    · refine ⟨m,List.mem_cons_of_mem _ hm,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · exact hmax y hy

private theorem no_relation {X : Type} (n : Nat) {xs : List X} {s : X → Row} {c : X → Int}
    (hne : xs ≠ [])
    (hp : ∀ x ∈ xs, Composition (s x))
    (hd : xs.Pairwise (fun x y => ¬ (s x).Perm (s y)))
    (hnz : ∀ x ∈ xs, c x ≠ 0)
    (hb : ∀ x ∈ xs, (s x).sum ≤ n)
    (h : ∀ z, total xs (fun x => c x * hMonomial (s x) z) = 0) : False := by
  induction n using Nat.strongRecOn generalizing xs s with
  | ind n ih =>
    obtain ⟨x,hx,hmax⟩ := max_length s hne
    let m := (s x).length
    by_cases hzero : m = 0
    · have empty (y) (hy : y ∈ xs) : s y = [] :=
        List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (Nat.le_trans (hmax y hy) (Nat.le_of_eq hzero)))
      cases xs with
      | nil => contradiction
      | cons a ys =>
        have ea := empty a (by simp)
        cases ys with
        | nil =>
          have e := h []
          have h1 : hMonomial [] [] = 1 := rfl
          simp [ea,h1] at e
          exact hnz a (by simp) e
        | cons b ys =>
          have en := (List.pairwise_cons.mp hd).1 b (by simp)
          rw [ea,empty b (by simp)] at en
          exact en (List.Perm.refl _)
    have hm : 0 < n := by
      have := down_sum _ (hp x hx)
      have := hb x hx
      unfold m at hzero
      omega
    let ys := xs.filter (fun y => (s y).length == m)
    have hy : x ∈ ys := List.mem_filter.mpr ⟨hx,by simp [m]⟩
    have sub {y} (h : y ∈ ys) : y ∈ xs := (List.mem_filter.mp h).1
    have len {y} (h : y ∈ ys) : (s y).length = m := eq_of_beq (List.mem_filter.mp h).2
    have hd' : ys.Pairwise (fun a b => ¬ (s a).Perm (s b)) := List.Pairwise.filter _ hd
    refine ih (n-1) (by omega) (xs := ys) (s := fun y => down (s y))
      (List.ne_nil_of_mem hy) (fun _ _ => down_pos _) ?_
      (fun y h => hnz y (sub h)) ?_ (lower_longest hp h m hmax)
    · apply List.Pairwise.imp_of_mem _ hd'
      intro a b ha hb' hn he
      exact hn (down_injective (hp _ (sub ha)) (hp _ (sub hb'))
        ((len ha).trans (len hb').symm) he)
    · intro y hy'
      have := down_sum _ (hp _ (sub hy'))
      have := hb _ (sub hy')
      have := len hy'
      omega

private theorem bound {X : Type} (s : X → Row) (xs : List X) :
    ∃ n : Nat, ∀ x ∈ xs, (s x).sum ≤ n := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons a xs ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨max (s a).sum n,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (hn x hx) (Nat.le_max_right _ _)

theorem independent {X : Type} {xs : List X} {s : X → Row} {c : X → Int}
    (hp : ∀ x ∈ xs, Composition (s x))
    (hd : xs.Pairwise (fun x y => ¬ (s x).Perm (s y)))
    (h : ∀ z, total xs (fun x => c x * hMonomial (s x) z) = 0) :
    ∀ x ∈ xs, c x = 0 := by
  intro x hx
  apply Classical.byContradiction
  intro hne
  let ys := xs.filter (fun y => decide (c y ≠ 0))
  have hy : x ∈ ys := List.mem_filter.mpr ⟨hx,decide_eq_true hne⟩
  have sub {y} (h : y ∈ ys) : y ∈ xs := (List.mem_filter.mp h).1
  obtain ⟨n,hb⟩ := bound s ys
  apply no_relation (s := s) (c := c) n (List.ne_nil_of_mem hy)
    (fun y h => hp y (sub h)) (List.Pairwise.filter _ hd)
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2) hb
  intro z
  unfold ys
  rw [← tot_ite]
  refine Eq.trans ?_ (h z)
  apply tot_congr
  intro y _
  by_cases hz : c y = 0 <;> simp [hz]

end HIndep

/-- Complete homogeneous products indexed by distinct partitions are
linearly independent over ℤ. Neither the sizes nor the alphabet are bounded.
Repeated parts within each partition and the empty partition are allowed. -/
theorem hMonomial_independent {shapes : List Row} (c : Row → Int)
    (hp : ∀ s ∈ shapes, Partition s) (hd : shapes.Nodup)
    (h : ∀ z, (shapes.map fun s => c s * hMonomial s z).sum = 0) :
    ∀ s ∈ shapes, c s = 0 := by
  apply HIndep.independent (xs := shapes) (s := id) (c := c)
    (fun s hs => (hp s hs).1) _ h
  apply List.Pairwise.imp_of_mem _ hd
  intro a b ha hb hne hab
  exact hne (List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => Nat.le_antisymm h₂ h₁)
    (hp a ha).2 (hp b hb).2 hab)

/-- Coefficient comparison on any finite list of distinct partitions. -/
theorem hMonomial_compare {shapes : List Row} (c d : Row → Int)
    (hp : ∀ s ∈ shapes, Partition s) (hd : shapes.Nodup)
    (h : ∀ z, (shapes.map fun s => c s * hMonomial s z).sum =
      (shapes.map fun s => d s * hMonomial s z).sum) :
    ∀ s ∈ shapes, c s = d s := by
  have he : ∀ z, (shapes.map fun s => (c s - d s) * hMonomial s z).sum = 0 := by
    intro z
    have sub (ss : List Row) :
        (ss.map fun s => (c s - d s) * hMonomial s z).sum =
          (ss.map fun s => c s * hMonomial s z).sum -
          (ss.map fun s => d s * hMonomial s z).sum := by
      induction ss with
      | nil => simp
      | cons s ss ih =>
        simp only [List.map_cons,List.sum_cons]
        rw [ih,Int.sub_mul]
        omega
    rw [sub,h]
    omega
  intro s hs
  have := hMonomial_independent (shapes := shapes) (fun u => c u - d u) hp hd he s hs
  omega

open HIndep

/-- Collect all equal monomials, preserving the multiplicity of repeated
terms in the input. The representatives here are in ascending order. -/
def hCollect {X : Type} (xs : List X) (s : X → Row) (c : X → Int) (r : Row) : Int :=
  total xs (fun x => if ordered (s x) = r then c x else 0)

private theorem collect_eval {X : Type} (xs : List X) (s : X → Row) (c : X → Int)
    (f : Row → Int) (hf : ∀ u v : Row, u.Perm v → f u = f v) :
    total (unique (xs.map (fun x => ordered (s x)))) (fun r => hCollect xs s c r * f r) =
    total xs (fun x => c x * f (s x)) := by
  let us := unique (xs.map (fun x => ordered (s x)))
  have e (r : Row) : hCollect xs s c r * f r =
      total xs (fun x => (if ordered (s x) = r then c x else 0) * f r) := by
    rw [Int.mul_comm,hCollect,← tot_mul]
    exact tot_congr (fun _ _ => Int.mul_comm _ _)
  simp only [e]
  rw [tot_swap]
  apply tot_congr
  intro x hx
  have hm : ordered (s x) ∈ us := mem_unique.mpr (List.mem_map_of_mem hx)
  rw [tot_at (nodup_unique _) hm]
  · simp [hf _ _ (ordered_perm (s x))]
  · intro r _ hn
    simp [Ne.symm hn]

/-- A linear identity established in tableau coefficients may be tested
against any permutation-invariant function of the indices. No distinctness
or ordering condition is imposed on the list of products. -/
theorem hMonomial_specialize {X : Type} {xs : List X} {s : X → Row} {c : X → Int}
    (hp : ∀ x ∈ xs, Composition (s x))
    (h : ∀ z, (xs.map fun x => c x * hMonomial (s x) z).sum = 0)
    (f : Row → Int) (hf : ∀ u v : Row, u.Perm v → f u = f v) :
    (xs.map fun x => c x * f (s x)).sum = 0 := by
  let us := unique (xs.map (fun x => ordered (s x)))
  have rep {r : Row} (hr : r ∈ us) : ∃ x ∈ xs, ordered (s x) = r :=
    List.mem_map.mp (mem_unique.mp hr)
  have hpos (r : Row) (hr : r ∈ us) : Composition r := by
    obtain ⟨x,hx,rfl⟩ := rep hr
    exact fun n hn => hp x hx n ((ordered_perm _).mem_iff.mp hn)
  have hw (r : Row) (hr : r ∈ us) : Weak r := by
    obtain ⟨_,_,rfl⟩ := rep hr
    exact ordered_weak _
  have hd : us.Pairwise (fun u v => ¬ u.Perm v) := by
    apply List.Pairwise.imp_of_mem _ (show us.Nodup from nodup_unique _)
    intro u v hu hv hne he
    exact hne (List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm) (hw u hu) (hw v hv) he)
  have hzero (z : Row) :
      total us (fun r => hCollect xs s c r * hMonomial r z) = 0 :=
    (collect_eval xs s c (fun r => hMonomial r z)
      (fun _ _ p => hMonomial_perm p z)).trans (h z)
  have hc := HIndep.independent (s := id) (c := hCollect xs s c) hpos hd hzero
  refine (collect_eval xs s c f hf).symm.trans ?_
  exact tot_zero (fun r hr => by rw [hc r hr,Int.zero_mul])

open Cut

/-- Evaluate a ribbon on an arbitrary permutation-invariant test of its
ordered h-indices. -/
def testRibbon (f : Row → Int) (w : Word) : Int :=
  ((cutSubsets w).map fun v => ribbonCoeff w v * f (decode v)).sum

/-- In particular, an identity between three ribbons may be compared at
h_N, at a labelled monomial, or at any other symmetric test of the parts. -/
theorem coarsening_specialize (u v w : Word)
    (h : ∀ z, coarseningSum u z - coarseningSum v z = coarseningSum w z)
    (f : Row → Int) (hf : ∀ a b : Row, a.Perm b → f a = f b) :
    testRibbon f u - testRibbon f v = testRibbon f w := by
  let terms := fun (x : Word) (k : Int) =>
    (cutSubsets x).map (fun t => (decode t,k * ribbonCoeff x t))
  let xs := terms u 1 ++ terms v (-1) ++ terms w (-1)
  have hs (x : Word) (k : Int) (p : Row × Int) (hp : p ∈ terms x k) : Composition p.1 := by
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hp
    exact (decode_valid t).2
  have hp (p : Row × Int) (h : p ∈ xs) : Composition p.1 := by
    rcases List.mem_append.mp h with hm | hm
    · rcases List.mem_append.mp hm with h₁ | h₂
      · exact hs _ _ p h₁
      · exact hs _ _ p h₂
    · exact hs _ _ p hm
  have e (g : Row → Int) :
      total xs (fun p => p.2 * g p.1) = testRibbon g u - testRibbon g v - testRibbon g w := by
    have step (x : Word) (k : Int) :
        total (terms x k) (fun p => p.2 * g p.1) = k * testRibbon g x := by
      unfold terms
      rw [total,List.map_map]
      simp only [Function.comp_def,Int.mul_assoc]
      exact tot_mul _ _ _
    have plus (x y : List (Row × Int)) :
        total (x ++ y) (fun p => p.2 * g p.1) =
        total x (fun p => p.2 * g p.1) + total y (fun p => p.2 * g p.1) := by
      simp [total]
    unfold xs
    rw [plus,plus,step,step,step]
    simp [Int.sub_eq_add_neg]
  have hz (z : Row) : total xs (fun p => p.2 * hMonomial p.1 z) = 0 := by
    rw [e (fun s => hMonomial s z)]
    change coarseningSum u z - coarseningSum v z - coarseningSum w z = 0
    rw [h]
    omega
  have htest := hMonomial_specialize (xs := xs) (s := Prod.fst) (c := Prod.snd) hp hz f hf
  change total xs (fun p => p.2 * f p.1) = 0 at htest
  rw [e f] at htest
  omega

end Tom41.Tableaux
