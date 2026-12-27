import Tom41.Coarsening
import Tom41.Transpose

/-!
# The coefficient of the single complete homogeneous factor

Tom, Proposition 3.7. A straight hook is itself a ribbon. To distinguish
it from an equal-length ribbon difference, isolate h_N in the expansion
over cut subsets. The principal specialization below detects this one
coefficient directly, without assuming independence of all h-products.
-/

namespace Tom41.Tableaux
open Diagram Cut

private theorem hookCols (u : Row) (t : Grid) (d : Nat)
    (ht : t.map List.length = ones d) : cols straight (u :: t) = cols ribbon (u :: t) := by
  induction d generalizing u t with
  | zero =>
    have : t = [] := by simpa [ones] using ht
    subst t; rfl
  | succ d ih =>
    rw [ones,List.replicate_succ] at ht
    obtain ⟨v,r,rfl,hv,hr⟩ := List.map_eq_cons_iff.mp ht
    simp only [cols,offset,hv,ih v r hr]

/-- Both diagrams compare precisely the cells of the first column. -/
theorem hook_coeff (a d : Nat) (z : Row) :
    coeff straight (a :: ones d) z = coeff ribbon (a :: ones d) z := by
  unfold coeff fillings
  apply congrArg List.length
  apply List.filter_congr
  intro g hg
  have he := (((grids_spec _ _).2 g).mp hg).1
  obtain ⟨u,t,rfl,_,ht⟩ := List.map_eq_cons_iff.mp he
  simp only [valid,hookCols u t d ht]

theorem hook_tomCoeff (a d : Nat) (z : Row) :
    tomCoeff straight (a :: ones d) z = tomCoeff ribbon (a :: ones d) z := by
  rw [tom_eq_coeff,tom_eq_coeff,hook_coeff]

namespace Hook

/-- On fixed positive weight N, a one-part term is exactly h_N. -/
def single (s : Row) : Int := if s.length = 1 then 1 else 0

/-- Read the h_N coefficient before evaluation. -/
def singleCoeff (w : Word) : Int :=
  ((cutSubsets w).map fun v => ribbonCoeff w v * single (decode v)).sum

theorem noCuts (w : Word) : List.replicate w.length false ∈ cutSubsets w := by
  induction w with
  | nil => simp [cutSubsets]
  | cons b w ih =>
    cases b <;> simp [cutSubsets,List.replicate_succ,ih]

theorem noCuts_decode (w : Word) : decode (List.replicate w.length false) = [w.length+1] := by
  simpa [Nat.add_comm] using decode_zeros (w:=[]) (a:=1) (r:=[]) rfl w.length

theorem noCuts_coeff (w : Word) :
    ribbonCoeff w (List.replicate w.length false) = (-1 : Int)^w.count true := by
  have hm := mem_cutSubsets.mp (noCuts w)
  simp [ribbonCoeff,chiCoeff,hm,List.count_replicate]

theorem keep_none {w v : Word} (hv : v ∈ cutSubsets w) :
    single (decode v) = 1 ↔ v = List.replicate w.length false := by
  have hl := ((mask_iff _ _).mp (mem_cutSubsets.mp hv)).1
  constructor
  · intro h
    have he : (decode v).length = 1 := by simpa [single] using h
    rw [decode_length] at he
    have hz : true ∉ v := List.count_eq_zero.mp (by omega)
    rw [hl]
    apply List.eq_replicate_of_mem
    rintro (_ | _) hx
    · rfl
    · contradiction
  · rintro rfl
    simp [noCuts_decode,single]

private theorem sum_unique {x : Word} {xs : List Word} (f : Word → Int)
    (hx : x ∈ xs) (hn : xs.Nodup) (h : ∀ v ∈ xs, v ≠ x → f v = 0) :
    (xs.map f).sum = f x := by
  induction xs with
  | nil => simp at hx
  | cons u us ih =>
    obtain ⟨hu,hnd⟩ := List.nodup_cons.mp hn
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hm
    · have ht : (us.map f).sum = 0 := by
        have hm : us.map f = us.map (fun _ => (0 : Int)) :=
          List.map_congr_left (fun v hv =>
            h _ (List.mem_cons_of_mem _ hv) (by intro he; subst v; contradiction))
        rw [hm]
        clear hm h hu hnd ih
        induction us <;> simp_all
      rw [ht,Int.add_zero]
    · rw [h u (by simp) (by intro he; subst u; contradiction),Int.zero_add]
      exact ih hm hnd (fun v hv => h v (List.mem_cons_of_mem _ hv))

/-- Deleting every cut contributes once, with the prescribed sign. -/
theorem singleCoeff_eq (w : Word) : singleCoeff w = (-1 : Int)^w.count true := by
  unfold singleCoeff
  rw [sum_unique _ (noCuts w) (cutSubsets_nodup w), noCuts_coeff, noCuts_decode]
  · simp [single]
  · intro v hv h
    have hd := mt (keep_none hv).mp h
    have hz : single (decode v) = 0 := by unfold single at *; split <;> simp_all
    simp [hz]

theorem singleCoeff_word {s : Row} (hs : Valid s) :
    singleCoeff (word s) = (-1 : Int)^(s.length-1) := by
  rw [singleCoeff_eq,← word_cuts hs]
  simp


/-! ## Principal specialization

At m variables equal to one a row of length n has H(n,m) fillings.
Rows split into those beginning in zero and those avoiding zero.
-/
def rowsOf : Nat → Nat → List Row
  | 0, _ => [[]]
  | _+1, 0 => []
  | n+1, m+1 =>
      (rowsOf n (m+1)).map (0 :: ·) ++ (rowsOf (n+1) m).map (List.map Nat.succ)
termination_by n m => n + m

theorem rowsOf_nodup (n m : Nat) : (rowsOf n m).Nodup := by
  match n,m with
  | 0,_ => simp [rowsOf]
  | _+1,0 => simp [rowsOf]
  | n+1,m+1 =>
    rw [rowsOf,List.nodup_append]
    refine ⟨mapped_nodup (g := List.tail) (rowsOf_nodup n (m+1)) (by intros; rfl),
      mapped_nodup (g := List.map Nat.pred) (rowsOf_nodup (n+1) m) ?_, ?_⟩
    · intro x _
      simp [List.map_map,Function.comp_def]
    · rintro x hx y hy rfl
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,_,h⟩ := List.mem_map.mp hy
      cases b <;> simp at h
termination_by n + m
decreasing_by all_goals omega

theorem rowsOf_mem (n m : Nat) (z : Row) :
    z ∈ rowsOf n m ↔ z.length = n ∧ Weak z ∧ ∀ b ∈ z, b < m := by
  match n,m with
  | 0,_ => cases z <;> simp [rowsOf,Weak]
  | _+1,0 =>
    simp only [rowsOf,List.not_mem_nil,false_iff]
    rintro ⟨hl,_,hb⟩
    cases z with
    | nil => simp at hl
    | cons a z => exact Nat.not_lt_zero _ (hb a (by simp))
  | n+1,m+1 =>
    rw [rowsOf,List.mem_append,List.mem_map,List.mem_map]
    constructor
    · rintro (⟨v,hv,rfl⟩|⟨v,hv,rfl⟩)
      · obtain ⟨hl,hs,hb⟩ := (rowsOf_mem n (m+1) v).mp hv
        simp [Weak,List.pairwise_cons,hl,hs]
        exact hb
      · obtain ⟨hl,hs,hb⟩ := (rowsOf_mem (n+1) m v).mp hv
        simp [Weak,List.pairwise_map,hl,hs]
        exact hb
    · rintro ⟨hl,hs,hb⟩
      cases z with
      | nil => simp at hl
      | cons x z =>
        by_cases hx : x = 0
        · subst x
          exact Or.inl ⟨z,(rowsOf_mem n (m+1) z).mpr
            ⟨by simpa using hl,(List.pairwise_cons.mp hs).2,
              fun b h => hb b (List.mem_cons_of_mem _ h)⟩,rfl⟩
        · have hp : ∀ y ∈ x :: z, 0 < y := by
            intro y hy
            have : x ≤ y := by
              rcases List.mem_cons.mp hy with rfl|h
              · exact Nat.le_refl _
              · exact (List.pairwise_cons.mp hs).1 _ h
            omega
          refine Or.inr ⟨(x :: z).map Nat.pred, (rowsOf_mem (n+1) m _).mpr ⟨?_,?_,?_⟩,?_⟩
          · rw [List.length_map,hl]
          · exact List.pairwise_map.mpr (hs.imp fun h => Nat.pred_le_pred h)
          · intro y hy
            obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
            have := hb _ hu
            have := hp _ hu
            rw [Nat.pred_eq_sub_one]
            omega
          · rw [List.map_map]
            exact List.map_congr_left (l:=x :: z) (g:=id) (fun y hy =>
              Nat.succ_pred_eq_of_pos (hp y hy)) |>.trans (List.map_id _)
termination_by n + m
decreasing_by all_goals omega

def H (n m : Nat) := ((rowsOf n m).length : Int)

theorem H_zero (m : Nat) : H 0 m = 1 := by simp [H,rowsOf]
theorem H_empty (n : Nat) : H (n+1) 0 = 0 := by simp [H,rowsOf]
theorem H_pascal (n m : Nat) : H (n+1) (m+1) = H n (m+1) + H (n+1) m := by
  simp [H,rowsOf]

/-- The usual binomial recurrence, using no division. -/
theorem H_step (n m : Nat) : ((n : Int)+1) * H (n+1) m =
    ((m : Int) + n) * H n m := by
  induction n generalizing m with
  | zero =>
    induction m with
    | zero => simp [H_empty]
    | succ m ih =>
      rw [H_pascal,H_zero,Int.natCast_succ]
      rw [H_zero] at ih
      grind
  | succ n hn =>
    induction m with
    | zero => simp [H_empty]
    | succ m ih =>
      have h := hn (m+1)
      simp only [Int.natCast_succ] at h ih ⊢
      rw [H_pascal (n+1),H_pascal n] at *
      grind

def atOnes (n m : Nat) (f : Row → Int) : Int :=
  ((rowsOf n m).map f).sum

private theorem split_perm (a n m : Nat) :
    ((rowsOf (a+n) m).flatMap (pairs a n)).Perm
      ((rowsOf a m).flatMap (fun u => (rowsOf n m).map (Prod.mk u))) := by
  have left : ((rowsOf (a+n) m).flatMap (pairs a n)).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun z _ => (pairs_spec _ _ _).1,?_⟩
    apply List.Pairwise.imp_of_mem _ (rowsOf_nodup (a+n) m)
    intro z z' hz hz' hne p hp p' hp' he
    subst p'
    have h := (((pairs_spec a n z).2 p).mp hp).2.2.1
    have h' := (((pairs_spec a n z').2 p).mp hp').2.2.1
    exact hne (((ordered_eq ((rowsOf_mem _ _ _).mp hz).2.1).mpr h).symm.trans
      ((ordered_eq ((rowsOf_mem _ _ _).mp hz').2.1).mpr h'))
  have right : ((rowsOf a m).flatMap (fun u => (rowsOf n m).map (Prod.mk u))).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun x _ => mapped_nodup (g:=Prod.snd) (rowsOf_nodup _ _) (by intros; rfl),?_⟩
    apply List.Pairwise.imp _ (rowsOf_nodup a m)
    intro x y hne p hp p' hp' he
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp'
    exact hne (congrArg Prod.fst he)
  apply (List.perm_ext_iff_of_nodup left right).mpr
  rintro ⟨x,y⟩
  simp only [List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨z,hz,hp⟩
    obtain ⟨_,_,hb⟩ := (rowsOf_mem _ _ _).mp hz
    obtain ⟨hx,hy,he,hx',hy'⟩ := ((pairs_spec _ _ _).2 _).mp hp
    refine ⟨x,(rowsOf_mem _ _ _).mpr ⟨hx,hx',?_⟩,y,(rowsOf_mem _ _ _).mpr ⟨hy,hy',?_⟩,rfl⟩
    · exact fun b h => hb _ (he.mem_iff.mp (List.mem_append_left _ h))
    · exact fun b h => hb _ (he.mem_iff.mp (List.mem_append_right _ h))
  · rintro ⟨x',hx,y',hy,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨xl,xw,xb⟩ := (rowsOf_mem _ _ _).mp hx
    obtain ⟨yl,yw,yb⟩ := (rowsOf_mem _ _ _).mp hy
    have hp := ordered_perm (x' ++ y')
    refine ⟨ordered (x' ++ y'),(rowsOf_mem _ _ _).mpr ⟨?_,ordered_weak _,?_⟩,
      ((pairs_spec _ _ _).2 _).mpr ⟨xl,yl,hp.symm,xw,yw⟩⟩
    · rw [hp.length_eq,List.length_append,xl,yl]
    · intro b hb
      exact (List.mem_append.mp (hp.mem_iff.mp hb)).elim (xb b) (yb b)

private theorem sum_perm {xs ys : List Int} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p with
  | nil => rfl
  | cons _ _ h => simp [h]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ p q => exact p.trans q

private theorem sum_flatMap {X Y : Type} (l : List X) (f : X → List Y) (g : Y → Int) :
    ((l.flatMap f).map g).sum = (l.map (fun x => ((f x).map g).sum)).sum := by
  induction l <;> simp_all

theorem atOnes_hTimes (a n m : Nat) (f : Row → Int) :
    atOnes (a+n) m (hTimes a n f) = H a m * atOnes n m f := by
  have he := sum_perm ((split_perm a n m).map (fun p => f p.2))
  rw [sum_flatMap,sum_flatMap] at he
  simp only [List.map_map,Function.comp_def,List.map_const',List.sum_replicate_int] at he
  exact he

def product (m : Nat) (s : Row) : Int := (s.map (fun a => H a m)).prod

theorem atOnes_hMonomial (s : Row) (m : Nat) :
    atOnes s.sum m (hMonomial s) = product m s := by
  induction s with
  | nil => simp [hMonomial,hSingle,product,atOnes,rowsOf]
  | cons a s ih =>
    cases s with
    | nil =>
      have h : ((rowsOf a m).map (hSingle a)) = (rowsOf a m).map (fun _ => (1 : Int)) := by
        apply List.map_congr_left
        intro z hz
        simp [hSingle,((rowsOf_mem _ _ _).mp hz).1]
      simp [product,hMonomial,atOnes,h,List.map_const',List.sum_replicate_int,H]
    | cons b s =>
      change atOnes _ _ (hTimes a (b::s).sum (hMonomial (b::s))) = _
      rw [List.sum_cons, atOnes_hTimes, ih]
      simp [product]

/-! ## Linear part at zero

The assertion means that the linear coefficient of N f(m) is c.
We retain a positive denominator d, so the proof uses only integers.
The same d must work simultaneously for all alphabet sizes.
-/
def Lead (N : Nat) (f : Nat → Int) (c : Int) : Prop :=
  ∃ d : Int, 0 < d ∧ ∀ m : Nat, ∃ q : Int, d * ((N:Int) * f m - c * m) = (m:Int)*m*q

theorem Lead.add {N : Nat} {f g : Nat → Int} {a b : Int}
    (h : Lead N f a) (k : Lead N g b) : Lead N (fun m => f m + g m) (a+b) := by
  obtain ⟨d,hd,h⟩ := h
  obtain ⟨e,he,k⟩ := k
  refine ⟨d*e,Int.mul_pos hd he,fun m => ?_⟩
  obtain ⟨x,hx⟩ := h m
  obtain ⟨y,hy⟩ := k m
  exact ⟨e*x+d*y,by grind⟩

theorem Lead.smul {N : Nat} {f : Nat → Int} {a : Int} (h : Lead N f a) (b : Int) :
    Lead N (fun m => b * f m) (b*a) := by
  obtain ⟨d,hd,h⟩ := h
  refine ⟨d,hd,fun m => ?_⟩
  obtain ⟨x,hx⟩ := h m
  exact ⟨b*x,by grind⟩

theorem H_lead (n : Nat) (hn : 0 < n) : Lead n (H n) 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨1,by decide,fun m => ⟨0,?_⟩⟩
      have := H_step 0 m
      rw [H_zero] at this
      simp at this
      simp [this]
    | succ n =>
      obtain ⟨d,hd,h⟩ := ih (Nat.succ_pos _)
      refine ⟨((n : Int)+1)*d,Int.mul_pos (by omega) hd,fun m => ?_⟩
      obtain ⟨q,hq⟩ := h m
      have hw := H_step (n+1) m
      refine ⟨d+((m:Int)+n+1)*q,?_⟩
      simp only [Int.natCast_succ] at hq hw ⊢
      grind

theorem H_linear_factor (a : Nat) (ha : 0 < a) :
    ∃ d : Int, 0 < d ∧ ∀ m : Nat, ∃ q : Int, d * H a m = (m : Int) * q := by
  obtain ⟨d,hd,h⟩ := H_lead a ha
  refine ⟨d*a,Int.mul_pos hd (by omega),fun m => ?_⟩
  obtain ⟨q,hq⟩ := h m
  exact ⟨d+m*q,by grind⟩

theorem product_lead (s : Row) (hs : Valid s) :
    Lead s.sum (fun m => product m s) (single s) := by
  match s with
  | [] => exact False.elim (hs.1 rfl)
  | [a] =>
    simpa [product,single] using H_lead a (hs.2 a (by simp))
  | a :: b :: t =>
    obtain ⟨d,hd,h⟩ := H_linear_factor a (hs.2 a (by simp))
    obtain ⟨e,he,k⟩ := H_linear_factor b (hs.2 b (by simp))
    refine ⟨d*e,Int.mul_pos hd he,fun m => ?_⟩
    obtain ⟨x,hx⟩ := h m
    obtain ⟨y,hy⟩ := k m
    refine ⟨(↑(a::b::t).sum : Int)*x*y*product m t,?_⟩
    have hp : product m (a::b::t) = H a m * (H b m * product m t) := by simp [product]
    simp only [hp,show single (a::b::t)=0 by simp [single]]
    grind

/-- Two integral descriptions of the linear term agree, even if the
denominators and quadratic remainders differ. -/
theorem Lead.unique {N : Nat} {f : Nat → Int} {a b : Int}
    (h : Lead N f a) (k : Lead N f b) : a=b := by
  obtain ⟨d,hd,h⟩ := h
  obtain ⟨e,he,k⟩ := k
  let m := (d*e*(a-b)).natAbs + 1
  obtain ⟨x,hx⟩ := h m
  obtain ⟨y,hy⟩ := k m
  have hm : (m:Int) ≠ 0 := by unfold m; omega
  have dv : (m:Int) ∣ d*e*(a-b) := by
    refine ⟨d*y-e*x,Int.eq_of_mul_eq_mul_left hm ?_⟩
    grind
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv (by unfold m; omega)
  have hz' := (Int.mul_eq_zero.mp hz).resolve_left (Int.ne_of_gt (Int.mul_pos hd he))
  omega

private theorem atOnes_add (n m : Nat) (f g : Row → Int) :
    atOnes n m (fun z => f z + g z) = atOnes n m f + atOnes n m g := by
  unfold atOnes
  induction rowsOf n m <;> simp_all <;> omega

private theorem atOnes_scale (n m : Nat) (c : Int) (f : Row → Int) :
    atOnes n m (fun z => c * f z) = c * atOnes n m f := by
  unfold atOnes
  induction rowsOf n m <;> simp_all [Int.mul_add]

theorem atOnes_lead (s : Row) (hs : Valid s) :
    Lead s.sum (fun m => atOnes s.sum m (hMonomial s)) (single s) := by
  simp only [atOnes_hMonomial]
  exact product_lead s hs

/-- Evaluation of a homogeneous linear combination of products detects
the coefficient of the one-part product. This holds for arbitrary lists
of indices, even with repeated or permuted terms. -/
theorem combination_lead {X : Type} (xs : List X) (s : X → Row) (c : X → Int)
    (N : Nat) (hv : ∀ x ∈ xs, Valid (s x)) (hn : ∀ x ∈ xs, (s x).sum = N) :
    Lead N (fun m => atOnes N m (fun z => (xs.map (fun x => c x * hMonomial (s x) z)).sum))
      (xs.map fun x => c x * single (s x)).sum := by
  induction xs with
  | nil =>
    refine ⟨1,by decide,fun m => ⟨0,?_⟩⟩
    simp [atOnes,List.map_const',List.sum_replicate_int]
  | cons x xs ih =>
    have hx := atOnes_lead (s x) (hv x (by simp))
    rw [hn x (by simp)] at hx
    have ht := ih (fun v h => hv _ (List.mem_cons_of_mem _ h))
      (fun v h => hn _ (List.mem_cons_of_mem _ h))
    simp only [List.map_cons,List.sum_cons,atOnes_add,atOnes_scale]
    exact (hx.smul (c x)).add ht

theorem coarsening_lead (w : Word) :
    Lead (w.length+1) (fun m => atOnes (w.length+1) m (coarseningSum w)) (singleCoeff w) := by
  apply combination_lead (cutSubsets w) decode (ribbonCoeff w) _ (fun v _ => decode_valid v)
  intro v hv
  rw [decode_sum, ((mask_iff _ _).mp (mem_cutSubsets.mp hv)).1]

theorem ribbon_lead (s : Row) (hs : Valid s) :
    Lead s.sum (fun m => atOnes s.sum m (fun z => (coeff ribbon s z : Int)))
      ((-1 : Int)^(s.length-1)) := by
  have h := coarsening_lead (word s)
  rw [word_size hs,singleCoeff_word hs] at h
  simp only [coeff_coarsening _ hs]
  exact h

/-- A sum of two ribbons of fixed weight never equals a ribbon. -/
theorem no_ribbon_sum {α β γ : Row} (ha : Valid α) (hb : Valid β) (hc : Valid γ)
    (hs : α.sum = γ.sum) (ht : β.sum = γ.sum) :
    ¬ (∀ z, coeff ribbon α z = coeff ribbon β z + coeff ribbon γ z) := by
  intro h
  have a := ribbon_lead α ha
  have b := ribbon_lead β hb
  have c := ribbon_lead γ hc
  rw [hs] at a
  rw [ht] at b
  simp only [h, Int.natCast_add, atOnes_add] at a
  have he := a.unique (b.add c)
  have sign (n : Nat) : (-1 : Int)^n = 1 ∨ (-1 : Int)^n = -1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Int.pow_succ]; rcases ih with e|e <;> simp [e]
  have sa := sign (α.length - 1)
  have sb := sign (β.length - 1)
  have sc := sign (γ.length - 1)
  omega

end Hook

/-- Tom, Proposition 3.7. No ribbon difference is a straight hook. -/
theorem no_hook {α β : Row} {a d : Nat} (h : Legal α β (a :: ones d)) :
    ¬ Near α β (a :: ones d) := by
  intro he
  have hv : Valid (a :: ones d) := ⟨by simp,h.shape.1⟩
  apply Hook.no_ribbon_sum h.left_valid h.right_valid hv h.left_size h.right_size
  intro z
  rw [he z,hook_coeff]

theorem tom_no_hook {α β : Row} {a d : Nat} (h : Legal α β (a :: ones d)) :
    ¬ TomNear α β (a :: ones d) := by
  rw [near_iff]
  exact no_hook h

/-- Uniform form of Proposition 3.7, including one-row targets. -/
theorem Near.second_lower {α β ν : Row} (he : Near α β ν) (hl : Legal α β ν) :
    2 ≤ second ν := by
  cases ν with
  | nil =>
    have h := word_size hl.left_valid
    rw [hl.left_size,List.sum_nil] at h
    omega
  | cons a t =>
    apply Nat.le_of_not_gt
    intro h
    have ht : t = ones t.length := by
      apply List.eq_replicate_of_mem
      intro y hy
      have pos := hl.shape.1 y (List.mem_cons_of_mem _ hy)
      cases t with
      | nil => simp at hy
      | cons b t =>
        change b < 2 at h
        have hb := (List.pairwise_cons.mp (List.pairwise_cons.mp hl.shape.2).2).1
        rcases List.mem_cons.mp hy with rfl|hy
        · omega
        · have := hb _ hy
          omega
    generalize hn : t.length = d at ht
    rw [ht] at he hl
    exact no_hook hl he

/-- The remaining targets in Tom's first classification have two parts
at least two, with an arbitrary tail of ones. -/
theorem Near.shape31 {α β ν : Row} (he : Near α β ν) (hl : Legal α β ν)
    (hc : third ν ≤ 1) :
    ∃ a b d, 2 ≤ b ∧ b ≤ a ∧ ν = [a,b] ++ ones d := by
  have hs := he.second_lower hl
  match ν with
  | [] | [_] => simp [second] at hs
  | a :: b :: t =>
    have hab := (List.pairwise_cons.mp hl.shape.2).1 b (by simp)
    refine ⟨a,b,t.length,hs,hab,?_⟩
    have ht : t = ones t.length := by
      apply List.eq_replicate_of_mem
      intro y hy
      have pos := hl.shape.1 y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))
      cases t with
      | nil => simp at hy
      | cons c t =>
        change c ≤ 1 at hc
        have htail := (List.pairwise_cons.mp (List.pairwise_cons.mp hl.shape.2).2).2
        rcases List.mem_cons.mp hy with rfl|hy
        · omega
        · have := (List.pairwise_cons.mp htail).1 _ hy
          omega
    exact congrArg (fun u => a::b::u) ht

end Tom41.Tableaux
