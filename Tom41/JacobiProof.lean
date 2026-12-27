import Tom41.JacobiClear

/-!
# Jacobi–Trudi for all straight shapes

For a fixed content the signed expansion enumerates path families.
The involution in JacobiPaths cancels each family with a collision.
JacobiClear identifies the survivors with the original straight tableaux.
-/

namespace Tom41.Jacobi
open Tableaux Tableaux.HIndep Diagram Descent Leading

def columns (ν : Row) := (signed (starts ν)).filter (fun p => allowed (ends ν) p.2)

def group (ν w : Row) (p : Int × Row) : List Family :=
  (hGrids (entries (ends ν) p.2) w).map (p.2.zip ·)

def families (ν w : Row) : List Family := (columns ν).flatMap (group ν w)

def weight (t : Family) : Int := (-1)^inv (origins t)

structure System (ν w : Row) (t : Family) : Prop where
  source : (origins t).Perm (starts ν)
  target : finalPos t = ends ν
  order : Ordered t
  letters : (content t).Perm w

private theorem gr_mem {s w : Row} {g : Grid} :
    g ∈ hGrids s w ↔ (g.map List.length = s ∧ g.flatten.Perm w) ∧ rows g = true := by
  rw [hGrids,List.mem_filter,(grids_spec _ _).2]

theorem ord_rows {t : Family} : Ordered t ↔ rows (labels t) = true := by
  simp [Ordered,Weak,rows,List.all_eq_true,labels]

private theorem displacement (t : Family) (e : Row) (h : e.length = t.length) :
    finalPos t = e ↔ allowed e (origins t) = true ∧
      (labels t).map List.length = entries e (origins t) := by
  induction t generalizing e with
  | nil =>
    have : e = [] := by simpa using h
    subst e; exact iff_of_true rfl ⟨rfl,rfl⟩
  | cons p t ih =>
    cases e with
    | nil => simp at h
    | cons n e =>
      have ht : e.length = t.length := by simpa using h
      change finish p :: finalPos t = n :: e ↔
        (decide (p.1 ≤ n) && allowed e (origins t)) = true ∧
        p.2.length :: (labels t).map List.length = (n-p.1) :: entries e (origins t)
      simp only [List.cons.injEq,ih _ ht,Bool.and_eq_true,decide_eq_true_eq,finish]
      constructor
      · rintro ⟨h₁,h₂,h₃⟩; exact ⟨⟨by omega,h₂⟩,by omega,h₃⟩
      · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩; exact ⟨by omega,h₂,h₄⟩

private theorem diagonal (ν : Row) :
    allowed (ends ν) (starts ν) = true ∧ entries (ends ν) (starts ν) = ν := by
  induction ν with
  | nil => exact ⟨rfl,rfl⟩
  | cons x ν ih =>
    rw [ends_cons,starts_cons]
    change (decide (ν.length ≤ x + ν.length) && allowed (ends ν) (starts ν)) = true ∧
      (x+ν.length-ν.length) :: entries (ends ν) (starts ν) = x::ν
    rw [ih.1,ih.2,decide_eq_true (by omega),Nat.add_sub_cancel]
    exact ⟨rfl,rfl⟩

private theorem column_spec {ν : Row} {p : Int × Row} (hp : p ∈ columns ν) :
    p.2.Perm (starts ν) ∧ (p.1 = (-1 : Int)^inv p.2) ∧ allowed (ends ν) p.2 = true := by
  obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hp
  exact ⟨signed_perm h₁,signed_value (starts_desc ν) h₁,h₂⟩

private theorem gr_zip {ν w : Row} {p : Int × Row} {g : Grid} (hp : p ∈ columns ν)
    (hg : g ∈ hGrids (entries (ends ν) p.2) w) :
    origins (p.2.zip g) = p.2 ∧ labels (p.2.zip g) = g := by
  have h₁ := (column_spec hp).1.length_eq
  have h₂ := congrArg List.length (gr_mem.mp hg).1.1
  simp [entries] at h₁ h₂
  exact ⟨List.map_fst_zip (by omega),List.map_snd_zip (by omega)⟩

private theorem group_source {ν w : Row} {p : Int × Row} {t : Family}
    (hp : p ∈ columns ν) (ht : t ∈ group ν w p) :
    origins t = p.2 := by
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ht
  exact (gr_zip hp hg).1

theorem families_nodup (ν w : Row) : (families ν w).Nodup := by
  have hc : (columns ν).Nodup := (signed_unique (starts_nodup ν)).filter _
  apply nodup_flat hc
  · intro p hp
    exact mapped_nodup (g:=labels) ((grids_spec _ _).1.filter _) (fun _ hg => (gr_zip hp hg).2)
  · intro p hp q hq t ht ht'
    have e := (group_source hp ht).symm.trans (group_source hq ht')
    exact Prod.ext (by rw [(column_spec hp).2.1,(column_spec hq).2.1,e]) e

theorem mem_families {ν w : Row} {t : Family} :
    t ∈ families ν w ↔ System ν w t := by
  rw [families,List.mem_flatMap]
  constructor
  · rintro ⟨p,hp,ht⟩
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ht
    obtain ⟨hs,hl⟩ := gr_zip hp hg
    obtain ⟨⟨he,hc⟩,hw⟩ := gr_mem.mp hg
    obtain ⟨hv,_,ha⟩ := column_spec hp
    refine ⟨by rw [hs]; exact hv,?_,ord_rows.mpr (by rw [hl];exact hw),
      by rw [content,hl];exact hc⟩
    have hlen := congrArg List.length hs
    have hpen := hv.length_eq
    rw [origins,List.length_map] at hlen
    rw [starts_length] at hpen
    rw [displacement _ _ (by rw [ends_length,hlen,hpen]),hs,hl]
    exact ⟨ha,he⟩
  · intro sys
    have ht := sys.source.length_eq
    rw [origins,List.length_map,starts_length] at ht
    obtain ⟨ha,he⟩ := (displacement t (ends ν) (by rw [ends_length,ht])).mp sys.target
    obtain ⟨ε,hε⟩ := signed_complete sys.source
    exact ⟨(ε,origins t),List.mem_filter.mpr ⟨hε,ha⟩,List.mem_map.mpr
      ⟨labels t,gr_mem.mpr ⟨⟨he,sys.letters⟩,ord_rows.mp sys.order⟩,
        (List.zip_of_prod rfl rfl).symm⟩⟩

theorem trim_H (s w : Row) : hMonomial (trim s) w = hMonomial s w := by
  simpa [down,List.map_map,Function.comp_def] using (down_H (s.map Nat.succ) w).symm

private theorem sum_flat {X Y : Type} (xs : List X) (f : X → List Y) (g : Y → Int) :
    total (xs.flatMap f) g = total xs (fun x => total (f x) g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,tot_cons,← ih]
    simp [total]

theorem expansion_weight (ν w : Row) :
    evaluate (expansion ν) (fun s => hMonomial s w) = total (families ν w) weight := by
  rw [families,sum_flat]
  have he : evaluate (expansion ν) (fun s => hMonomial s w) =
      total (columns ν) (fun p => p.1 * hMonomial (trim (entries (ends ν) p.2)) w) := by
    simp [evaluate,expansion,columns,total,List.map_map,Function.comp_def]
  rw [he]
  apply tot_congr
  intro p hp
  rw [trim_H,hMonomial_eq_grids,← tot_one,← tot_mul]
  unfold group
  rw [total,total,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro g hg
  simp only [Function.comp_def,weight,(gr_zip hp hg).1,Int.mul_one]
  exact (column_spec hp).2.1

/-- A family without collisions corresponds to a unique straight
semistandard tableau, with the original content. -/
theorem survivor {ν w : Row} (hp : Partition ν) (t : Family) :
    (t ∈ families ν w ∧ Clear t) ↔
    (origins t = starts ν ∧ labels t ∈ fillings straight ν w) := by
  rw [mem_families]
  have aux (h : origins t = starts ν) :
      (ends ν).length = t.length ∧ origins t = (List.range t.length).reverse := by
    have hl := congrArg List.length h
    rw [origins,List.length_map,starts_length] at hl
    exact ⟨by rw [ends_length,hl],by rw [h,hl];rfl⟩
  constructor
  · rintro ⟨sys,hc⟩
    have h := clear_identity hc sys.source
    obtain ⟨h₁,h₂⟩ := aux h
    have d := ((displacement _ _ h₁).mp sys.target).2
    rw [h,(diagonal ν).2] at d
    have col := (clear_columns sys.order (by rw [sys.target];exact ends_desc hp.2) h₂).mp hc
    exact ⟨h,List.mem_filter.mpr ⟨(grids_spec _ _).2 _ |>.mpr ⟨d,sys.letters⟩,
      by rw [valid,Bool.and_eq_true]; exact ⟨ord_rows.mp sys.order,col⟩⟩⟩
  · rintro ⟨h,hf⟩
    obtain ⟨h₁,h₂⟩ := aux h
    obtain ⟨hg,hv⟩ := List.mem_filter.mp hf
    obtain ⟨he,hc⟩ := ((grids_spec _ _).2 _).mp hg
    rw [valid,Bool.and_eq_true] at hv
    obtain ⟨hw,hcol⟩ := hv
    have ho := ord_rows.mpr hw
    have hd : finalPos t = ends ν := by
      rw [displacement _ _ h₁,h,he,(diagonal ν).2]
      exact ⟨(diagonal ν).1,rfl⟩
    exact ⟨⟨by rw [h],hd,ho,hc⟩,(clear_columns ho (by rw [hd];exact ends_desc hp.2) h₂).mpr hcol⟩

private theorem total_perm {X : Type} {xs ys : List X} (h : xs.Perm ys) (f : X → Int) :
    total xs f = total ys f := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [tot_cons,tot_cons,ih]
  | swap => simp only [tot_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem cancel {X : Type} {xs : List X} (hd : xs.Nodup)
    (g : X → X) (f : X → Int)
    (h : ∀ x ∈ xs, g x ∈ xs ∧ g (g x) = x ∧ f (g x) = -f x) :
    total xs f = 0 := by
  have hd' := mapped_nodup (f:=g) (g:=g) hd (fun x hx => (h x hx).2.1)
  have hp : (xs.map g).Perm xs := by
    apply (List.perm_ext_iff_of_nodup hd' hd).mpr
    intro x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact (h y hy).1
    · intro hx
      exact List.mem_map.mpr ⟨g x,(h x hx).1,(h x hx).2.1⟩
  have e : total xs f = -total xs f := by
    rw [← tot_neg,← total_perm hp f]
    simp only [total,List.map_map]
    exact congrArg List.sum (List.map_congr_left (fun x hx => (h x hx).2.2))
  omega

private theorem sign_reversing {ν w : Row} (hp : Partition ν) {t : Family}
    (ht : t ∈ families ν w) (hb : ¬Clear t) :
    let u := exchange (w.sum+1) t
    u ∈ families ν w ∧ ¬Clear u ∧ exchange (w.sum+1) u = t ∧ weight u = -weight t := by
  have sys := mem_families.mp ht
  have hd : (finalPos t).Pairwise (· > ·) := by rw [sys.target];exact ends_desc hp.2
  obtain ⟨r,b,f,_⟩ := exchange_spec (w.sum+1) t sys.order (safe_high sys.letters hd) hb
  exact ⟨mem_families.mpr ⟨r.flip.perm.trans sys.source,r.shape.trans sys.target,
      r.ord,r.weight.trans sys.letters⟩,b,f,r.flip.sign (sys.source.symm.nodup (starts_nodup _))⟩

theorem count_families (ν w : Row) (hp : Partition ν) :
    total (families ν w) weight = (coeff straight ν w : Int) := by
  classical
  let good := (families ν w).filter (fun t => decide (Clear t))
  let bad := (families ν w).filter (fun t => !decide (Clear t))
  have hd : good.Nodup := (families_nodup _ _).filter _
  have he : bad.Nodup := (families_nodup _ _).filter _
  have hg (t : Family) : t ∈ good ↔ origins t = starts ν ∧ labels t ∈ fillings straight ν w := by
    simpa only [good,List.mem_filter,decide_eq_true_eq] using survivor (w:=w) hp t
  have hb (t : Family) : t ∈ bad ↔ t ∈ families ν w ∧ ¬ Clear t := by simp [bad]
  have zero : total bad weight = 0 := by
    apply cancel he (exchange (w.sum+1))
    intro t ht
    obtain ⟨h₁,h₂⟩ := (hb t).mp ht
    obtain ⟨h₃,h₄,h₅,h₆⟩ := sign_reversing hp h₁ h₂
    exact ⟨(hb _).mpr ⟨h₃,h₄⟩,h₅,h₆⟩
  have pos : total good weight = (good.length : Int) := by
    rw [← tot_one]
    apply tot_congr
    intro t h
    simp [weight,((hg t).mp h).1,inv_desc (starts_desc _)]
  have bij : good.length = (fillings straight ν w).length := by
    apply same_count hd (fillings_spec _ _ _).1 labels (fun g => (starts ν).zip g)
    · intro t ht
      obtain ⟨h₁,h₂⟩ := (hg t).mp ht
      exact ⟨h₂,(List.zip_of_prod h₁ rfl).symm⟩
    · intro g h
      have e := ((grids_spec _ _).2 _ |>.mp (List.mem_filter.mp h).1).1
      have hl := congrArg List.length e
      rw [List.length_map] at hl
      have h₁ : origins ((starts ν).zip g) = starts ν :=
        List.map_fst_zip (by simp [hl])
      have h₂ : labels ((starts ν).zip g) = g := List.map_snd_zip (by simp [hl])
      exact ⟨(hg _).mpr ⟨h₁,by rwa [h₂]⟩,h₂⟩
  have p : (good ++ bad).Perm (families ν w) := List.filter_append_perm _ _
  rw [← total_perm p]
  have e : total (good ++ bad) weight = total good weight + total bad weight := by simp [total]
  rw [e,pos,zero,Int.add_zero,bij]
  rfl

/-- Coefficient form of the Jacobi–Trudi formula, with the usual
convention h_0 = 1 and h_n = 0 for negative n. -/
theorem jacobi_trudi (ν : Row) (hp : Partition ν) (w : Row) :
    evaluate (expansion ν) (fun s => hMonomial s w) = (tomCoeff straight ν w : Int) := by
  rw [expansion_weight,count_families _ _ hp,tom_eq_coeff]

theorem represents (ν : Row) (hp : Partition ν) :
    Leading.Represents ν (expansion ν) := by
  refine ⟨?_,jacobi_trudi ν hp⟩
  intro p h
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp h
  exact fun n hn => by
    have := (List.mem_filter.mp hn).2
    simp at this
    omega

end Tom41.Jacobi
