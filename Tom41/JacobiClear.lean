import Tom41.JacobiPaths

/-! # The uncancelled path families are precisely straight tableaux -/

namespace Tom41.Jacobi
open Tableaux Diagram

@[simp] theorem starts_length (ν : Row) : (starts ν).length = ν.length := by
  simp [starts]

@[simp] theorem ends_length (ν : Row) : (ends ν).length = ν.length := by
  simp [ends]

theorem starts_desc (ν : Row) : (starts ν).Pairwise (· > ·) :=
  List.pairwise_reverse.mpr List.pairwise_lt_range

theorem starts_nodup (ν : Row) : (starts ν).Nodup :=
  (starts_desc ν).imp (fun h => Nat.ne_of_gt h)

theorem starts_cons (a : Nat) (t : Row) : starts (a::t) = t.length :: starts t := by
  simp [starts,List.range_succ]

theorem ends_cons (a : Nat) (t : Row) : ends (a::t) = (a+t.length) :: ends t := by
  simp [ends,starts_cons]

private theorem desc_step {x y : Nat} {s : Row}
    (h : x > y) (hs : (y::s).Pairwise (· > ·)) : (x::y::s).Pairwise (· > ·) := by
  refine List.pairwise_cons.mpr ⟨?_,hs⟩
  intro z hz
  rcases List.mem_cons.mp hz with rfl|hz
  · exact h
  · exact Nat.lt_trans ((List.pairwise_cons.mp hs).1 z hz) h

theorem ends_desc {ν : Row} (h : ν.Pairwise (· ≥ ·)) :
    (ends ν).Pairwise (· > ·) := by
  induction ν with
  | nil => simp [ends]
  | cons x t ih =>
    rw [ends_cons]
    cases t with
    | nil => simp [ends]
    | cons y t =>
      have u := ih (List.pairwise_cons.mp h).2
      have v := (List.pairwise_cons.mp h).1 y (by simp)
      rw [ends_cons] at u ⊢
      exact desc_step (by simp;omega) u

private theorem no_lower {a m : Nat} {t : Row} (ht : Weak (a::t))
    (ha : m ≤ a) : low m t = [] := by
  refine List.filter_eq_nil_iff.mpr ?_
  intro b hb
  have := (List.pairwise_cons.mp ht).1 b hb
  simp; omega

/-- At each height m, every entry in the lower row at most m must be
paired with an entry in the upper row strictly less than m. -/
theorem strict_rows {u v : Row} (hu : Weak u) (hv : Weak v) (hl : v.length ≤ u.length) :
    ltZip u v = true ↔ ∀ m, (low (m+1) v).length ≤ (low m u).length := by
  induction u generalizing v with
  | nil =>
    have : v = [] := by simpa using hl
    subst v
    simp [ltZip,low]
  | cons x u ih =>
    cases v with
    | nil => simp [ltZip,low]
    | cons y v =>
      have e := ih (List.pairwise_cons.mp hu).2 (List.pairwise_cons.mp hv).2 (by simpa using hl)
      have aux (a m : Nat) (s : Row) : low m (a::s) =
          if a < m then a :: low m s else low m s := by simp [low,List.filter_cons]
      rw [ltZip,Bool.and_eq_true,decide_eq_true_eq,e]
      constructor
      · rintro ⟨h,h'⟩ m
        rw [aux,aux]
        by_cases hy : y < m+1
        · rw [ite_eq_left hy,ite_eq_left (show x<m by omega)]
          simpa using h' m
        · rw [ite_eq_right hy,no_lower hv (show m+1 ≤ y by omega)]
          simp
      · intro h
        have hx : x < y := by
          have t := h y
          rw [aux,aux,ite_eq_left (Nat.lt_succ_self y)] at t
          by_cases hxy : x < y
          · exact hxy
          · rw [ite_eq_right hxy,no_lower hu (show y ≤ x by omega)] at t
            simp at t
        refine ⟨hx,?_⟩
        intro m
        by_cases hy : y < m+1
        · have e := h m
          rw [aux,aux,ite_eq_left hy,ite_eq_left (show x < m by omega)] at e
          simpa using e
        · rw [no_lower hv (show m+1 ≤ y by omega)]
          simp

private theorem clear_pair (p q : Path) (t : Family) :
    Clear (p::q::t) ↔ (∀ m, stage m p > stage (m+1) q) ∧ Clear (q::t) := by
  simp only [Clear,safe_cons,forall_and]

theorem clear_origins {t : Family} (h : Clear t) : (origins t).Pairwise (· > ·) := by
  induction t with
  | nil => simp [origins]
  | cons p t ih =>
    cases t with
    | nil => simp [origins]
    | cons q t =>
      obtain ⟨he,ht⟩ := (clear_pair p q t).mp h
      have hm := stage_mono q 0
      have h₀ := he 0
      rw [stage_zero] at hm h₀
      exact desc_step (show p.1 > q.1 by omega) (ih ht)

theorem clear_identity {ν : Row} {t : Family} (h : Clear t)
    (p : (origins t).Perm (starts ν)) : origins t = starts ν :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ a b => Nat.le_antisymm (Nat.le_of_lt b)
    (Nat.le_of_lt a)) (clear_origins h) (starts_desc _) p

theorem clear_columns {t : Family} (ho : Ordered t)
    (hd : (finalPos t).Pairwise (· > ·))
    (hs : origins t = (List.range t.length).reverse) :
    Clear t ↔ cols straight (labels t) = true := by
  induction t with
  | nil => exact iff_of_true (fun _ => rfl) rfl
  | cons p t ih =>
    cases t with
    | nil => exact iff_of_true (fun _ => rfl) rfl
    | cons q t =>
      have h₁ : p.1 = (q::t).length ∧ origins (q::t) = (List.range (q::t).length).reverse := by
        rw [List.length_cons,List.range_succ,List.reverse_append] at hs
        exact List.cons.inj hs
      have h₂ : q.1 = t.length := by
        have h := h₁.2
        rw [List.length_cons,List.range_succ,List.reverse_append] at h
        exact (List.cons.inj h).1
      have h₃ : p.1 = q.1+1 := by rw [h₁.1,h₂]; rfl
      have ho' := (ordered_cons.mp ho).2
      have hd' : (finalPos (q::t)).Pairwise (· > ·) := (List.pairwise_cons.mp hd).2
      have hg : finish p > finish q := (List.pairwise_cons.mp hd).1 _ (by simp)
      have hlen : q.2.length ≤ p.2.length := by unfold finish at hg;omega
      have e := strict_rows (ordered_cons.mp ho).1 (ordered_cons.mp ho').1 hlen
      have hc : cols straight (labels (p::q::t)) = true ↔
          ltZip p.2 q.2 = true ∧ cols straight (labels (q::t)) = true := by
        simp [cols,labels,offset]
      rw [clear_pair,ih ho' hd' h₁.2,hc,e]
      apply and_congr_left
      intro _
      apply forall_congr'
      intro m
      unfold stage
      omega

private theorem separated_of_desc (s : Row) (h : s.Pairwise (· > ·)) :
    separated s s.tail = true := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    cases s with
    | nil => rfl
    | cons b s =>
      have hs := ih (List.pairwise_cons.mp h).2
      have h₁ := (List.pairwise_cons.mp h).1 b (by simp)
      change (decide (a > b) && separated (b::s) s) = true
      rw [decide_eq_true h₁]
      exact hs

private theorem entry_bound {x : Nat} {s : Row} (h : x ∈ s) : x ≤ s.sum := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · have := ih h;omega

theorem safe_high {t : Family} {w : Row} (h : (content t).Perm w)
    (hd : (finalPos t).Pairwise (· > ·)) :
    ∀ i, w.sum+1 ≤ i → safe i t = true := by
  intro i hi
  have e (j : Nat) (hj : w.sum+1 ≤ j) : positions j t = finalPos t := by
    apply List.map_congr_left
    intro p hp
    apply stage_final
    intro a ha
    have hm : a ∈ content t := List.mem_flatten.mpr
      ⟨p.2,List.mem_map.mpr ⟨p,hp,rfl⟩,ha⟩
    have := entry_bound (h.subset hm)
    omega
  rw [safe,e _ hi,e _ (by omega)]
  exact separated_of_desc _ hd
end Tom41.Jacobi
