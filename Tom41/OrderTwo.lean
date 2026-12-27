import Tom41.SameRows

/-! # Tom 3.11, the second multiset and case (3.5)

Mark a single part to determine the common opposite end, then compare
one-merge terms preserving all singleton rows. This handles coincidences
among the three nonsingletons without any LR coefficient hypotheses.
-/
namespace Tom41.Tableaux.OrderTwo
open Cut Diagram Families Duality Distinct SameRows

def form (x y z d : Nat) : Row := [x] ++ ones d ++ [y,z]

theorem perm_form (x y z d : Nat) : (form x y z d).Perm (x :: z :: y :: ones d) := by
  apply List.Perm.cons
  exact List.perm_append_comm.trans (List.Perm.swap _ _ _)

theorem vform {x y z : Nat} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (d : Nat) :
    Valid (form x y z d) := by
  refine ⟨by simp [form],?_⟩
  intro i hi
  simp [form,ones,List.mem_replicate] at hi
  omega

private theorem unroll {s : Row} {n : Nat} (h : AtEnd n s) (hl : 2 ≤ s.length) :
    ∃ t u, Oriented s (n :: (t ++ [u])) := by
  have aux (a : Row) (e : a.headD 0 = n) (l : 2 ≤ a.length) : ∃ t u, a = n :: (t ++ [u]) := by
    cases a with
    | nil => simp at l
    | cons b a =>
      rcases List.eq_nil_or_concat a with rfl|⟨t,u,ht⟩
      · simp at l
      exact ⟨t,u,by simp [ht,List.concat_eq_append,show b = n from e]⟩
  rcases h with h|h
  · obtain ⟨t,u,e⟩ := aux _ h hl
    exact ⟨t,u,Or.inl e⟩
  · obtain ⟨t,u,e⟩ := aux _ h (by simpa using hl)
    exact ⟨t,u,Or.inr (List.reverse_eq_iff.mp e)⟩

private theorem edge_transfer {s t u v : Row} (hs : Valid s) (ht : Valid t)
    (hu : Valid u) (hv : Valid v) (p : s.Perm t) (q : s.Perm u) (r : s.Perm v)
    (h : SameDiff s t u v) (n : Nat) :
    edgeCount n s - edgeCount n t = edgeCount n u - edgeCount n v := by
  let f := loss n s.length (s.count n)
  have aux (a : Row) (ha : Valid a) (e : s.Perm a) :
      testRibbon f (word a) = edgeCount n a - 2 * Ends.mark n s := by
    unfold f Ends.mark
    rw [e.length_eq,e.count_eq]
    exact loss_formula n ha
  have e := diff_test hs ht hu hv h f (fun _ _ g => by simp [f,loss,g.length_eq,g.count_eq])
  rw [aux _ hs (.refl _),aux _ ht p,aux _ hu q,aux _ hv r] at e
  omega

private theorem edge_form (x y z d n : Nat) :
    edgeCount n (form x y z d) = Ends.delta n x + Ends.delta n z := by
  simp [edgeCount,form]

private theorem counter {x y z d u v : Nat} {s t : Row}
    (h : ∀ n, edgeCount n (x :: (s ++ [u])) - edgeCount n (y :: (t ++ [v])) =
      edgeCount n (form x y z d) - edgeCount n (form y x z d)) : u = v := by
  have e := h u
  rw [edge_form,edge_form] at e
  simp [edgeCount,Ends.delta] at e
  split at e <;> split at e <;> split at e <;> omega

private theorem count_formula {k x z : Nat} (hk : 0 < k)
    (s : Row) (hs : Valid (x :: (s ++ [z]))) :
    Ends.signedCount k (x :: (s ++ [z])) =
      (-1 : Int)^(s.length+1) *
      (Ends.delta k (x+s.sum+z) - Ends.delta k (s.sum+z) -
        Ends.delta k (x+s.sum) + Ends.delta k s.sum) := by
  exact Ends.signedCount_ends hk (hs.2 _ (by simp)) (hs.2 _ (by simp)) _
    (fun n hn => hs.2 _ (by simp [hn]))



private theorem perm_sum {a b : Row} (p : a.Perm b) : a.sum = b.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem opposite {x y z d u : Nat} {s t : Row}
    (hxy : x ≠ y)
    (hs : Valid (x :: (s ++ [u]))) (ht : Valid (y :: (t ++ [u])))
    (hg : Valid (form x y z d)) (hd : Valid (form y x z d))
    (ps : (x :: (s ++ [u])).Perm (form x y z d))
    (pt : (y :: (t ++ [u])).Perm (form y x z d))
    (h : SameDiff (x :: (s ++ [u])) (y :: (t ++ [u])) (form x y z d) (form y x z d)) :
    u = z := by
  have hy := ht.2 y (by simp)
  have hk : 0 < y+d := by omega
  have p₁ := perm_sum ps.cons_inv
  have p₂ := perm_sum pt.cons_inv
  have l₁ := ps.length_eq
  have l₂ := pt.length_eq
  simp [form,ones,List.sum_replicate_nat] at p₁ p₂ l₁ l₂
  have e := diff_test hs ht hg hd h (Ends.mark (y+d))
    (fun _ _ p => congrArg Int.ofNat (p.count_eq _))
  change Ends.signedCount _ _ - Ends.signedCount _ _ =
    Ends.signedCount _ _ - Ends.signedCount _ _ at e
  have h₁ : form x y z d = x :: ((ones d ++ [y]) ++ [z]) := by simp [form]
  have h₂ : form y x z d = y :: ((ones d ++ [x]) ++ [z]) := by simp [form]
  rw [h₁] at hg e
  rw [h₂] at hd e
  rw [count_formula hk _ hs,count_formula hk _ ht,count_formula hk _ hg,count_formula hk _ hd] at e
  simp only [ones,List.length_append,List.length_cons,List.length_nil,List.length_replicate,
    List.sum_append,List.sum_replicate_nat,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.mul_one] at e
  rw [show s.length = d+1 by omega,show t.length = d+1 by omega,← Int.mul_sub,← Int.mul_sub] at e
  have eq := Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero (by decide : (-1:Int) ≠ 0)) e
  rw [show x+s.sum+u = y+t.sum+u by omega,show x+s.sum = y+t.sum by omega,
      show x+(d+y)+z = y+(d+x)+z by omega,show x+(d+y) = y+(d+x) by omega,
      show s.sum+u = d+y+z by omega,show t.sum+u = d+x+z by omega,
      show Ends.delta (y+d) (d+y) = 1 from ite_eq_left (by omega),
      show Ends.delta (y+d) (d+x) = 0 from ite_eq_right (by omega)] at eq
  have hp : 0 ≤ Ends.delta (y+d) t.sum := by unfold Ends.delta; split <;> omega
  by_cases hx : s.sum = y+d
  · omega
  · rw [show Ends.delta (y+d) s.sum = 0 from ite_eq_right hx] at eq
    omega

def pair (m i j : Nat) : Int := if 2 ≤ i ∧ 2 ≤ j ∧ i+j = m then 1 else 0

def merge (s : Row) (m : Nat) (t : Row) : Int :=
  if t.length+1 = s.length ∧ t.count 1 = s.count 1 ∧ s.count m < t.count m then 1 else 0

theorem merge_formula (m : Nat) {s : Row} (hs : Valid s) :
    testRibbon (merge s m) (word s) = -adj (pair m) s := by
  apply one_merge _ hs
  · intro t e; simp [merge,e]
  · intro p i j q e
    subst s
    have hi := hs.2 i (by simp)
    have hj := hs.2 j (by simp)
    have he : (p ++ (i+j)::q).length + 1 = (p ++ i :: j :: q).length := by simp; omega
    simp only [merge,he,eq_self,true_and,List.count_append,List.count_cons,beq_iff_eq,pair]
    congr 1
    apply propext
    split <;> split <;> split <;> split <;> split <;> split <;> omega



private theorem merge_transfer {s t u v : Row} (hs : Valid s) (ht : Valid t)
    (hu : Valid u) (hv : Valid v) (p : s.Perm t) (q : s.Perm u) (r : s.Perm v)
    (h : SameDiff s t u v) (m : Nat) :
    adj (pair m) s - adj (pair m) t = adj (pair m) u - adj (pair m) v := by
  have aux (a : Row) (ha : Valid a) (e : s.Perm a) :
      testRibbon (merge s m) (word a) = -adj (pair m) a := by
    have ef : merge s m = merge a m := by
      funext u
      simp [merge,e.length_eq,e.count_eq]
    rw [ef,merge_formula _ ha]
  have e := diff_test hs ht hu hv h (merge s m) (fun _ _ g => by
    simp [merge,g.length_eq,g.count_eq])
  rw [aux _ hs (.refl _),aux _ ht p,aux _ hu q,aux _ hv r] at e
  omega

private theorem sep (m x y d : Nat) (t : Row) :
    adj (pair m) (x :: (ones d ++ y :: t)) =
      (if d = 0 then pair m x y else 0) + adj (pair m) (y :: t) := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    change adj (pair m) (x :: 1 :: (ones d ++ y :: t)) = _
    rw [adj,ih]
    simp [pair]

private theorem form_adj (m x y z d : Nat) :
    adj (pair m) (form x y z d) =
      (if d = 0 then pair m x y else 0) + pair m y z := by
  change adj (pair m) (x :: (ones d ++ y :: [z])) = _
  rw [sep,adj]
  simp [adj]

private theorem adj_pos (m : Nat) (s : Row) : 0 ≤ adj (pair m) s := by
  match s with
  | [] | [_] => simp [adj]
  | x :: y :: t =>
    rw [adj]
    have := adj_pos m (y :: t)
    unfold pair at *
    split <;> omega
termination_by s.length
decreasing_by simp

private theorem force_order {x y z d : Nat} {s : Row} (hs : s.Perm (y :: ones d))
    (he : 0 < adj (pair (y+z)) (x :: (s ++ [z]))) :
    Oriented (x :: (s ++ [z])) (form x y z d) := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem (hs.symm.subset (by simp : y ∈ y :: ones d))
  have hr : (l ++ r).Perm (ones d) := (List.perm_middle.symm.trans hs).cons_inv
  have hl : l.length + r.length = d := by simpa [ones] using hr.length_eq
  have hone (n : Nat) (hn : n ∈ l ++ r) : n = 1 := by
    have h := hr.subset hn
    simp [ones,List.mem_replicate] at h
    exact h.2
  have el : l = ones l.length := List.eq_replicate_of_mem (fun i hi => hone _ (by simp [hi]))
  have er : r = ones r.length := List.eq_replicate_of_mem (fun i hi => hone _ (by simp [hi]))
  rw [el,er,List.append_assoc,List.cons_append,sep,sep] at he
  simp only [adj] at he
  by_cases h : r.length = 0
  · left
    have hr' : r = [] := List.length_eq_zero_iff.mp h
    have hl' : l = ones d := el.trans (by rw [show l.length=d by omega])
    simp [hr',hl',form]
  · rw [ite_eq_right h] at he
    have hx : l.length = 0 ∧ x = z := by
      unfold pair at he
      split at he
      · split at he <;> omega
      · omega
    right
    have hl' : l = [] := List.length_eq_zero_iff.mp hx.1
    have hr' : r = ones d := er.trans (by rw [show r.length=d by omega])
    simp [hl',hr',hx.2,form,rev_ones]



private theorem force {x y z d : Nat} {s t : Row} (hxy : x ≠ y)
    (hy : 2 ≤ y) (hz : 2 ≤ z) (hs : s.Perm (y :: ones d))
    (he : adj (pair (y+z)) (x :: (s ++ [z])) - adj (pair (y+z)) (y :: (t ++ [z])) =
      adj (pair (y+z)) (form x y z d) - adj (pair (y+z)) (form y x z d)) :
    Oriented (x :: (s ++ [z])) (form x y z d) := by
  have hx : pair (y+z) x z = 0 := ite_eq_right (by omega)
  have ey : pair (y+z) y z = 1 := ite_eq_left (by omega)
  have e : pair (y+z) x y = pair (y+z) y x := by
    unfold pair
    split <;> split <;> omega
  rw [form_adj,form_adj,hx,ey,e] at he
  have := adj_pos (y+z) (y :: (t ++ [z]))
  apply force_order hs
  omega

/-- Compare with the fifth family once the row multiset and the
distinguished end on each ribbon are known. -/
theorem classify {α β : Row} {x y z d : Nat} (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hz : 2 ≤ z) (hxy : x ≠ y) (ha : Valid α) (hb : Valid β)
    (hr : α.Perm β) (hp : α.Perm (x :: z :: y :: ones d))
    (hα : AtEnd x α) (hβ : AtEnd y β)
    (h : SameDiff α β (form x y z d) (form y x z d)) :
    Matches α β (form x y z d) (form y x z d) := by
  have hl : 2 ≤ α.length := by rw [hp.length_eq]; simp
  obtain ⟨s,u,ea⟩ := unroll hα hl
  obtain ⟨t,v,eb⟩ := unroll hβ (by rwa [← hr.length_eq])
  have hs := ea.valid ha
  have ht := eb.valid hb
  have hg := vform (x := x) (y := y) (z := z) (by omega) (by omega) (by omega) d
  have hd := vform (x := y) (y := x) (z := z) (by omega) (by omega) (by omega) d
  have ps := ea.perm.symm.trans hp
  have pst := ea.perm.symm.trans (hr.trans eb.perm)
  have pxy : (x :: z :: y :: ones d).Perm (y :: z :: x :: ones d) := by
    exact (List.Perm.cons _ (List.Perm.swap _ _ _)).trans
      ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _)))
  have pg := ps.trans (perm_form x y z d).symm
  have pd := (ps.trans pxy).trans (perm_form y x z d).symm
  have hh : SameDiff (x :: (s ++ [u])) (y :: (t ++ [v])) (form x y z d) (form y x z d) := by
    intro w
    rw [← ea.coeff ha,← eb.coeff hb,h]
  have ev : u = v := counter (edge_transfer hs ht hg hd pst pg pd hh)
  subst v
  have eu : u = z := opposite hxy hs ht hg hd pg (pst.symm.trans pd) hh
  subst u
  have su : s.Perm (y :: ones d) :=
    (List.perm_append_comm.trans ps.cons_inv : ([z] ++ s).Perm _).cons_inv
  have tu : t.Perm (x :: ones d) :=
    (List.perm_append_comm.trans (pst.symm.trans (ps.trans pxy)).cons_inv :
      ([z] ++ t).Perm _).cons_inv
  have hm := merge_transfer hs ht hg hd pst pg pd hh
  refine ⟨ea.trans (force hxy hy hz su (hm _)),eb.trans (force (t := s) (Ne.symm hxy) hx hz tu ?_)⟩
  have := hm (x+z)
  omega

/-- Tom 3.11, second row multiset. No assumptions on column lengths,
the number of blocks of ones, or the multiplicities of the long rows. -/
theorem order_two {α β : Row} {a b d : Nat}
    (hl : Legal α β ([a,b] ++ ones d)) (he : TomNear α β ([a,b] ++ ones d))
    (ha : b < a) (hb : 3 ≤ b) (hr : α.Perm β)
    (hα : AtEnd (b-1) α) (hp : α.Perm ((b-1) :: (a-b+1) :: b :: ones d))
    (hβ : AtEnd b β) :
    Matches α β ([b-1] ++ ones d ++ [b,a-b+1]) ([b] ++ ones d ++ [b-1,a-b+1]) := by
  have hx : 2 ≤ b-1 := by omega
  have hy : 2 ≤ b := by omega
  have hz : 2 ≤ a-b+1 := by omega
  have hg := vform (x:=b-1) (y:=b) (z:=a-b+1) (by omega) (by omega) (by omega) d
  have hd := vform (x:=b) (y:=b-1) (z:=a-b+1) (by omega) (by omega) (by omega) d
  have ref : TomNear (form (b-1) b (a-b+1) d) (form b (b-1) (a-b+1) d) ([a,b] ++ ones d) :=
    tom36 Giambelli.rank_two hg.2 hd.2 ⟨a,b,d,hy,by omega,rfl,
      Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl,Or.inl rfl⟩)))⟩
  exact classify hx hy hz (by omega) hl.left_valid hl.right_valid hr hp hα hβ
    ((change_reference ref).mp he)



theorem rows31 {α β : Row} {a b d : Nat}
    (hl : Legal α β ([a,b] ++ ones d)) (he : TomNear α β ([a,b] ++ ones d))
    (ha : b < a) (hb : 3 ≤ b) (hr : α.Perm β)
    (hα : AtEnd (b-1) α) (hp : α.Perm ((b-1) :: (a-b+1) :: b :: ones d))
    (hβ : AtEnd b β) : Rows31 α β a b d :=
  Or.inr (Or.inr (Or.inr (Or.inr (order_two hl he ha hb hr hα hp hβ))))


end Tom41.Tableaux.OrderTwo
