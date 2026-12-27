import Tom41.SameRows

/-!
# Tom 3.11, the first row multiset

After orienting the specified end rows, equality of the end-column
lengths puts the two long rows at identical positions. Detaching the
common final run of ones leaves two reversed ribbons. Their products
with that run agree. The two near-concatenations therefore satisfy
the same near-equality, now with different row partitions. Theorem
3.9 leaves exactly (3.3) and (3.4).
-/

namespace Tom41.Tableaux.OrderOne
open Cut Diagram Families Duality Distinct SameRows

def shape (x y i j : Nat) : Row := x :: (ones i ++ y :: ones j)

theorem valid {x y : Nat} (hx : 0 < x) (hy : 0 < y) (i j : Nat) :
    Valid (shape x y i j) := by
  refine ⟨by simp [shape],?_⟩
  intro n hn
  simp [shape,ones,List.mem_replicate] at hn
  omega

theorem orient {s : Row} {x y d : Nat} (hx : 0 < x) (h : AtEnd x s)
    (p : s.Perm (x :: y :: ones d)) :
    ∃ i j, i+j = d ∧ Oriented s (shape x y i j) := by
  have start (t : Row) (ht : t.headD 0 = x) (hp : t.Perm (x :: y :: ones d)) :
      ∃ i j, i+j = d ∧ t = shape x y i j := by
    cases t with
    | nil => simp at ht; omega
    | cons z t =>
      change z = x at ht
      subst z
      obtain ⟨p,q,rfl⟩ := List.append_of_mem
        (hp.cons_inv.symm.subset (by simp : y ∈ y :: ones d))
      have hq : (p ++ q).Perm (ones d) := (List.perm_middle.symm.trans hp.cons_inv).cons_inv
      have e := List.eq_replicate_iff.mp (List.perm_replicate.mp hq)
      have ep : p = ones p.length :=
        List.eq_replicate_of_mem (fun n hn => e.2 n (by simp [hn]))
      have eq : q = ones q.length :=
        List.eq_replicate_of_mem (fun n hn => e.2 n (by simp [hn]))
      refine ⟨p.length,q.length,by simpa using e.1,?_⟩
      rw [ep,eq]; simp [shape,ones]
  rcases h with h|h
  · obtain ⟨i,j,hl,e⟩ := start s h p
    exact ⟨i,j,hl,Or.inl e⟩
  · obtain ⟨i,j,hl,e⟩ := start s.reverse h ((List.reverse_perm _).trans p)
    exact ⟨i,j,hl,Or.inr (by rw [← e,List.reverse_reverse])⟩

def colSum (s : Row) : Nat := (transpose s).headD 0 + (transpose s).reverse.headD 0

theorem colSum_orient {s t : Row} (o : Oriented s t) : colSum s = colSum t := by
  rcases o with rfl|rfl
  · rfl
  · simp [colSum,transpose_reverse,Nat.add_comm]

theorem columns {x y : Nat} (hx : 2 ≤ x) (hy : 2 ≤ y) (i j : Nat) :
    (transpose (shape x y i j)).headD 0 = j+1 ∧
    (transpose (shape x y i j)).reverse.headD 0 = 1 := by
  rw [← (end_columns _).1,← (end_columns _).2,← word_reverse]
  constructor
  · rw [show (shape x y i j).reverse = ones j ++ y :: (ones i ++ [x]) by
      simp [shape,rev_ones]]
    exact Distinct.first_column hy _ _
  · exact Distinct.first_column hx _ 0

theorem colSum_shape {x y : Nat} (hx : 2 ≤ x) (hy : 2 ≤ y) (i j : Nat) :
    colSum (shape x y i j) = j+2 := by
  rw [colSum,(columns hx hy i j).1,(columns hx hy i j).2]

/-- The endpoint comparison is valid for every pair in this range,
even before its row multiset is known. -/
theorem columns_eq {α β : Row} {a b d : Nat}
    (hl : Legal α β ([a,b] ++ ones d)) (he : TomNear α β ([a,b] ++ ones d))
    (ha : b ≤ a) (hb : 3 ≤ b) : colSum α = colSum β := by
  have va := hl.left_valid
  have vb := hl.right_valid
  have vx : Valid (bridge b a d) := valid (by omega : 0 < b) (by omega : 0 < a) d 0
  have vy : Valid (bridge (b-1) (a+1) d) :=
    valid (by omega : 0 < b-1) (by omega : 0 < a+1) d 0
  have href : TomNear (bridge b a d) (bridge (b-1) (a+1) d) ([a,b] ++ ones d) :=
    tom36 Giambelli.rank_two vx.2 vy.2 ⟨a,b,d,by omega,ha,rfl,Or.inl ⟨Or.inl rfl,Or.inl rfl⟩⟩
  have h := transpose_diff va vb vx vy ((change_reference href).mp he)
  have ht : (bridge b a d).sum = (bridge (b-1) (a+1) d).sum := by
    simp [bridge]; omega
  have hlen : (bridge b a d).length = (bridge (b-1) (a+1) d).length := by simp [bridge]
  have h₁ := columns (by omega : 2 ≤ b) (by omega : 2 ≤ a) d 0
  have h₂ := columns (by omega : 2 ≤ b-1) (by omega : 2 ≤ a+1) d 0
  have same : Ends.Same (transpose (bridge b a d)) (transpose (bridge (b-1) (a+1) d)) :=
    Or.inl ⟨h₁.1.trans h₂.1.symm,h₁.2.trans h₂.2.symm⟩
  have hx := transpose_length vx
  have hy := transpose_length vy
  have hh := Ends.transfer (transpose_valid _) (transpose_valid _) (transpose_valid _)
    (transpose_valid _) (by rw [transpose_sum va,transpose_sum vb,hl.left_size,hl.right_size])
    (by rwa [transpose_sum vx,transpose_sum vy]) (by omega) h same
  unfold colSum
  rcases hh with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> omega

/-- The reversed prefixes have equal ribbon functions. Appending the
same nonempty column and cancelling gives the exchanged difference
of the two near-concatenations. -/
theorem detach {x y i j : Nat} (hx : 0 < x) (hy : 0 < y) (ν : Row)
    (h : TomNear (shape x y i (j+1)) (shape y x i (j+1)) ν) :
    TomNear (shape y (x+1) i j) (shape x (y+1) i j) ν := by
  intro w
  have q := block_congr_right (1 :: ones j) (bridge x y i) (bridge y x i) w (Families.flip hx hy i)
  rw [block_swap,block_swap (1 :: ones j) (bridge y x i)] at q
  have h₁ := ribbon_product hy (by decide : 0 < 1) (x :: ones i) (ones j) w
  have h₂ := ribbon_product hx (by decide : 0 < 1) (y :: ones i) (ones j) w
  have e := h w
  rw [tom_eq_coeff,tom_eq_coeff] at e ⊢
  simp only [shape,bridge,show ones (j+1) = 1 :: ones j from List.replicate_succ,
    List.cons_append,List.nil_append,List.append_assoc] at h₁ h₂ e q ⊢
  omega

theorem forced {a b i j d : Nat} (ha : b ≤ a) (hb : 3 ≤ b)
    (hl : i+j = d+1)
    (h : TomNear (shape (b-1) a i j) (shape a (b-1) i j) ([a,b] ++ ones d)) :
    (i = 0 ∧ j = d+1) ∨ (i = d ∧ j = 1) := by
  cases j with
  | zero =>
    have hn : TomNear (bridge a (b-1) i) (bridge a (b-1) i) ([a,b] ++ ones d) := by
      intro w
      have e := h w
      change (tomCoeff ribbon (bridge (b-1) a i) w : Int) -
        tomCoeff ribbon (bridge a (b-1) i) w = _ at e
      rw [tom_eq_coeff,tom_eq_coeff,Families.flip (by omega) (by omega)] at e
      rw [tom_eq_coeff]
      exact e
    exact False.elim (no_self _ _ ((near_iff _ _ _).mp hn))
  | succ j =>
    have e := detach (by omega : 0 < b-1) (by omega : 0 < a) _ h
    rw [show b-1+1 = b by omega] at e
    have v₁ := valid (by omega : 0 < a) (by omega : 0 < b) i j
    have v₂ := valid (by omega : 0 < b-1) (by omega : 0 < a+1) i j
    have hne : ¬(shape a b i j).Perm (shape (b-1) (a+1) i j) := by
      intro p
      have := p.symm.subset (by simp [shape] : a+1 ∈ shape (b-1) (a+1) i j)
      simp [shape,ones,List.mem_replicate] at this
      omega
    rcases Distinct.tom39 ha (by omega) v₁ v₂ hne e with m | m
    · have hm := colSum_orient (t:=shape b a d 0) (s:=shape a b i j) m.1
      rw [colSum_shape (by omega) (by omega),colSum_shape (by omega) (by omega)] at hm
      omega
    · have hm := colSum_orient (t:=shape a b 0 d) (s:=shape a b i j) m.1
      rw [colSum_shape (by omega) (by omega),colSum_shape (by omega) (by omega)] at hm
      omega

/-- The first multiset from the equal-row analysis gives exactly the
third or fourth row of Tom's first table. -/
theorem classify {α β : Row} {a b d : Nat}
    (hl : Legal α β ([a,b] ++ ones d)) (he : TomNear α β ([a,b] ++ ones d))
    (ha : b ≤ a) (hb : 3 ≤ b) (hr : α.Perm β)
    (hα : AtEnd (b-1) α) (p : α.Perm ((b-1) :: 1 :: a :: ones d)) (hβ : AtEnd a β) :
    Matches α β (ones (d+1) ++ [a,b-1]) (ones (d+1) ++ [b-1,a]) ∨
    Matches α β ([1,a] ++ ones d ++ [b-1]) ([1,b-1] ++ ones d ++ [a]) := by
  have pa : α.Perm ((b-1) :: a :: ones (d+1)) := by
    rw [show ones (d+1) = 1 :: ones d from List.replicate_succ]
    exact p.trans (.cons _ (List.Perm.swap _ _ _))
  have pb : β.Perm (a :: (b-1) :: ones (d+1)) :=
    hr.symm.trans (pa.trans (List.Perm.swap _ _ _))
  obtain ⟨i,j,hij,h₁⟩ := orient (by omega) hα pa
  obtain ⟨k,l,hkl,h₂⟩ := orient (by omega) hβ pb
  have c := columns_eq hl he ha hb
  rw [colSum_orient h₁,colSum_orient h₂,colSum_shape (by omega) (by omega),
    colSum_shape (by omega) (by omega)] at c
  have e₁ : l = j := by omega
  have e₂ : k = i := by omega
  subst l k
  have h : TomNear (shape (b-1) a i j) (shape a (b-1) i j) ([a,b] ++ ones d) := by
    intro w
    rw [← h₁.coeff hl.left_valid,← h₂.coeff hl.right_valid]
    exact he w
  have m : Matches α β (shape (b-1) a i j) (shape a (b-1) i j) := ⟨h₁,h₂⟩
  rcases forced ha hb hij h with ⟨hi,hj⟩|⟨hi,hj⟩
  · left
    simpa [hi,hj,shape,rev_ones,show ones 0 = [] from rfl] using m.reverse_left.reverse_right
  · right
    simpa [hi,hj,shape,rev_ones,show ones 1 = [1] from rfl] using m.reverse_left.reverse_right

theorem rows31 {α β : Row} {a b d : Nat}
    (hl : Legal α β ([a,b] ++ ones d)) (he : TomNear α β ([a,b] ++ ones d))
    (ha : b ≤ a) (hb : 3 ≤ b) (hr : α.Perm β)
    (hα : AtEnd (b-1) α) (p : α.Perm ((b-1) :: 1 :: a :: ones d)) (hβ : AtEnd a β) :
    Rows31 α β a b d := by
  rcases classify hl he ha hb hr hα p hβ with m | m
  · exact Or.inr (Or.inr (Or.inl m))
  · exact Or.inr (Or.inr (Or.inr (Or.inl m)))

end Tom41.Tableaux.OrderOne
