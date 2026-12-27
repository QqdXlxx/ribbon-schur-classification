import Tom41.DegreeCore

/-!
# The order-four case of the degree bound

No algebraic independence of repeated hook indices is assumed.
The signed expansion has 12 terms of each sign. We test ten prospective
witnesses. For each witness, the opposite-sign arrangements that could
have the same multiset are constrained by strict increase of the eight
parameters. The colour test excludes precisely these possible conflicts.
-/
namespace Tom41.Degree
open Cut Descent Sumset Paths Witness

private theorem split2 {x y a b : Nat} (h : [x,y].Perm [a,b]) :
    (x=a ∧ y=b) ∨ (x=b ∧ y=a) := by
  have hh : x=a ∨ x=b := by simpa using h.mem_iff.mp (by simp : x ∈ [x,y])
  rcases hh with rfl|rfl
  · exact Or.inl ⟨rfl,by simpa using h.cons_inv⟩
  · exact Or.inr ⟨rfl,by simpa using (h.trans (.swap _ _ _)).cons_inv⟩

private theorem split3 {x y z a b c : Nat} (h : [x,y,z].Perm [a,b,c]) :
    (x=a ∧ [y,z].Perm [b,c]) ∨ (x=b ∧ [y,z].Perm [a,c]) ∨ (x=c ∧ [y,z].Perm [a,b]) := by
  have hh : x=a ∨ x=b ∨ x=c := by simpa using h.mem_iff.mp (by simp : x ∈ [x,y,z])
  rcases hh with rfl|rfl|rfl
  · exact Or.inl ⟨rfl,h.cons_inv⟩
  · exact Or.inr (Or.inl ⟨rfl,(h.trans (.swap _ _ _)).cons_inv⟩)
  · have ht : [a,b,x].Perm [x,a,b] := List.perm_middle (l₁:=[a,b]) (l₂:=[])
    exact Or.inr (Or.inr ⟨rfl,(h.trans ht).cons_inv⟩)

private theorem split4 {x y z t a b c d : Nat} (h : [x,y,z,t].Perm [a,b,c,d]) :
    (x=a ∧ [y,z,t].Perm [b,c,d]) ∨ (x=b ∧ [y,z,t].Perm [a,c,d]) ∨
    (x=c ∧ [y,z,t].Perm [a,b,d]) ∨ (x=d ∧ [y,z,t].Perm [a,b,c]) := by
  have hh : x=a ∨ x=b ∨ x=c ∨ x=d := by simpa using h.mem_iff.mp (by simp : x ∈ [x,y,z,t])
  rcases hh with rfl|rfl|rfl|rfl
  · exact Or.inl ⟨rfl,h.cons_inv⟩
  · exact Or.inr (Or.inl ⟨rfl,(h.trans (.swap _ _ _)).cons_inv⟩)
  · have ht : [a,b,x,d].Perm [x,a,b,d] := List.perm_middle (l₁:=[a,b]) (l₂:=[d])
    exact Or.inr (Or.inr (Or.inl ⟨rfl,(h.trans ht).cons_inv⟩))
  · have ht : [a,b,c,x].Perm [x,a,b,c] := List.perm_middle (l₁:=[a,b,c]) (l₂:=[])
    exact Or.inr (Or.inr (Or.inr ⟨rfl,(h.trans ht).cons_inv⟩))

private theorem split_all {x y z t a b c d : Nat} (h : [x,y,z,t].Perm [a,b,c,d]) :
    (x=a ∧ ((y=b ∧ ((z=c ∧ t=d) ∨ (z=d ∧ t=c))) ∨
            (y=c ∧ ((z=b ∧ t=d) ∨ (z=d ∧ t=b))) ∨
            (y=d ∧ ((z=b ∧ t=c) ∨ (z=c ∧ t=b))))) ∨
    (x=b ∧ ((y=a ∧ ((z=c ∧ t=d) ∨ (z=d ∧ t=c))) ∨
            (y=c ∧ ((z=a ∧ t=d) ∨ (z=d ∧ t=a))) ∨
            (y=d ∧ ((z=a ∧ t=c) ∨ (z=c ∧ t=a))))) ∨
    (x=c ∧ ((y=a ∧ ((z=b ∧ t=d) ∨ (z=d ∧ t=b))) ∨
            (y=b ∧ ((z=a ∧ t=d) ∨ (z=d ∧ t=a))) ∨
            (y=d ∧ ((z=a ∧ t=b) ∨ (z=b ∧ t=a))))) ∨
    (x=d ∧ ((y=a ∧ ((z=b ∧ t=c) ∨ (z=c ∧ t=b))) ∨
            (y=b ∧ ((z=a ∧ t=c) ∨ (z=c ∧ t=a))) ∨
            (y=c ∧ ((z=a ∧ t=b) ∨ (z=b ∧ t=a))))) := by
  rcases split4 h with ⟨h1,h'⟩|⟨h1,h'⟩|⟨h1,h'⟩|⟨h1,h'⟩
  · left;refine ⟨h1,?_⟩
    rcases split3 h' with ⟨h2,e⟩|⟨h2,e⟩|⟨h2,e⟩
    · exact Or.inl ⟨h2,split2 e⟩
    · exact Or.inr (Or.inl ⟨h2,split2 e⟩)
    · exact Or.inr (Or.inr ⟨h2,split2 e⟩)
  · right;left;refine ⟨h1,?_⟩
    rcases split3 h' with ⟨h2,e⟩|⟨h2,e⟩|⟨h2,e⟩
    · exact Or.inl ⟨h2,split2 e⟩
    · exact Or.inr (Or.inl ⟨h2,split2 e⟩)
    · exact Or.inr (Or.inr ⟨h2,split2 e⟩)
  · right;right;left;refine ⟨h1,?_⟩
    rcases split3 h' with ⟨h2,e⟩|⟨h2,e⟩|⟨h2,e⟩
    · exact Or.inl ⟨h2,split2 e⟩
    · exact Or.inr (Or.inl ⟨h2,split2 e⟩)
    · exact Or.inr (Or.inr ⟨h2,split2 e⟩)
  · right;right;right;refine ⟨h1,?_⟩
    rcases split3 h' with ⟨h2,e⟩|⟨h2,e⟩|⟨h2,e⟩
    · exact Or.inl ⟨h2,split2 e⟩
    · exact Or.inr (Or.inl ⟨h2,split2 e⟩)
    · exact Or.inr (Or.inr ⟨h2,split2 e⟩)


private theorem signed_four (a b c d : Nat) :
    signed [a,b,c,d] =
      [(1,[a,b,c,d]), ((-1),[b,a,c,d]), (1,[b,c,a,d]),
       ((-1),[b,c,d,a]), ((-1),[a,c,b,d]), (1,[c,a,b,d]),
       ((-1),[c,b,a,d]), (1,[c,b,d,a]), (1,[a,c,d,b]),
       ((-1),[c,a,d,b]), (1,[c,d,a,b]), ((-1),[c,d,b,a]),
       ((-1),[a,b,d,c]), (1,[b,a,d,c]), ((-1),[b,d,a,c]),
       (1,[b,d,c,a]), (1,[a,d,b,c]), ((-1),[d,a,b,c]),
       (1,[d,b,a,c]), ((-1),[d,b,c,a]), ((-1),[a,d,c,b]),
       (1,[d,a,c,b]), ((-1),[d,c,a,b]), (1,[d,c,b,a])] := by
  let f := fun i : Nat => if i = 0 then a else if i = 1 then b else if i = 2 then c else d
  have h : signed [0,1,2,3] =
      [(1,[0,1,2,3]), ((-1),[1,0,2,3]), (1,[1,2,0,3]),
       ((-1),[1,2,3,0]), ((-1),[0,2,1,3]), (1,[2,0,1,3]),
       ((-1),[2,1,0,3]), (1,[2,1,3,0]), (1,[0,2,3,1]),
       ((-1),[2,0,3,1]), (1,[2,3,0,1]), ((-1),[2,3,1,0]),
       ((-1),[0,1,3,2]), (1,[1,0,3,2]), ((-1),[1,3,0,2]),
       (1,[1,3,2,0]), (1,[0,3,1,2]), ((-1),[3,0,1,2]),
       (1,[3,1,0,2]), ((-1),[3,1,2,0]), ((-1),[0,3,2,1]),
       (1,[3,0,2,1]), ((-1),[3,2,0,1]), (1,[3,2,1,0])] := by decide
  change signed ([0,1,2,3].map f) = _
  rw [signed_map, h]
  rfl

private theorem positives {a b c d : Nat} {r : Int} {t : Row}
    (h : (r,t) ∈ signed [a,b,c,d]) (hne : r ≠ (-1)) :
    t = [a,b,c,d] ∨ t = [b,c,a,d] ∨ t = [c,a,b,d] ∨
     t = [c,b,d,a] ∨ t = [a,c,d,b] ∨ t = [c,d,a,b] ∨
     t = [b,a,d,c] ∨ t = [b,d,c,a] ∨ t = [a,d,b,c] ∨
     t = [d,b,a,c] ∨ t = [d,a,c,b] ∨ t = [d,c,b,a] := by
  rw [signed_four] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals first | exact False.elim (hne rfl) | simp

private theorem negatives {a b c d : Nat} {r : Int} {t : Row}
    (h : (r,t) ∈ signed [a,b,c,d]) (hne : r ≠ 1) :
    t = [b,a,c,d] ∨ t = [b,c,d,a] ∨ t = [a,c,b,d] ∨
     t = [c,b,a,d] ∨ t = [c,a,d,b] ∨ t = [c,d,b,a] ∨
     t = [a,b,d,c] ∨ t = [b,d,a,c] ∨ t = [d,a,b,c] ∨
     t = [d,b,c,a] ∨ t = [a,d,c,b] ∨ t = [d,c,a,b] := by
  rw [signed_four] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals first | exact False.elim (hne rfl) | simp

private def Apart (i j k l a b c d : Nat) : Prop :=
  i ≠ a ∧ j ≠ b ∧ k ≠ c ∧ l ≠ d

private theorem apart_of_count {D i j k l a b c d : Nat} (hd : 0 < D) :
    offCount D (indices [i,j,k,l] [a,b,c,d]) = 4 ↔
    Apart (row D i) (row D j) (row D k) (row D l) (col D a) (col D b) (col D c) (col D d) := by
  change offCount D [i+a+1,j+b+1,k+c+1,l+d+1] = 4 ↔ _
  rw [off_cons,off_cons,off_cons,off_cons]
  have h : offCount D [] = 0 := rfl
  simp only [grid_eq hd,h,Apart]
  split <;> split <;> split <;> split <;> omega

section Four
variable {D i j k l a b c d : Nat}
  (hd : 0 < D) (h1 : i < j) (h2 : j < k) (h3 : k < l)
  (h4 : a < b) (h5 : b < c) (h6 : c < d)
include hd h1 h2 h3 h4 h5 h6

private theorem witness0123
    (h : Apart (row D i) (row D j) (row D k) (row D l) (col D a) (col D b) (col D c) (col D d)) :
    ∃ t s, Protected [i,j,k,l] [a,b,c,d] t s ∧ 4 ≤ offCount D (indices [i,j,k,l] t) := by
  have hp := h
  have hc := (apart_of_count hd).mpr hp
  refine ⟨[a,b,c,d],1,⟨by decide,by rw [signed_four];simp,?_⟩,Nat.le_of_eq hc.symm⟩
  intro r t ht he
  apply Classical.byContradiction
  intro hn
  rcases negatives ht hn with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals have := split_all he; dsimp at this; omega

private theorem witness1032
    (h : Apart (row D i) (row D j) (row D k) (row D l) (col D b) (col D a) (col D d) (col D c)) :
    ∃ t s, Protected [i,j,k,l] [a,b,c,d] t s ∧ 4 ≤ offCount D (indices [i,j,k,l] t) := by
  have hp := h
  have hc := (apart_of_count hd).mpr hp
  refine ⟨[b,a,d,c],1,⟨by decide,by rw [signed_four];simp,?_⟩,Nat.le_of_eq hc.symm⟩
  intro r t ht he
  apply Classical.byContradiction
  intro hn
  rcases negatives ht hn with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals have := split_all he; dsimp at this; omega

private theorem witness3210
    (h : Apart (row D i) (row D j) (row D k) (row D l) (col D d) (col D c) (col D b) (col D a)) :
    ∃ t s, Protected [i,j,k,l] [a,b,c,d] t s ∧ 4 ≤ offCount D (indices [i,j,k,l] t) := by
  have hp := h
  have hc := (apart_of_count hd).mpr hp
  refine ⟨[d,c,b,a],1,⟨by decide,by rw [signed_four];simp,?_⟩,Nat.le_of_eq hc.symm⟩
  intro r t ht he
  apply Classical.byContradiction
  intro hn
  rcases negatives ht hn with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals have := split_all he; dsimp at this; omega

private theorem witness2301
    (h : Apart (row D i) (row D j) (row D k) (row D l) (col D c) (col D d) (col D a) (col D b) ∧
      ¬Apart (row D i) (row D j) (row D k) (row D l) (col D d) (col D b) (col D c) (col D a)) :
    ∃ t s, Protected [i,j,k,l] [a,b,c,d] t s ∧ 4 ≤ offCount D (indices [i,j,k,l] t) := by
  obtain ⟨hp,hb0⟩ := h
  have hc := (apart_of_count hd).mpr hp
  refine ⟨[c,d,a,b],1,⟨by decide,by rw [signed_four];simp,?_⟩,Nat.le_of_eq hc.symm⟩
  intro r t ht he
  apply Classical.byContradiction
  intro hn
  rcases negatives ht hn with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have := split_all he;dsimp at this;omega
  · have := split_all he;dsimp at this;omega
  · have := split_all he;dsimp at this;omega
  · have := split_all he;dsimp at this;omega
  · have := split_all he;dsimp at this;omega
  · have := split_all he;dsimp at this;omega
  · have := split_all he;dsimp at this;omega
  · have := split_all he;dsimp at this;omega
  · have := split_all he;dsimp at this;omega
  · exact hb0 ((apart_of_count hd).mp ((offCount_perm D he).trans hc))
  · have := split_all he;dsimp at this;omega
  · have := split_all he;dsimp at this;omega

private theorem witness0321
    (h : Apart (row D i) (row D j) (row D k) (row D l) (col D a) (col D d) (col D c) (col D b)) :
    ∃ t s, Protected [i,j,k,l] [a,b,c,d] t s ∧ 4 ≤ offCount D (indices [i,j,k,l] t) := by
  have hp := h
  have hc := (apart_of_count hd).mpr hp
  refine ⟨[a,d,c,b],(-1),⟨by decide,by rw [signed_four];simp,?_⟩,Nat.le_of_eq hc.symm⟩
  intro r t ht he
  apply Classical.byContradiction
  intro hn
  rcases positives ht hn with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals have := split_all he; dsimp at this; omega

private theorem witness2103
    (h : Apart (row D i) (row D j) (row D k) (row D l) (col D c) (col D b) (col D a) (col D d)) :
    ∃ t s, Protected [i,j,k,l] [a,b,c,d] t s ∧ 4 ≤ offCount D (indices [i,j,k,l] t) := by
  have hp := h
  have hc := (apart_of_count hd).mpr hp
  refine ⟨[c,b,a,d],(-1),⟨by decide,by rw [signed_four];simp,?_⟩,Nat.le_of_eq hc.symm⟩
  intro r t ht he
  apply Classical.byContradiction
  intro hn
  rcases positives ht hn with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals have := split_all he; dsimp at this; omega

private theorem witness1302
    (h : Apart (row D i) (row D j) (row D k) (row D l) (col D b) (col D d) (col D a) (col D c)) :
    ∃ t s, Protected [i,j,k,l] [a,b,c,d] t s ∧ 4 ≤ offCount D (indices [i,j,k,l] t) := by
  have hp := h
  have hc := (apart_of_count hd).mpr hp
  refine ⟨[b,d,a,c],(-1),⟨by decide,by rw [signed_four];simp,?_⟩,Nat.le_of_eq hc.symm⟩
  intro r t ht he
  apply Classical.byContradiction
  intro hn
  rcases positives ht hn with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals have := split_all he; dsimp at this; omega

private theorem witness2031
    (h : Apart (row D i) (row D j) (row D k) (row D l) (col D c) (col D a) (col D d) (col D b)) :
    ∃ t s, Protected [i,j,k,l] [a,b,c,d] t s ∧ 4 ≤ offCount D (indices [i,j,k,l] t) := by
  have hp := h
  have hc := (apart_of_count hd).mpr hp
  refine ⟨[c,a,d,b],(-1),⟨by decide,by rw [signed_four];simp,?_⟩,Nat.le_of_eq hc.symm⟩
  intro r t ht he
  apply Classical.byContradiction
  intro hn
  rcases positives ht hn with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals have := split_all he; dsimp at this; omega

private theorem witness1230
    (h : Apart (row D i) (row D j) (row D k) (row D l) (col D b) (col D c) (col D d) (col D a) ∧
      ¬Apart (row D i) (row D j) (row D k) (row D l) (col D d) (col D b) (col D a) (col D c) ∧
      ¬Apart (row D i) (row D j) (row D k) (row D l) (col D d) (col D a) (col D c) (col D b)) :
    ∃ t s, Protected [i,j,k,l] [a,b,c,d] t s ∧ 4 ≤ offCount D (indices [i,j,k,l] t) := by
  obtain ⟨hp,hb0,hb1⟩ := h
  have hc := (apart_of_count hd).mpr hp
  refine ⟨[b,c,d,a],(-1),⟨by decide,by rw [signed_four];simp,?_⟩,Nat.le_of_eq hc.symm⟩
  intro r t ht he
  apply Classical.byContradiction
  intro hn
  rcases positives ht hn with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have := split_all he;dsimp at this;omega
  · have := split_all he;dsimp at this;omega
  · have := split_all he;dsimp at this;omega
  · have := split_all he;dsimp at this;omega
  · have := split_all he;dsimp at this;omega
  · have := split_all he;dsimp at this;omega
  · have := split_all he;dsimp at this;omega
  · have := split_all he;dsimp at this;omega
  · have := split_all he;dsimp at this;omega
  · exact hb0 ((apart_of_count hd).mp ((offCount_perm D he).trans hc))
  · exact hb1 ((apart_of_count hd).mp ((offCount_perm D he).trans hc))
  · have := split_all he;dsimp at this;omega

private theorem witness3012
    (h : Apart (row D i) (row D j) (row D k) (row D l) (col D d) (col D a) (col D b) (col D c) ∧
      ¬Apart (row D i) (row D j) (row D k) (row D l) (col D b) (col D d) (col D c) (col D a) ∧
      ¬Apart (row D i) (row D j) (row D k) (row D l) (col D c) (col D b) (col D d) (col D a)) :
    ∃ t s, Protected [i,j,k,l] [a,b,c,d] t s ∧ 4 ≤ offCount D (indices [i,j,k,l] t) := by
  obtain ⟨hp,hb0,hb1⟩ := h
  have hc := (apart_of_count hd).mpr hp
  refine ⟨[d,a,b,c],(-1),⟨by decide,by rw [signed_four];simp,?_⟩,Nat.le_of_eq hc.symm⟩
  intro r t ht he
  apply Classical.byContradiction
  intro hn
  rcases positives ht hn with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have := split_all he;dsimp at this;omega
  · have := split_all he;dsimp at this;omega
  · have := split_all he;dsimp at this;omega
  · exact hb1 ((apart_of_count hd).mp ((offCount_perm D he).trans hc))
  · have := split_all he;dsimp at this;omega
  · have := split_all he;dsimp at this;omega
  · have := split_all he;dsimp at this;omega
  · exact hb0 ((apart_of_count hd).mp ((offCount_perm D he).trans hc))
  · have := split_all he;dsimp at this;omega
  · have := split_all he;dsimp at this;omega
  · have := split_all he;dsimp at this;omega
  · have := split_all he;dsimp at this;omega

end Four

/-- These ten tests cover every array with no four entries of one
colour. A blocked permutation contains an on-grid edge, so it cannot
have the same multiset of labels as the chosen matching. -/
private theorem palette (i j k l a b c d : Nat)
    (h : ∀ x, 4 < (if i = x then 0 else 1) + (if j = x then 0 else 1) + (if k = x then 0 else 1) + (if l = x then 0 else 1) + (if a = x then 0 else 1) + (if b = x then 0 else 1) + (if c = x then 0 else 1) + (if d = x then 0 else 1)) :
    (Apart i j k l a b c d) ∨
    (Apart i j k l b a d c) ∨
    (Apart i j k l d c b a) ∨
    (Apart i j k l c d a b ∧ ¬Apart i j k l d b c a) ∨
    (Apart i j k l a d c b) ∨
    (Apart i j k l c b a d) ∨
    (Apart i j k l b d a c) ∨
    (Apart i j k l c a d b) ∨
    (Apart i j k l b c d a ∧ ¬Apart i j k l d b a c ∧ ¬Apart i j k l d a c b) ∨
    (Apart i j k l d a b c ∧ ¬Apart i j k l b d c a ∧ ¬Apart i j k l c b d a) := by
  have bit (x y : Nat) : (if x = y then 0 else 1) ≤ 1 := by split <;> omega
  have boundi := h i
  have := bit j i
  have := bit k i
  have := bit l i
  have := bit a i
  have := bit b i
  have := bit c i
  have := bit d i
  have boundj := h j
  have := bit i j
  have := bit k j
  have := bit l j
  have := bit a j
  have := bit b j
  have := bit c j
  have := bit d j
  have boundk := h k
  have := bit i k
  have := bit j k
  have := bit l k
  have := bit a k
  have := bit b k
  have := bit c k
  have := bit d k
  have boundl := h l
  have := bit i l
  have := bit j l
  have := bit k l
  have := bit a l
  have := bit b l
  have := bit c l
  have := bit d l
  clear h
  unfold Apart
  grind (splits := 60) only


theorem four_case {D : Nat} (hd : 0 < D) {u v : Row} (hu : Inc u) (hv : Inc v)
    (h1 : u.length = 4) (h2 : v.length = 4) (h : ∀ x, 4 < cost D x u v) :
    ∃ t s, Protected u v t s ∧ 4 ≤ offCount D (indices u t) := by
  have split (w : Row) (hw : w.length = 4) : ∃ i j k l, w = [i,j,k,l] := by
    match w with
    | [i,j,k,l] => exact ⟨i,j,k,l,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at hw
  obtain ⟨i,j,k,l,rfl⟩ := split u h1
  obtain ⟨a,b,c,d,rfl⟩ := split v h2
  have h1 := (List.pairwise_cons.mp hu).1 j (by simp)
  have h2 := (List.pairwise_cons.mp (List.pairwise_cons.mp hu).2).1 k (by simp)
  have h3 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hu).2).2).1 l (by simp)
  have h4 := (List.pairwise_cons.mp hv).1 b (by simp)
  have h5 := (List.pairwise_cons.mp (List.pairwise_cons.mp hv).2).1 c (by simp)
  have h6 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hv).2).2).1 d (by simp)
  have hp := palette (row D i) (row D j) (row D k) (row D l)
    (col D a) (col D b) (col D c) (col D d) (by
      intro x
      have hh := h x
      rw [cost_cons,cost_cons,cost_cons,cost_cons] at hh
      have : cost D x [] [] = 0 := rfl
      omega)
  rcases hp with hp|hp|hp|hp|hp|hp|hp|hp|hp|hp
  · exact witness0123 hd h1 h2 h3 h4 h5 h6 hp
  · exact witness1032 hd h1 h2 h3 h4 h5 h6 hp
  · exact witness3210 hd h1 h2 h3 h4 h5 h6 hp
  · exact witness2301 hd h1 h2 h3 h4 h5 h6 hp
  · exact witness0321 hd h1 h2 h3 h4 h5 h6 hp
  · exact witness2103 hd h1 h2 h3 h4 h5 h6 hp
  · exact witness1302 hd h1 h2 h3 h4 h5 h6 hp
  · exact witness2031 hd h1 h2 h3 h4 h5 h6 hp
  · exact witness1230 hd h1 h2 h3 h4 h5 h6 hp
  · exact witness3012 hd h1 h2 h3 h4 h5 h6 hp

end Tom41.Degree
