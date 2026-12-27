import Tom41.Giambelli
import Tom41.RankTwo

/-! # Conjugation on the six families of English Theorem B -/
namespace Tom41
open Tableaux Families Cut Runs Duality

theorem BParams.dual {A B C D : Nat} (h : BParams A B C D) :
    BParams (D+1) (C+1) (B-1) (A-1) := by
  unfold BParams at *
  omega

theorem conjugate_B {A B C D : Nat} (h : BParams A B C D) :
    conjugate (BShape A B C D) = BShape (D+1) (C+1) (B-1) (A-1) := by
  unfold BParams at h
  let f := fun j => ((BShape A B C D).filter (fun x => j < x)).length
  change (List.range A).map f = _
  have h₀ : f 0 = D+1 := by simp [f,BShape,twos,ones,show 0 < A by omega]; omega
  have h₁ : f 1 = C+1+1 := by
    simp [f,BShape,twos,ones,show 1 < A by omega,show 0 < B by omega]
  have hm : (List.range' 2 (B-1)).map f = twos (B-1) := by
    have e : (List.range' 2 (B-1)).map f = (List.range' 2 (B-1)).map (fun _ => 2) := by
      apply List.map_congr_left
      intro j hj
      obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp hj
      simp [f,BShape,twos,ones,List.filter_cons,List.filter_replicate,List.filter_append]
      split <;> try omega
      all_goals split <;> try omega
      all_goals split <;> first | omega | rfl
    rw [e,List.map_const',List.length_range']; rfl
  have ht : (List.range' (B+1) (A-B-1)).map f = ones (A-B-1) := by
    have e : (List.range' (B+1) (A-B-1)).map f =
        (List.range' (B+1) (A-B-1)).map (fun _ => 1) := by
      apply List.map_congr_left
      intro j hj
      obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp hj
      simp [f,BShape,twos,ones,List.filter_cons,List.filter_replicate,List.filter_append]
      split <;> try omega
      all_goals split <;> try omega
      all_goals split <;> first | omega | rfl
    rw [e,List.map_const',List.length_range']; rfl
  have hr : List.range A =
      0 :: 1 :: (List.range' 2 (B-1) ++ List.range' (B+1) (A-B-1)) := by
    rw [List.range_eq_range',show B+1 = 2+1*(B-1) by omega,List.range'_append]
    conv => lhs; arg 2; rw [show A = B-1 + (A-B-1) + 2 by omega]
    rw [List.range'_succ,List.range'_succ]
  rw [hr,List.map_cons,List.map_cons,List.map_append,h₀,h₁,hm,ht,BShape,
      show A-1-(B-1)-1=A-B-1 by omega]
  rfl

theorem word_second (A B C D : Nat) (hc : 1 ≤ C) (hd : 1 ≤ D) :
    word (secondPair A B C D) =
      gaps (B-1) ++ bars C ++ gaps 1 ++ bars D ++ gaps (A-1) := by
  unfold secondPair
  rw [List.append_assoc _ _ [A],List.append_assoc _ [2],← List.append_assoc [2],
    word_bridge _ _ (by simp),word_bridge _ _ (by simp),word_part,
    Nat.sub_add_cancel hc,Nat.sub_add_cancel hd]
  simp [List.append_assoc]

theorem transpose_one {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (c d : Nat) :
    transpose (firstPair p q c d) = secondPair (d+1) (c+1) (q-1) (p-1) := by
  apply word_injective (transpose_valid _)
  · simp [Valid,secondPair,ones,List.mem_replicate] <;> intro i hi <;> omega
  rw [word_transpose,word_second _ _ _ _ (by omega) (by omega),firstPair,
    word_post (by simp),word_pre _ (by simp),word_pair]
  simp only [dual_append,dual_gaps,dual_bars,Nat.add_sub_cancel,List.append_assoc]

theorem transpose_three {p q c : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hc : 1 ≤ c) (d : Nat) :
    transpose (thirdPair p q c d) = fourthPair (d+c+2) (c+1) (q-1) (p-1) := by
  apply word_injective (transpose_valid _)
  · simp [Valid,fourthPair,secondPair,ones,List.mem_replicate]
    constructor; omega; intro i hi; omega
  have e : word (thirdPair p q c d) =
      bars c ++ gaps (p-1) ++ bars 1 ++ gaps (q-1) ++ bars c ++ gaps 1 ++ bars d := by
    unfold thirdPair
    rw [word_post (by simp),List.append_assoc _ _ [2],List.append_assoc,
      word_pre _ (by simp),show [p,q] = [p] ++ [q] from rfl,List.append_assoc [p],
      ← List.append_assoc [q],word_append (by simp) (by simp),
      word_bridge _ _ (by simp),word_part,word_part,Nat.sub_add_cancel hc]
    simp [List.append_assoc,bars]
  have r : fourthPair (d+c+2) (c+1) (q-1) (p-1) =
      [d+1] ++ secondPair (c+1) (c+1) (q-1) (p-1) := by
    rw [fourthPair,show d+c+2-(c+1)=d+1 by omega]; rfl
  rw [word_transpose,e,r,word_append (by simp) (by simp [secondPair]),word_part,
    word_second _ _ _ _ (by omega) (by omega)]
  simp only [dual_append,dual_gaps,dual_bars,Nat.add_sub_cancel,List.append_assoc]
  rfl

theorem transpose_five_left {a : Nat} (ha : 4 ≤ a) :
    transpose [2,a,1,2,1] = [2,3] ++ ones (a-2) ++ [2,1] := by
  apply word_injective (transpose_valid _)
  · simp [Valid,ones,List.mem_replicate] <;> intro i hi <;> omega
  rw [word_transpose,show [2,3]=[2]++[3] from rfl,List.append_assoc [2],
    List.append_assoc [2],word_append (by simp) (by simp),
    word_bridge _ _ (by simp),show a-2+1 = a-1 by omega]
  simp [word,dual,bars,gaps]

theorem transpose_five_right {a : Nat} (ha : 4 ≤ a) :
    transpose [2,1,2,a,1] = [2] ++ ones (a-2) ++ [2,3,1] := by
  apply word_injective (transpose_valid _)
  · simp [Valid,ones,List.mem_replicate] <;> intro i hi <;> omega
  rw [word_transpose,word_bridge _ _ (by simp),show a-2+1 = a-1 by omega]
  simp [word,dual,bars,gaps]

theorem transpose_two {a b c d : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (hd : 1 ≤ d) :
    transpose (secondPair a b c d) = firstPair (d+1) (c+1) (b-1) (a-1) := by
  have e := transpose_one (p:=d+1) (q:=c+1) (by omega) (by omega) (b-1) (a-1)
  rw [Nat.sub_add_cancel ha,Nat.sub_add_cancel hb,Nat.add_sub_cancel,Nat.add_sub_cancel] at e
  rw [← e,transpose_transpose]
  exact ⟨by simp [firstPair],first_valid (by omega) (by omega) _ _⟩

theorem transpose_four {a b c d : Nat} (ha : b < a) (hb : 2 ≤ b)
    (hc : 1 ≤ c) (hd : 1 ≤ d) :
    transpose (fourthPair a b c d) = thirdPair (d+1) (c+1) (b-1) (a-b-1) := by
  have e := transpose_three (p:=d+1) (q:=c+1) (c:=b-1) (by omega) (by omega)
    (by omega) (a-b-1)
  rw [show a-b-1+(b-1)+2=a by omega,Nat.sub_add_cancel (by omega : 1 ≤ b),
    Nat.add_sub_cancel,Nat.add_sub_cancel] at e
  rw [← e,transpose_transpose]
  simp [Valid,thirdPair,ones,List.mem_replicate] <;> intro i hi <;> omega

theorem BRows.mapTranspose {α β : Row} {A B C D : Nat} (h : BParams A B C D)
    (m : BRows α β A B C D) :
    BRows (transpose α) (transpose β) (D+1) (C+1) (B-1) (A-1) := by
  unfold BParams at h
  rcases m with m|m|m|m|⟨rfl,rfl,rfl,m⟩|⟨rfl,rfl,rfl,m⟩
  · change Matches _ _ (firstPair A B C D) (firstPair B A C D) at m
    have t := m.mapTranspose
    rw [transpose_one (by omega) (by omega),transpose_one (by omega) (by omega)] at t
    exact Or.inr (Or.inl t)
  · change Matches _ _ (secondPair A B C D) (secondPair A B D C) at m
    have t := m.mapTranspose
    rw [transpose_two (by omega) (by omega) (by omega) (by omega),
      transpose_two (by omega) (by omega) (by omega) (by omega)] at t
    exact Or.inl t
  · change Matches _ _ (thirdPair A B C (D-C-1)) (thirdPair B A C (D-C-1)) at m
    have t := m.mapTranspose
    rw [transpose_three (by omega) (by omega) (by omega),
      transpose_three (by omega) (by omega) (by omega),
      show D-C-1+C+2=D+1 by omega] at t
    exact Or.inr (Or.inr (Or.inr (Or.inl t)))
  · change Matches _ _ (fourthPair A B C D) (fourthPair A B D C) at m
    have t := m.mapTranspose
    rw [transpose_four (by omega) (by omega) (by omega) (by omega),
        transpose_four (by omega) (by omega) (by omega) (by omega),
        show A-B-1=A-1-(B-1)-1 by omega] at t
    exact Or.inr (Or.inr (Or.inl t))
  · have t := m.mapTranspose
    rw [transpose_five_left (by omega),transpose_five_right (by omega),
      show A-2=A-1-(3-1)-1+2 by omega] at t
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl,t⟩))))
  · have t := m.mapTranspose
    have e : D-2-1+2 = D+1-2 := by omega
    rw [e,← transpose_five_left (by omega),← transpose_five_right (by omega),
      transpose_transpose,transpose_transpose] at t
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,t⟩))))
    all_goals simp [Valid]

theorem omegaB {α β : Row} {A B C D : Nat} (hp : BParams A B C D)
    (ha : Valid α) (hb : Valid β) :
    TomNear α β (BShape A B C D) ↔
      TomNear (transpose α) (transpose β) (conjugate (BShape A B C D)) := by
  have hm : BRows (firstPair A B C D) (firstPair B A C D) A B C D :=
    Or.inl ⟨Or.inl rfl,Or.inl rfl⟩
  have hB := hp.1
  have hA := hp.2.1
  have hg : Valid (firstPair A B C D) := ⟨by simp [firstPair],first_valid (by omega) (by omega) _ _⟩
  have hd : Valid (firstPair B A C D) := ⟨by simp [firstPair],first_valid (by omega) (by omega) _ _⟩
  have h := Giambelli.six_families hp hg.2 hd.2 hm
  have t := Giambelli.six_families hp.dual (transpose_valid _).2 (transpose_valid _).2
    (hm.mapTranspose hp)
  rw [conjugate_B hp,change_reference h,change_reference t]
  exact transpose_diff_iff ha hb hg hd

end Tom41
