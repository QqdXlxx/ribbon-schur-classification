import Tom41.Duality
import Tom41.Hook
/-! # Transposition for the range of Tom's Corollary 3.2
Rather than invoke the ω-involution on arbitrary straight Schur functions,
use a ribbon difference representing each of the two straight functions.
Transposing such differences has already been proved on arbitrary words.
-/
namespace Tom41
open Cut Tableaux Tableaux.Diagram Duality Families

theorem change_reference {α β γ δ ν : Row} (h : TomNear γ δ ν) :
    TomNear α β ν ↔ SameDiff α β γ δ := by
  unfold TomNear SameDiff
  apply forall_congr'; intro z; rw [h z]

theorem conj_pair (g : RankTwoFormula) {a c : Nat} (ha : 2 ≤ a)
    (hc : 1 ≤ c) (d : Nat) :
    TomNear (transpose (bridge (c+1) (c+d+1) (a-2)))
      (transpose (bridge c (c+d+2) (a-2))) ([a] ++ twos c ++ ones d) := by
  have hD : c-1 < c+d := by omega
  have h := (family_one_iff (A:=a) (B:=1) (by omega) (by decide) (c-1) (c+d)
    (hookDet a 1 (c-1) (c+d))).mpr (fun w => by unfold hookDet;omega)
  have e : BShape a 1 (c-1) (c+d) = [a] ++ twos c ++ ones d := by
    rw [BShape,show c+d-(c-1)-1 = d by omega]
    have h2 : twos c = 2::twos (c-1) := by
      cases c with
      | zero => omega
      | succ n => exact List.replicate_succ
    rw [h2]; rfl
  have he : ones c = 1 :: ones (c-1) := by
    cases c with
    | zero => omega
    | succ n => exact List.replicate_succ
  have he' : ones (c+d+1) = ones (c+d) ++ [1] := ones_add _ _
  have h1 : transpose (bridge (c+1) (c+d+1) (a-2)) = firstPair a 1 (c-1) (c+d) := by
    rw [bridge,transpose31,show a-2+2=a by omega,show c+1-1=c by omega,
        show c+d+1-1=c+d by omega]
    exact congrArg (fun z => (ones (c+d) ++ [a]) ++ z) he |>.trans (by simp [firstPair,List.append_assoc])
  have h2 : transpose (bridge c (c+d+2) (a-2)) = firstPair 1 a (c-1) (c+d) := by
    rw [bridge,transpose31,show a-2+2=a by omega,show c+d+2-1=c+d+1 by omega,he']
    simp [firstPair,List.append_assoc]
  rw [h1,h2,← e]
  intro z
  rw [tom_eq_coeff,tom_eq_coeff,← g _ _ _ _ (by decide) (by omega) hD]
  have := h z
  omega

theorem omega32 (g : RankTwoFormula) {α β : Row} {a c d : Nat}
    (hα : Valid α) (hβ : Valid β) (ha : 2 ≤ a) (hc : 1 ≤ c) :
    Near α β ([a] ++ twos c ++ ones d) ↔
    Near (transpose α) (transpose β) ([c+d+1,c+1] ++ ones (a-2)) := by
  have hx : Valid (bridge (c+1) (c+d+1) (a-2)) := by
    simp [Valid,bridge,ones,List.mem_replicate]; intro i hi; omega
  have hy : Valid (bridge c (c+d+2) (a-2)) := by
    simp [Valid,bridge,ones,List.mem_replicate]; constructor; omega; intro i hi; omega
  have e : TomNear (bridge (c+1) (c+d+1) (a-2))
      (bridge c (c+d+2) (a-2)) ([c+d+1,c+1] ++ ones (a-2)) :=
    tom36 g hx.2 hy.2 ⟨c+d+1,c+1,a-2,by omega,by omega,rfl,
      Or.inl ⟨Or.inl rfl,Or.inl rfl⟩⟩
  rw [← near_iff,← near_iff,change_reference (conj_pair g ha hc d),change_reference e,
      transpose_diff_iff hα hβ (transpose_valid _) (transpose_valid _),
      transpose_transpose hx,transpose_transpose hy]

theorem rows32_by_duality {α β : Row} {a c d : Nat}
    (hα : Valid α) (hβ : Valid β) (ha : 2 ≤ a) (hc : 1 ≤ c) :
    Rows31 (transpose α) (transpose β) (c+d+1) (c+1) (a-2) ↔
      Rows32 α β a c d ∨ (c = 1 ∧ BoundaryRows32 α β a d) := by
  by_cases h₁ : c = 1
  · subst c
    simpa only [true_and,eq_self] using (rows31_transposed_boundary (d:=d) hα hβ ha)
  · simpa only [h₁,false_and,or_false] using
      (rows31_transposed_regular (c:=c) (d:=d) hα hβ ha (by omega))

theorem second_table_sufficient (g : RankTwoFormula) {α β ν : Row} (h : Legal α β ν)
    (hm : Cases32Extended α β ν) : Near α β ν := by
  rcases hm with ⟨a,c,d,ha,hc,rfl,m⟩|m
  · apply (omega32 g h.left_valid h.right_valid ha hc).mpr
    have hr := (rows32_by_duality (d:=d) h.left_valid h.right_valid ha hc).mpr (Or.inl m)
    apply (near_iff _ _ _).mp
    exact tom36 g (transpose_valid _).2 (transpose_valid _).2
      ⟨c+d+1,c+1,a-2,by omega,by omega,rfl,hr⟩
  · exact (near_iff _ _ _).mp (tom36 g h.left h.right m.cases31)

/-- Corollary 3.2 requires no global ω hypothesis after this reduction. -/
theorem second_table (g : RankTwoFormula) (h31 : Theorem31 Near) :
    Corollary32Extended Near := by
  intro α β ν h hs
  refine ⟨fun he => ?_,second_table_sufficient g h⟩
  have hr := h.two_rows (fun heq => by subst β; exact no_self _ _ he)
  obtain ⟨a,c,d,ha,hc,rfl⟩ := shape32 h.shape (Nat.le_antisymm hs (he.second_lower h))
  have ht := h.transpose32 ha hc hr
  have e := (omega32 (d:=d) g h.left_valid h.right_valid ha hc).mp he
  have h₃ : third ([c+d+1,c+1] ++ ones (a-2)) ≤ 1 := by
    cases (a-2) <;> simp [third,ones,List.replicate_succ]
  have m := (h31 _ _ _ ht h₃).mp e
  have ht' := (cases31_shape (by omega) (by omega)).mp m
  rcases (rows32_by_duality (d:=d) h.left_valid h.right_valid ha hc).mp ht' with t|⟨rfl,t⟩
  · exact Or.inl ⟨a,c,d,ha,hc,rfl,t⟩
  · exact Or.inr ⟨a,d,ha,rfl,t⟩

/-- The complete reverse direction now has one remaining input. -/
theorem all_tables_sufficient (g : RankTwoFormula) {α β ν : Row}
    (h : Legal α β ν) (hm : TomCases α β ν) : TomNear α β ν := by
  rcases hm with m|m|m
  · exact tom36 g h.left h.right m
  · exact (near_iff _ _ _).mpr (second_table_sufficient g h (Or.inl m))
  · obtain ⟨A,B,C,D,hp,rfl,hr⟩ := (casesB_iff_english _ _ _).mp m
    exact sufficient g.english hp h.left h.right hr
end Tom41
