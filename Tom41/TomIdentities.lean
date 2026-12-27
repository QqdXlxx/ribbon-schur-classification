import Tom41.Families

/-!
# The five differences of Tom, Theorem 3.6
The same two-hook determinant as in §6 with C = 0.
This is a local reproof by joins, with no LR coefficients as inputs.
-/
namespace Tom41.Families
open Tableaux Tableaux.Diagram

def bridge (a b d : Nat) := [a] ++ ones d ++ [b]

theorem flip {a b : Nat} (ha : 0 < a) (hb : 0 < b) (d : Nat) (w : Row) :
    coeff ribbon (bridge a b d) w = coeff ribbon (bridge b a d) w := by
  have h : Composition (bridge b a d) := by
    intro i hi; simp [bridge,ones,List.mem_replicate] at hi; omega
  have e : (bridge b a d).reverse = bridge a b d := by
    simp [bridge,rev_ones,List.reverse_append]
  rw [← e,coeff_reverse _ h]

theorem hook_end {b : Nat} (a d : Nat) (hb : 0 < b) (w : Row) :
    blockCoeff (hook a (d+1)) [b] w = coeff ribbon (bridge a b (d+1)) w +
      coeff ribbon (bridge a (b+1) d) w := by
  have h : hook a (d+1) = (a :: ones d) ++ [1] :=
    congrArg (a :: ·) (ones_add d 1)
  have e := ribbon_product (a:=1) (by decide) hb (a :: ones d) [] w
  rw [← h,Nat.add_comm 1 b] at e
  simpa [bridge,hook] using e

theorem tom1 {a b : Nat} (ha : 0 < a) (hb : 0 < b) (d : Nat) :
    Diff (bridge (b+1) a d) (bridge b (a+1) d) (hookDet a b 0 (d+1)) := by
  intro w
  have e := hook_end a d hb w
  have f := hook_end b d ha w
  rw [flip ha hb,flip ha (Nat.succ_pos b)] at e
  change (coeff ribbon _ w : Int) = _ +
    ((blockCoeff (hook a (d+1)) [b] w : Int) - blockCoeff (hook b (d+1)) [a] w)
  rw [e,f]; simp only [Nat.succ_eq_add_one]; omega

theorem tom3 {a b : Nat} (ha : 0 < a) (hb : 0 < b) (d : Nat) :
    Diff (ones (d+1) ++ [a,b]) (ones (d+1) ++ [b,a]) (hookDet a b 0 (d+1)) := by
  have eq := (family_one_iff ha hb 0 (d+1) (hookDet a b 0 (d+1))).mpr
    (fun w => by unfold hookDet; omega)
  simpa [firstPair,ones] using eq

theorem tom2 {a b : Nat} (ha : 0 < a) (hb : 0 < b) (d : Nat) :
    Diff ([a,b+1] ++ ones d) ([b,a+1] ++ ones d) (hookDet a b 0 (d+1)) := by
  intro w
  have e := block_congr_right (ones (d+1)) [b,a] [a,b] w (reverse_two_rows hb ha)
  have u := ribbon_product (a:=1) (by decide) ha (ones d) [b] w
  have v := ribbon_product (a:=1) (by decide) hb (ones d) [a] w
  rw [← show ones (d+1) = ones d ++ [1] from ones_add d 1,Nat.add_comm 1 a] at u
  rw [← show ones (d+1) = ones d ++ [1] from ones_add d 1,Nat.add_comm 1 b] at v
  have ha' : Composition ([a,b+1] ++ ones d) := by
    intro i hi; simp [ones,List.mem_replicate] at hi; omega
  have hb' : Composition ([b,a+1] ++ ones d) := by
    intro i hi; simp [ones,List.mem_replicate] at hi; omega
  have x := coeff_reverse _ ha' w
  have y := coeff_reverse _ hb' w
  rw [show ([a,b+1] ++ ones d).reverse = ones d ++ [b+1,a] by simp [rev_ones]] at x
  rw [show ([b,a+1] ++ ones d).reverse = ones d ++ [a+1,b] by simp [rev_ones]] at y
  have t := tom3 ha hb d w
  omega

theorem tom4 {a b : Nat} (ha : 0 < a) (hb : 0 < b) (d : Nat) :
    Diff ([1,a] ++ ones d ++ [b]) ([1,b] ++ ones d ++ [a]) (hookDet a b 0 (d+1)) := by
  intro w
  have e := block_congr_right [1] _ _ w (flip ha hb d)
  have u := ribbon_product (a:=1) (by decide) ha [] (ones d ++ [b]) w
  have v := ribbon_product (a:=1) (by decide) hb [] (ones d ++ [a]) w
  have t := tom1 ha hb d w
  have x := flip (a:=a+1) (by omega) hb d w
  simp only [bridge,Nat.add_comm 1 a,Nat.add_comm 1 b,List.nil_append,List.cons_append] at e u v t x ⊢
  omega

theorem tom5 {a b : Nat} (ha : b < a) (hb : 0 < b) (d : Nat) :
    Diff ([b] ++ ones d ++ [b+1,a-b]) ([b+1] ++ ones d ++ [b,a-b])
      (hookDet a b 0 (d+1)) := by
  intro w
  have e := block_congr_right [a-b] _ _ w (flip hb (b:=b+1) (by omega) d)
  rw [block_swap,block_swap [a-b]] at e
  have u := ribbon_product (a:=b+1) (b:=a-b) (by omega) (by omega) ([b] ++ ones d) [] w
  have v := ribbon_product (b:=a-b) hb (by omega) ([b+1] ++ ones d) [] w
  rw [show b+1+(a-b)=a+1 by omega] at u
  rw [show b+(a-b)=a by omega] at v
  have t := tom1 (a:=a) (by omega) hb d w
  simp only [bridge,List.append_assoc,List.cons_append,List.nil_append] at e u v t ⊢
  omega

theorem five_signed {a b d : Nat} {α β : Row} (ha : b ≤ a) (hb : 2 ≤ b)
    (hα : Composition α) (hβ : Composition β) (hm : Rows31 α β a b d) (w : Row) :
    (tomCoeff ribbon α w : Int) - tomCoeff ribbon β w = hookDet a (b-1) 0 (d+1) w := by
  have hu : 0 < a := by omega
  have hv : 0 < b-1 := by omega
  have hd : Diff α β (hookDet a (b-1) 0 (d+1)) := by
    rcases hm with h|h|h|h|h
    · apply (match_near hα hβ h).mpr
      simpa only [bridge,show b-1+1=b by omega] using tom1 hu hv d
    · apply (match_near hα hβ h).mpr
      simpa only [show b-1+1=b by omega] using tom2 hu hv d
    · exact (match_near hα hβ h).mpr (tom3 hu hv d)
    · exact (match_near hα hβ h).mpr (tom4 hu hv d)
    · apply (match_near hα hβ h).mpr
      simpa only [show b-1+1=b by omega, show a-(b-1)=a-b+1 by omega]
        using tom5 (a:=a) (by omega) hv d
  rw [tom_eq_coeff,tom_eq_coeff]
  have := hd w
  omega

/-- The rank-two Giambelli input includes Tom's two long rows as C = 0. -/
def RankTwoFormula : Prop :=
  ∀ A B C D : Nat, 1 ≤ B → B < A → C < D → ∀ w,
    hookDet A B C D w = (tomCoeff straight (BShape A B C D) w : Int)

theorem RankTwoFormula.english (h : RankTwoFormula) : GiambelliTwo := by
  intro A B C D hp
  exact h A B C D (Nat.le_trans (by decide) hp.1) hp.2.1 hp.2.2.2

theorem tom36 (h : RankTwoFormula) {α β ν : Row} (hα : Composition α)
    (hβ : Composition β) (hm : Cases31 α β ν) : TomNear α β ν := by
  obtain ⟨a,b,d,hb,ha,rfl,hm⟩ := hm
  intro w
  rw [five_signed ha hb hα hβ hm]
  have e := h a (b-1) 0 (d+1) (by omega) (by omega) (by omega) w
  simpa [BShape,twos,show b-1+1=b by omega] using e

theorem formula_at_two_rows {a b : Nat} (ha : b < a) (hb : 0 < b) (w : Row) :
    hookDet a b 0 1 w = (tomCoeff straight [a,b+1] w : Int) := by
  have h := tom1 (a:=a) (by omega) hb 0 w
  have h' := two_row_identity (a:=a) (b:=b+1) (by omega) (by omega) w
  rw [tom_eq_coeff]
  simp [bridge,ones] at h h'
  omega

end Tom41.Families
