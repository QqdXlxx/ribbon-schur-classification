import Tom41.Target
/-!
# Cancellations in the six identities, English manuscript §6

We retain the sign of each ordered difference. Family 3 can be obtained
from Family 1 without rearranging a triple product. Append a column
to a pair of mutually reversed ribbons with identical terminal ones.
The two possible joins give the desired cancellation.
-/
namespace Tom41.Families
open Tableaux Tableaux.Diagram

def hook (p d : Nat) : Row := p :: ones d
def firstPair (p q c d : Nat) : Row := ones d ++ [p,q] ++ ones c
def thirdPair (p q c d : Nat) : Row :=
  ones c ++ [p,q] ++ ones (c-1) ++ [2] ++ ones d

theorem rev_ones (c : Nat) : (ones c).reverse = ones c := by simp [ones]
theorem rev_first (p q c d : Nat) :
    (firstPair p q c d).reverse = firstPair q p d c := by
  simp [firstPair,rev_ones,List.reverse_append,List.append_assoc]

theorem first_valid {p q : Nat} (hp : 0 < p) (hq : 0 < q) (c d : Nat) :
    Composition (firstPair p q c d) := by
  intro i hi
  simp [firstPair,ones,List.mem_replicate] at hi
  omega

theorem first_reverse {p q : Nat} (hp : 0 < p) (hq : 0 < q) (c d : Nat) (w : Row) :
    coeff ribbon (firstPair q p d c) w = coeff ribbon (firstPair p q c d) w := by
  rw [← rev_first,coeff_reverse _ (first_valid hp hq _ _)]

theorem join_hook {p q : Nat} (hp : 0 < p) (hq : 0 < q) (c d : Nat) (w : Row) :
    blockCoeff (hook p d) (hook q c) w =
      coeff ribbon (firstPair p q c d) w + coeff ribbon (ones d ++ (p+q)::ones c) w := by
  have h : Composition (hook p d) := by
    intro i hi; simp [hook,ones,List.mem_replicate] at hi; omega
  have e := block_congr_right (hook q c) (hook p d).reverse (hook p d) w
    (coeff_reverse _ h)
  rw [block_swap,block_swap (hook q c)] at e
  rw [← e]
  have er : (hook p d).reverse = ones d ++ [p] := by simp [hook,rev_ones]
  rw [er]
  simpa [hook,firstPair,List.append_assoc] using ribbon_product hp hq (ones d) (ones c) w

def Diff (α β : Row) (ν : Row → Int) : Prop :=
  ∀ w, (coeff ribbon α w : Int) = coeff ribbon β w + ν w

/-- The two-hook identity is an explicit mathematical input. -/
def HookIdentity (A B C D : Nat) (ν : Row → Int) : Prop :=
  ∀ w, (blockCoeff (hook A D) (hook B C) w : Int) =
    blockCoeff (hook B D) (hook A C) w + ν w

theorem family_one_iff {A B : Nat} (ha : 0 < A) (hb : 0 < B) (C D : Nat) (ν : Row → Int) :
    Diff (firstPair A B C D) (firstPair B A C D) ν ↔ HookIdentity A B C D ν := by
  unfold Diff HookIdentity
  apply forall_congr'
  intro w
  rw [join_hook ha hb,join_hook hb ha,Nat.add_comm B A]
  omega

theorem ones_add (c d : Nat) : ones (c+d) = ones c ++ ones d := by
  induction c with
  | zero => simp [ones]
  | succ c ih =>
    rw [Nat.succ_add]
    unfold ones at *
    rw [List.replicate_succ, List.replicate_succ (n:=c), List.cons_append, ih]

theorem ones_last {c : Nat} (hc : 0 < c) : ones c = ones (c-1) ++ [1] := by
  cases c with
  | zero => omega
  | succ c =>
    change List.replicate (c+1) 1 = List.replicate c 1 ++ [1]
    exact ones_add c 1

theorem append_column (p q c d : Nat) (hc : 0 < c) (w : Row) :
    blockCoeff (firstPair p q c c) (ones (d+1)) w =
      coeff ribbon (firstPair p q (c+(d+1)) c) w +
      coeff ribbon (thirdPair p q c d) w := by
  have end1 : firstPair p q c c = (ones c ++ [p,q] ++ ones (c-1)) ++ [1] := by
    change (ones c ++ [p,q]) ++ ones c = _
    exact (congrArg ((ones c ++ [p,q]) ++ ·) (ones_last hc)).trans (List.append_assoc _ _ _).symm
  have end2 : ones (d+1) = 1 :: ones d := List.replicate_succ
  have add : ones (c+(d+1)) = ones c ++ ones (d+1) := ones_add c (d+1)
  rw [end1,end2,ribbon_product (by decide) (by decide),← end1]
  simp [thirdPair,firstPair,add,end2,List.append_assoc]

theorem family_three_iff {A B C : Nat} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (d : Nat) (ν : Row → Int) :
    Diff (thirdPair A B C d) (thirdPair B A C d) ν ↔
    Diff (firstPair A B C (C+(d+1))) (firstPair B A C (C+(d+1))) ν := by
  unfold Diff
  apply forall_congr'
  intro w
  have h := block_congr_right (ones (d+1)) _ _ w (first_reverse ha hb C C)
  rw [block_swap,block_swap (ones _),append_column _ _ _ _ hc,append_column _ _ _ _ hc,
    first_reverse ha hb C (C+(d+1)), first_reverse hb ha C (C+(d+1))] at h
  omega

theorem family_five_iff (A : Nat) (ha : 0 < A) (ν : Row → Int) :
    Diff [2,A,1,2,1] [2,1,2,A,1] ν ↔ Diff (thirdPair A 3 1 0) (thirdPair 3 A 1 0) ν := by
  unfold Diff
  apply forall_congr'
  intro w
  have e := block_swap [2,A,1] [2,1] w
  have u := ribbon_product (a:=1) (b:=2) (by decide) (by decide) [2,A] [1] w
  have v := ribbon_product (a:=1) (b:=2) (by decide) (by decide) [2] [A,1] w
  have x := coeff_reverse [2,3,A,1] (by simp [ha]) w
  have y := coeff_reverse [2,A,3,1] (by simp [ha]) w
  change (coeff ribbon [2,A,1,2,1] w : Int) = _ ↔ (coeff ribbon [1,A,3,2] w : Int) =
    (coeff ribbon [1,3,A,2] w : Int) + ν w
  simp only [List.reverse_cons, List.reverse_nil,List.nil_append,List.cons_append,
    show 1+2=3 by decide] at u v x y
  omega

def secondPair (A B C D : Nat) : Row := [B] ++ ones (C-1) ++ [2] ++ ones (D-1) ++ [A]
def fourthPair (A B C D : Nat) : Row := (A-B) :: secondPair B B C D

theorem right_hook {p : Nat} (hp : 0 < p) (d : Nat) (s w : Row) :
    blockCoeff s (hook p d) w = blockCoeff s (ones d ++ [p]) w := by
  have h : Composition (hook p d) := by
    intro i hi; simp [hook,ones,List.mem_replicate] at hi; omega
  have e := block_congr_right s (hook p d).reverse (hook p d) w (coeff_reverse _ h)
  simpa [hook,rev_ones] using e.symm

theorem second_join {A C D : Nat} (B : Nat) (ha : 0 < A)
    (hc : 0 < C) (hd : 0 < D) (w : Row) :
    blockCoeff (hook B C) (hook A D) w =
      coeff ribbon (B :: (ones (C+D) ++ [A])) w + coeff ribbon (secondPair A B C D) w := by
  have e : hook B C = (B :: ones (C-1)) ++ [1] := by
    exact congrArg (B :: ·) (ones_last hc)
  have l : ones D = 1 :: ones (D-1) := by
    cases D with
    | zero => omega
    | succ d => exact List.replicate_succ
  rw [right_hook ha,e,l,show (1 :: ones (D-1)) ++ [A] = 1 :: (ones (D-1) ++ [A]) from rfl]
  rw [ribbon_product (by decide) (by decide)]
  rw [← e, show 1 :: (ones (D-1) ++ [A]) = ones D ++ [A] by rw [l]; rfl]
  simp [hook,secondPair,ones_add,List.append_assoc]

theorem family_two_iff {A C D : Nat} (B : Nat) (ha : 0 < A)
    (hc : 0 < C) (hd : 0 < D) (ν : Row → Int) :
    Diff (secondPair A B C D) (secondPair A B D C) ν ↔ HookIdentity A B C D ν := by
  unfold Diff HookIdentity
  apply forall_congr'
  intro w
  rw [block_swap,second_join B ha hc hd,second_join B ha hd hc,Nat.add_comm D C]
  omega

theorem second_reverse {A B : Nat} (ha : 0 < A) (hb : 0 < B) (C D : Nat) (w : Row) :
    coeff ribbon (secondPair B A D C) w = coeff ribbon (secondPair A B C D) w := by
  have h : Composition (secondPair A B C D) := by
    intro i hi
    simp [secondPair,ones,List.mem_replicate] at hi
    omega
  have e : (secondPair A B C D).reverse = secondPair B A D C := by
    simp [secondPair,List.reverse_append,rev_ones,List.append_assoc]
  rw [← e,coeff_reverse _ h]

theorem fourth_join {A B : Nat} (ha : B < A) (hb : 0 < B) (C D : Nat) (w : Row) :
    blockCoeff [A-B] (secondPair B B C D) w =
      coeff ribbon (fourthPair A B C D) w + coeff ribbon (secondPair B A C D) w := by
  let t := ones (C-1) ++ [2] ++ ones (D-1) ++ [B]
  have e := ribbon_product (a:=A-B) (by omega) hb [] t w
  rw [Nat.sub_add_cancel (by omega : B ≤ A)] at e
  simpa [fourthPair,secondPair,t,List.append_assoc] using e

theorem family_four_iff {A B : Nat} (ha : B < A) (hb : 0 < B) (C D : Nat) (ν : Row → Int) :
    Diff (fourthPair A B C D) (fourthPair A B D C) ν ↔
    Diff (secondPair A B C D) (secondPair A B D C) ν := by
  unfold Diff
  apply forall_congr'
  intro w
  have h := block_congr_right [A-B] _ _ w (second_reverse hb hb C D)
  rw [fourth_join ha hb,fourth_join ha hb,
    second_reverse (by omega : 0 < A) hb C D,second_reverse (by omega : 0 < A) hb D C] at h
  omega

def sixthPair (d : Nat) := [2,3] ++ ones (d+2) ++ [2,1]
def sixthMate (d : Nat) := [2] ++ ones (d+2) ++ [2,3,1]

theorem family_six_iff (d : Nat) (ν : Row → Int) :
    Diff (sixthPair d) (sixthMate d) ν ↔
      Diff (fourthPair 3 2 2 (d+3)) (fourthPair 3 2 (d+3) 2) ν := by
  unfold Diff
  apply forall_congr'
  intro w
  let p : Row := [2,1]
  let q : Row := [2] ++ ones (d+2) ++ [2,1]
  have e : coeff ribbon (p ++ q) w + coeff ribbon (sixthPair d) w =
      coeff ribbon (q ++ p) w + coeff ribbon (sixthMate d) w := by
    have u := ribbon_product (a:=1) (b:=2) (by decide) (by decide) [2]
      (ones (d+2) ++ [2,1]) w
    have v := ribbon_product (a:=1) (b:=2) (by decide) (by decide)
      ([2] ++ ones (d+2) ++ [2]) [1] w
    have e := block_swap p q w
    simp only [sixthPair,sixthMate,p,q,List.append_assoc,List.cons_append,
      List.nil_append,show 1+2=3 by decide] at u v e ⊢
    omega
  have h : Composition (p ++ q) ∧ Composition (q ++ p) := by
    constructor <;> intro i h <;> simp [p,q,ones,List.mem_replicate] at h <;> omega
  have x : (p ++ q).reverse = fourthPair 3 2 (d+3) 2 := by
    simp [fourthPair,secondPair,p,q,List.reverse_append,rev_ones,List.append_assoc,
      show (d+3)-1 = d+2 by omega,show ones 1 = [1] from rfl]
  have y : (q ++ p).reverse = fourthPair 3 2 2 (d+3) := by
    simp [fourthPair,secondPair,p,q,List.reverse_append,rev_ones,List.append_assoc,
      show (d+3)-1 = d+2 by omega,show ones 1 = [1] from rfl]
  rw [← x,← y,coeff_reverse _ h.1,coeff_reverse _ h.2]
  omega

theorem match_near {α β x y : Row} {ν : Row → Int} (hα : Composition α) (hβ : Composition β)
    (m : Matches α β x y) : Diff α β ν ↔ Diff x y ν := by
  have right {a b : Row} (h : a = b ∨ a = b.reverse) : b = a ∨ b = a.reverse := by
    rcases h with rfl|rfl
    · exact Or.inl rfl
    exact Or.inr (List.reverse_reverse _).symm
  have eq {a b : Row} (h : Composition a) (e : b = a ∨ b = a.reverse)
      (w : Row) : coeff ribbon b w = coeff ribbon a w := by
    rcases e with rfl|rfl
    · rfl
    · exact coeff_reverse _ h w
  simp only [Diff,eq hα (right m.1),eq hβ (right m.2)]

/-- Every valid row of Table 1 gives exactly the same ordered difference.
No assumption concerning the Schur involution or the determinant identity
is necessary for the equivalence. -/
theorem six_iff_hook {α β : Row} {ν : Row → Int} {A B C D : Nat} (hp : BParams A B C D)
    (hα : Composition α) (hβ : Composition β) (m : BRows α β A B C D) :
    Diff α β ν ↔ HookIdentity A B C D ν := by
  obtain ⟨hb,ha,hc,hd⟩ := hp
  have hA : 0 < A := by omega
  have hB : 0 < B := by omega
  have hD : 0 < D := by omega
  have eq : C+(D-C-1+1) = D := by omega
  unfold BRows at m
  dsimp only at m
  rcases m with m|m|m|m|⟨rfl,rfl,rfl,m⟩|⟨rfl,rfl,rfl,m⟩
  · exact (match_near hα hβ m).trans (family_one_iff hA hB C D ν)
  · exact (match_near hα hβ m).trans (family_two_iff B hA hc hD ν)
  · apply (match_near hα hβ m).trans
    have h := family_three_iff hA hB hc (D-C-1) ν
    rw [eq] at h
    exact h.trans (family_one_iff hA hB C D ν)
  · exact (match_near hα hβ m).trans
      ((family_four_iff ha hB C D ν).trans (family_two_iff B hA hc hD ν))
  · exact (match_near hα hβ m).trans ((family_five_iff A hA ν).trans
      ((family_three_iff hA hB hc 0 ν).trans (family_one_iff hA hB 1 2 ν)))
  · apply (match_near hα hβ m).trans
    have h := family_six_iff (D-2-1) ν
    rw [show D-2-1+3 = D by omega] at h
    exact h.trans ((family_four_iff ha hB 2 D ν).trans (family_two_iff 2 hA hc hD ν))

def hookDet (A B C D : Nat) (w : Row) : Int :=
  (blockCoeff (hook A D) (hook B C) w : Int) - blockCoeff (hook B D) (hook A C) w

theorem six_signed {α β : Row} {A B C D : Nat} (hp : BParams A B C D)
    (hα : Composition α) (hβ : Composition β) (m : BRows α β A B C D) (w : Row) :
    (tomCoeff ribbon α w : Int) - tomCoeff ribbon β w = hookDet A B C D w := by
  have he : HookIdentity A B C D (hookDet A B C D) := by
    intro v; unfold hookDet; omega
  have hf := (six_iff_hook hp hα hβ m).mpr he w
  rw [tom_eq_coeff, tom_eq_coeff]
  omega

theorem table_same_difference {α β γ δ : Row} {A B C D : Nat} (hp : BParams A B C D)
    (hα : Composition α) (hβ : Composition β) (hγ : Composition γ) (hδ : Composition δ)
    (m : BRows α β A B C D) (m' : BRows γ δ A B C D) (w : Row) :
    (tomCoeff ribbon α w : Int) - tomCoeff ribbon β w =
      (tomCoeff ribbon γ w : Int) - tomCoeff ribbon δ w :=
  (six_signed hp hα hβ m w).trans (six_signed hp hγ hδ m' w).symm

/-- The specific instance of Giambelli still required for sufficiency. -/
def GiambelliTwo : Prop :=
  ∀ A B C D, BParams A B C D → ∀ w,
    hookDet A B C D w = (tomCoeff straight (BShape A B C D) w : Int)

theorem sufficient (g : GiambelliTwo) {α β : Row} {A B C D : Nat} (hp : BParams A B C D)
    (hα : Composition α) (hβ : Composition β) (m : BRows α β A B C D) :
    TomNear α β (BShape A B C D) :=
  fun w => (six_signed hp hα hβ m w).trans (g A B C D hp w)

end Tom41.Families
