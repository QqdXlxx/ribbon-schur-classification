import Tom41.Independence
import Tom41.TomIdentities

/-! # Comparing two differences in the h basis
A single integral test of degree recovers row count. We use hᵢ ↦ 3.
The evaluation of every ribbon with R rows is 3 * 2^(R-1).
-/
namespace Tom41.Tableaux
open Cut Diagram HIndep

theorem four_specialize (u v w r : Word)
    (h : ∀ z, coarseningSum u z - coarseningSum v z = coarseningSum w z - coarseningSum r z)
    (f : Row → Int) (hf : ∀ a b : Row, a.Perm b → f a = f b) :
    testRibbon f u - testRibbon f v  = testRibbon f w - testRibbon f r := by
  let terms := fun (x : Word) (k : Int) =>
    (cutSubsets x).map (fun t => (decode t,k * ribbonCoeff x t))
  let xs := terms u 1 ++ terms v (-1) ++ terms w (-1) ++ terms r 1
  have hs (x : Word) (k : Int) (p : Row × Int) (hp : p ∈ terms x k) : Composition p.1 := by
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hp
    exact (decode_valid t).2
  have hp (p : Row × Int) (h : p ∈ xs) : Composition p.1 := by
    rcases List.mem_append.mp h with h | hm
    · rcases List.mem_append.mp h with hm | hm
      · rcases List.mem_append.mp hm with h₁ | h₂
        · exact hs _ _ p h₁
        · exact hs _ _ p h₂
      · exact hs _ _ p hm
    · exact hs _ _ p hm
  have e (g : Row → Int) :
      total xs (fun p => p.2 * g p.1) = testRibbon g u - testRibbon g v - testRibbon g w + testRibbon g r := by
    have step (x : Word) (k : Int) :
        total (terms x k) (fun p => p.2 * g p.1) = k * testRibbon g x := by
      unfold terms
      rw [total,List.map_map]
      simp only [Function.comp_def,Int.mul_assoc]
      exact tot_mul _ _ _
    have plus (x y : List (Row × Int)) :
        total (x ++ y) (fun p => p.2 * g p.1) =
        total x (fun p => p.2 * g p.1) + total y (fun p => p.2 * g p.1) := by
      simp [total]
    unfold xs
    rw [plus,plus,plus,step,step,step,step]
    simp [Int.sub_eq_add_neg]
  have hz (z : Row) : total xs (fun p => p.2 * hMonomial p.1 z) = 0 := by
    rw [e (fun s => hMonomial s z)]
    change coarseningSum u z - coarseningSum v z - coarseningSum w z + coarseningSum r z = 0
    rw [h]
    omega
  have htest := hMonomial_specialize (xs := xs) (s := Prod.fst) (c := Prod.snd) hp hz f hf
  change total xs (fun p => p.2 * f p.1) = 0 at htest
  rw [e f] at htest
  omega


def degreeTest (a : Row) : Int := 3 ^ a.length

def term (w v : Word) := ribbonCoeff w v * degreeTest (decode v)

theorem term_false (b : Bool) (w v : Word) :
    term (b::w) (false::v) = (if b then -1 else 1) * term w v := by
  unfold term ribbonCoeff degreeTest
  rw [chiCoeff_cons, decode_length, decode_length]
  cases b <;> simp [Int.pow_succ,Int.neg_mul]

theorem term_true (w v : Word) :
    term (true::w) (true::v) = 3 * term w v := by
  unfold term ribbonCoeff degreeTest
  rw [chiCoeff_cons,decode_length,decode_length]
  simp only [List.count_cons_self,Int.pow_succ,ite_true,Int.mul_neg_one,
    Int.neg_mul_neg]
  simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem degree_sum (w : Word) :
    testRibbon degreeTest w = 3 * 2 ^ (w.count true) := by
  change total (cutSubsets w) (term w) = _
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false =>
      simp only [cutSubsets,total,List.map_map,Function.comp_def,term_false,
        Bool.false_eq_true,ite_false,Int.one_mul] at *
      simpa using ih
    | true =>
      unfold total
      rw [cutSubsets,List.map_append,List.sum_append,List.map_map,List.map_map]
      simp only [Function.comp_def,term_true,term_false,ite_true]
      change total (cutSubsets w) (fun v => 3 * term w v) + total (cutSubsets w) (fun v => -1 * term w v) = _
      rw [tot_mul _ _ 3,tot_mul _ _ (-1),ih,List.count_cons_self,Int.pow_succ]
      omega

theorem diff_test {α β γ δ : Row} (ha : Valid α) (hb : Valid β)
    (hg : Valid γ) (hd : Valid δ)
    (h : ∀ w, (tomCoeff ribbon α w : Int) - tomCoeff ribbon β w =
      (tomCoeff ribbon γ w : Int) - tomCoeff ribbon δ w)
    (f : Row → Int) (hf : ∀ a b : Row, a.Perm b → f a = f b) :
    testRibbon f (word α) - testRibbon f (word β) =
    testRibbon f (word γ) - testRibbon f (word δ) := by
  apply four_specialize _ _ _ _ _ f hf
  intro z
  have e := h z
  rw [tomCoeff_coarsening α ha,tomCoeff_coarsening β hb,
    tomCoeff_coarsening γ hg,tomCoeff_coarsening δ hd] at e
  exact e

theorem pow2_strict {i j : Nat} (h : i < j) : (2:Int)^i < 2^j := by
  have pos (n : Nat) : 0 < (2:Int)^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [Int.pow_succ]; omega
  induction j with
  | zero => omega
  | succ j ih =>
    rw [Int.pow_succ]
    by_cases hi : i = j
    · subst i; have := pos j; omega
    have := ih (by omega)
    have := pos j
    omega

theorem same_length {α β γ δ : Row} (ha : Valid α) (hb : Valid β)
    (hg : Valid γ) (hd : Valid δ)
    (h : ∀ w, (tomCoeff ribbon α w : Int) - tomCoeff ribbon β w =
      (tomCoeff ribbon γ w : Int) - tomCoeff ribbon δ w) (hgd : γ.length = δ.length) :
    α.length = β.length := by
  have e := diff_test ha hb hg hd h degreeTest (fun u v p => by
    unfold degreeTest; rw [p.length_eq])
  simp only [degree_sum] at e
  have ea := word_cuts ha
  have eb := word_cuts hb
  have eg := word_cuts hg
  have ed := word_cuts hd
  rw [show (word γ).count true = (word δ).count true by omega] at e
  rcases Nat.lt_trichotomy ((word α).count true) ((word β).count true) with h'|h'|h'
  · have := pow2_strict h'; omega
  · omega
  · have := pow2_strict h'; omega

open Tom41.Families

/-- First assertion of Lemma 7.2 after the two-hook expression is substituted.
No assumption of equal row counts enters the argument. -/
theorem hook_row_count {α β : Row} {A B C D : Nat} (ha : Valid α) (hb : Valid β)
    (hA : 0 < A) (hB : 0 < B)
    (he : ∀ w, (tomCoeff ribbon α w : Int) - tomCoeff ribbon β w = hookDet A B C D w) :
    α.length = β.length := by
  have hP : Valid (firstPair A B C D) :=
    ⟨by simp [firstPair],first_valid hA hB C D⟩
  have hQ : Valid (firstPair B A C D) :=
    ⟨by simp [firstPair],first_valid hB hA C D⟩
  apply same_length ha hb hP hQ
  · intro w
    rw [he,tom_eq_coeff,tom_eq_coeff]
    have h : Diff (firstPair A B C D) (firstPair B A C D) (hookDet A B C D) :=
      (family_one_iff hA hB C D _).mpr (fun z => by unfold hookDet; omega)
    have := h w
    omega
  · simp [firstPair]

/-- Given rank-two Giambelli, equal row count follows even under the
broader hypothesis of the English manuscript. -/
theorem rank_two_row_count (g : RankTwoFormula) {α β : Row} {A B C D : Nat}
    (ha : Valid α) (hb : Valid β) (hA : B < A) (hB : 1 ≤ B) (hD : C < D)
    (he : Near α β (BShape A B C D)) : α.length = β.length := by
  apply hook_row_count (C:=C) (D:=D) ha hb (by omega : 0 < A) hB
  intro w
  rw [g A B C D hB hA hD]
  exact (near_iff _ _ _).mpr he w

end Tom41.Tableaux
