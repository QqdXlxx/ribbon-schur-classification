import Tom41.PrefixCharacter

/-! # The prefix-product identity B4

The complement-interval specialization gives the low part of the
prefix product directly. Its reciprocal gives the high part. This
reproof uses integer evaluations and works also on both axes.
-/
namespace Tom41.Prefix
open Cut Endpoints

def block (m c b : Nat) : Word := List.replicate m false ++ List.replicate c true ++
  (List.replicate b true ++ [false]) ++ (List.replicate m false ++ List.replicate c true).reverse

theorem prefix_core (x y z : Int) (b : Nat) :
    P x y z (List.replicate b true ++ [false]) - P x y z (false :: List.replicate b true) =
    z * (y-x) * H y z b := by
  induction b with
  | zero => simp [H]
  | succ b ih =>
    rw [List.replicate_succ,List.cons_append,P,P,P]
    rw [P] at ih
    simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil,
      Int.pow_succ,letter,ite_true,Bool.false_eq_true,ite_false,H] at *
    grind

theorem prefix_symmetric (x y z : Int) (p t : Word) :
    P x y z (p ++ t ++ p.reverse) - P x y z (p ++ t ++ p.reverse).reverse =
      z^p.length * M x y p * (P x y z t - P x y z t.reverse) := by
  rw [List.reverse_append,List.reverse_reverse,List.reverse_append,← List.append_assoc,
    p_append,p_append x y z (p ++ t.reverse),p_append x y z p t,p_append x y z p t.reverse,
    m_append,m_append x y p t.reverse]
  simp only [List.length_reverse,m_reverse]
  grind

theorem prefix_block (x y z : Int) (m c b : Nat) :
    P x y z (block m c b) - P x y z (block m c b).reverse =
      z^(m+c+1)*x^m*y^c*(y-x)*H y z b := by
  unfold block
  rw [prefix_symmetric,List.reverse_append,List.reverse_replicate]
  change _ * (_ - P _ _ _ (false :: List.replicate b true)) = _
  rw [prefix_core,m_counts]
  simp only [List.length_append,List.length_replicate,List.count_append,List.count_replicate,
    Bool.false_eq_true,Bool.true_eq_false,beq_iff_eq,ite_true,ite_false,Nat.add_zero,Nat.zero_add,
    Int.pow_succ]
  grind

theorem append_zero_diff (x y z : Int) (u : Word) (a : Nat) :
    E x y z (u ++ List.replicate a false) - E x y z (u.reverse ++ List.replicate a false) =
      z * (P x y z u - P x y z u.reverse) * H x z a := by
  induction a with
  | zero => simp [H]
  | succ a ih =>
    rw [List.replicate_succ',← List.append_assoc,← List.append_assoc,e_snoc,e_snoc,H,
      p_append,p_append x y z u.reverse,m_reverse,List.length_replicate]
    simp only [letter,Bool.false_eq_true,ite_false]
    grind

theorem reference_E {A B C D : Nat} (hp : BParams A B C D) (x y z : Int) :
    E x y z (reference A B D C) - E x y z (reference A B C D) =
      z^(B+C+1)*x^(B-1)*y^C*(y-x)*H x z (A-B)*H y z (D-C) := by
  obtain ⟨hB,hA,hC,hD⟩ := hp
  have h₁ : reference A B D C =
      block (B-1) C (D-C) ++ List.replicate (A-B) false := by
    simp only [reference,block,List.reverse_append,List.reverse_replicate,List.append_assoc]
    rw [List.replicate_append_replicate,show B-1+(A-B) = A-1 by omega]
    rw [show List.replicate D true = List.replicate C true ++ List.replicate (D-C) true by
        rw [List.replicate_append_replicate,show C+(D-C)=D by omega]]
    simp only [List.append_assoc]
  have h₂ : reference A B C D =
      (block (B-1) C (D-C)).reverse ++ List.replicate (A-B) false := by
    simp only [reference,block,List.reverse_append,List.reverse_replicate,
      List.append_assoc,List.reverse_cons,List.reverse_nil,List.nil_append]
    rw [List.replicate_append_replicate,show B-1+(A-B) = A-1 by omega]
    rw [show List.replicate D true = List.replicate (D-C) true ++ List.replicate C true by
        rw [List.replicate_append_replicate,show D-C+C=D by omega]]
    simp only [List.append_assoc]
  rw [h₁,h₂,append_zero_diff,prefix_block,show B-1+C+1=B+C by omega,Int.pow_succ]
  grind

theorem interval_difference {w f : Word} {A B C D : Nat}
    (h : Depth.Compare w f (reference A B D C) (reference A B C D))
    (hp : BParams A B C D) {x y : Int} (z : Int) (hne : x ≠ y) :
    E x y z w - E x y z f =
      z^(B+C+1)*x^(B-1)*y^C*(y-x)*H x z (A-B)*H y z (D-C) :=
  (compare_E h _ _ z hne).trans (reference_E hp x y z)

private theorem counts {w f : Word} {A B C D I J : Nat}
    (h : Depth.Compare w f (reference A B D C) (reference A B C D))
    (hp : BParams A B C D) (hi : I + w.count true = B+C+D) (hj : J+D = w.count true) :
    w.count false = A-1+I ∧ w.count true = D+J ∧
    w.count false + J = A+B+C-1 := by
  obtain ⟨hB,hA,hC,hD⟩ := hp
  have hl := ref_length (A:=A) (by omega) hB D C
  rw [h.uw] at hl
  have := word_total w
  omega

theorem subwords {w f : Word} {A B C D I J : Nat}
    (h : Depth.Compare w f (reference A B D C) (reference A B C D))
    (hp : BParams A B C D) (hw : w.count true = f.count true)
    (hi : I + w.count true = B+C+D) (hj : J+D = w.count true)
    {x y : Int} (hx : x ≠ 0) (hy : y ≠ 0) (hne : x ≠ y) :
    Q x y w - Q x y f = (x-y)*x^I*y^J*geometric x (A-B)*geometric y (D-C) := by
  obtain ⟨_,_,hh⟩ := counts h hp hi hj
  have ha : 0 < A-B := by have := hp.2.1;omega
  have hb : 0 < D-C := by have := hp.2.2.2;omega
  have hB := hp.1
  have e := interval_difference h hp (x*y) (Ne.symm hne)
  rw [e_reciprocal,e_reciprocal,← m_same h.fw.symm hw,← Int.mul_sub,
    H_factor x y ha,show H x (x*y) (D-C) = x^(D-C-1)*geometric y (D-C) by
      rw [Int.mul_comm x y]; exact H_factor _ _ hb,Int.mul_pow] at e
  have hmul : M y x w ≠ 0 := by
    rw [m_counts]; exact Int.mul_ne_zero (Int.pow_ne_zero hy) (Int.pow_ne_zero hx)
  apply Int.eq_of_mul_eq_mul_left hmul
  rw [e,m_counts]
  have xexp : x^(B+C+1)*x^C*x^(D-C-1) = x^(w.count true)*x^I := by
    rw [← Int.pow_add,← Int.pow_add,← Int.pow_add]
    congr 1
    omega
  have yexp : y^(B+C+1)*y^(B-1)*y^(A-B-1) = y^(w.count false)*y^J := by
    rw [← Int.pow_add,← Int.pow_add,← Int.pow_add]
    congr 1
    omega
  calc
    _ = (x^(B+C+1)*x^C*x^(D-C-1)) * (y^(B+C+1)*y^(B-1)*y^(A-B-1)) *
        (x-y)*geometric x (A-B)*geometric y (D-C) := by
      simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    _ = _ := by rw [xexp,yexp]; simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

theorem product_difference {w f : Word} {A B C D I J : Nat}
    (h : Depth.Compare w f (reference A B D C) (reference A B C D))
    (hp : BParams A B C D) (hw : w.count true = f.count true)
    (hi : I + w.count true = B+C+D) (hj : J+D = w.count true)
    (x y : Int) :
    P x y 1 w * P x y 1 w.reverse - P x y 1 f * P x y 1 f.reverse =
    (y-x)*x^(B-1)*y^C*geometric x (A-B)*geometric y (D-C) *
      (1-x^(A-B+2*I)*y^(D-C+2*J)) := by
  by_cases hne : x = y
  · subst y; simp [p_diag,h.fw]
  have e := interval_difference h hp 1 hne
  rw [Int.one_pow,Int.one_mul,H_unit,H_unit] at e
  have eq : P x y 1 w * P x y 1 w.reverse - P x y 1 f * P x y 1 f.reverse =
      E x y 1 w - E x y 1 f + M x y w * (Q x y w - Q x y f) := by
    rw [product,product,← m_same h.fw.symm hw,h.fw]
    grind
  rw [eq,e]
  obtain ⟨h₁,h₂,_⟩ := counts h hp hi hj
  obtain ⟨hB,hA,hC,hD⟩ := hp
  by_cases hx : x = 0
  · subst x
    rw [m_counts,Int.zero_pow (by omega : w.count false ≠ 0),Int.zero_pow (by omega : B-1 ≠ 0)]
    simp
  by_cases hy : y = 0
  · subst y
    rw [m_counts,Int.zero_pow (by omega : w.count true ≠ 0),Int.zero_pow (by omega : C ≠ 0)]
    simp
  rw [subwords h ⟨hB,hA,hC,hD⟩ hw hi hj hx hy hne,m_counts]
  have xexp : x^(w.count false)*x^I = x^(B-1)*x^(A-B+2*I) := by
    rw [← Int.pow_add,← Int.pow_add]; congr 1; omega
  have yexp : y^(w.count true)*y^J = y^C*y^(D-C+2*J) := by
    rw [← Int.pow_add,← Int.pow_add]; congr 1; omega
  rw [show x^(w.count false)*y^(w.count true) * ((x-y)*x^I*y^J*geometric x (A-B)*geometric y (D-C)) =
      (x^(w.count false)*x^I) * (y^(w.count true)*y^J) *
        (x-y)*geometric x (A-B)*geometric y (D-C) by
        simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm],xexp,yexp]
  grind

/-- Equation (newP) in the manuscript, including evaluations with
one or both arguments zero. The count equations avoid signed indices. -/
theorem prefix_identity {w f : Word} {A B C D I J : Nat}
    (h : Depth.Compare w f (reference A B D C) (reference A B C D))
    (hp : BParams A B C D) (hw : w.count true = f.count true)
    (hi : I + w.count true = B+C+D) (hj : J+D = w.count true) :
    PrefixIdentity w f B C (A-B) (D-C) I J := by
  intro x y
  simp only [Int.natCast_mul,← p_eval]
  exact product_difference h hp hw hi hj _ _

end Tom41.Prefix
