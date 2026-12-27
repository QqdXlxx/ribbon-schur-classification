import Tom41.PrefixBase

/-!
# An interval specialization of the commutative h-basis

Each factor h_i takes the value (x−y)x^(i−1). Mark one factor and
replace its value by (x−y) E(0^(i−1)). The marked test is symmetric.
Keeping or deleting the first cut proves the interval formula directly.
-/
namespace Tom41.Prefix
open Cut Endpoints Tableaux
open Tableaux.HIndep (total tot_add tot_mul)

def plain (x y : Int) (n : Nat) := (x-y) * M x y (word [n])
def tick (x y z : Int) (n : Nat) := (x-y) * E x y z (word [n])

def value (x y : Int) : Row → Int
  | [] => 1
  | n::s => plain x y n * value x y s

def marked (x y z : Int) : Row → Int
  | [] => 0
  | n::s => tick x y z n * value x y s + plain x y n * marked x y z s

theorem perm_tests (x y z : Int) {s t : Row} (p : s.Perm t) :
    value x y s = value x y t ∧ marked x y z s = marked x y z t := by
  induction p with
  | nil => exact ⟨rfl,rfl⟩
  | cons n _ ih => rw [value,value,marked,marked,ih.1,ih.2]; exact ⟨rfl,rfl⟩
  | swap a b l =>
    simp only [value,marked]
    constructor <;> grind
  | trans _ _ h₁ h₂ => exact ⟨h₁.1.trans h₂.1,h₁.2.trans h₂.2⟩

private theorem signed_linear (w : Word) (f g : Row → Int) (a b : Int) :
    testChi (fun s => a * f s + b * g s) w =
      a * testChi f w + b * testChi g w := by
  have h : testRibbon (fun s => a * f s + b * g s) w =
      a * testRibbon f w + b * testRibbon g w := by
    unfold testRibbon
    simp only [Int.mul_add,Int.mul_left_comm _ a,Int.mul_left_comm _ b]
    rw [← total,tot_add,tot_mul,tot_mul]
    rfl
  unfold testChi
  rw [h]
  grind

private theorem signed_cons (f : Row → Int) {a b : Nat} (ha : 0 < a) (hb : 0 < b) (t : Row) :
    testChi f (word (a::b::t)) = testChi f (word ((a+b)::t)) -
      testChi (fun s => f (a::s)) (word (b::t)) := by
  unfold testChi
  have hg : sign (word (a :: b :: t)) = -sign (word (b :: t)) := by
    rw [sign,sign,word]
    simp [List.count_replicate,Int.pow_succ]
  have hh : sign (word ((a+b) :: t)) = sign (word (b :: t)) := by
    have he : word ((a+b)::t) = word [a] ++ false :: word (b::t) := word_merge [] t _ _ ha hb
    rw [he,sign,sign]
    simp [word,List.count_replicate]
  rw [Ends.test_cons _ ha hb,hg,hh]
  grind

theorem interval_test (x y z : Int) (s : Row) (hs : Valid s) :
    testChi (value x y) (word s) = (x-y)*M x y (word s) ∧
    testChi (marked x y z) (word s) = (x-y)*E x y z (word s) := by
  match s with
  | [] => exact False.elim (hs.1 rfl)
  | [a] =>
    have ha := hs.2 a (by simp)
    have h : sign (word [a]) = 1 := by simp [sign,word,List.count_replicate]
    simp [testChi,h,Ends.test_one _ ha,value,marked,plain,tick]
  | a::b::t =>
    have ha := hs.2 a (by simp)
    have hb := hs.2 b (by simp)
    have hv : Valid (b::t) := ⟨by simp,fun i hi => hs.2 i (List.mem_cons_of_mem _ hi)⟩
    have hu : Valid ((a+b)::t) := by
      refine ⟨by simp,?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · omega
      · exact hs.2 _ (by simp [hi])
    obtain ⟨v₁,v₂⟩ := interval_test x y z _ hv
    obtain ⟨u₁,u₂⟩ := interval_test x y z _ hu
    have he : word ((a+b)::t) = word [a] ++ false :: word (b::t) := word_merge [] t _ _ ha hb
    have hf : word (a::b::t) = word [a] ++ true :: word (b::t) := rfl
    have val : testChi (fun s => value x y (a::s)) (word (b::t)) =
        plain x y a * testChi (value x y) (word (b::t)) := by
      simpa only [value,Int.zero_mul,Int.add_zero] using
        signed_linear (word (b::t)) (value x y) (value x y) (plain x y a) 0
    have mk : testChi (fun s => marked x y z (a::s)) (word (b::t)) =
        tick x y z a * testChi (value x y) (word (b::t)) +
        plain x y a * testChi (marked x y z) (word (b::t)) :=
      signed_linear _ _ _ _ _
    constructor
    · rw [signed_cons _ ha hb,u₁,val,v₁,he,hf,m_append,m_append,M,M]
      simp only [plain,letter,ite_true,ite_false,Bool.false_eq_true]
      grind
    · rw [signed_cons _ ha hb,u₂,mk,v₁,v₂,he,hf,e_middle,e_middle]
      simp only [tick,plain,letter,ite_true,ite_false,Bool.false_eq_true]
      grind
termination_by s.length
decreasing_by all_goals simp

theorem test_E (x y z : Int) (w : Word) :
    testChi (marked x y z) w = (x-y) * E x y z w := by
  simpa only [word_decode] using (interval_test x y z _ (decode_valid w)).2

theorem compare_E {w f u v : Word} (h : Depth.Compare w f u v)
    (x y z : Int) (hne : x ≠ y) :
    E x y z w - E x y z f = E x y z u - E x y z v := by
  have e := h.eq (marked x y z) (fun _ _ p => (perm_tests x y z p).2)
  simp only [test_E,← Int.mul_sub] at e
  exact Int.eq_of_mul_eq_mul_left (by omega : x-y ≠ 0) e

end Tom41.Prefix
