import Tom41.Leading
import Tom41.Depth

/-!
# Three labelled factors and the two chosen runs

The comparison identity in §10 is available before either word has
been reversed. Symmetric tests are unchanged by the independent
reversals which place the first chosen run at B in each word.
-/
namespace Tom41.Align

open Cut Tableaux Tableaux.Diagram Endpoints

abbrev ref (A B C D : Nat) := reference A B D C

def Standard (v : Word) (B p q : Nat) : Prop :=
  Run v B p ∧ Run v (B+p+1) q

def Aligned (v : Word) (B p q : Nat) : Prop :=
  Standard v B p q ∨ Standard v.reverse B p q

def Shifted (v : Word) (A B p q : Nat) : Prop :=
  Run v B p ∧ B+p+2 ≤ A ∧ Run v A q

theorem test_rev (g : Row → Int) (hg : ∀ s t : Row, s.Perm t → g s = g t) (w : Word) :
    testChi g w.reverse = testChi g w := by
  have ha := decode_valid w
  have h : Duality.SameDiff (decode w).reverse (decode w) (decode w) (decode w) := by
    intro z
    simp only [tom_eq_coeff,coeff_reverse _ ha.2]
  have e := diff_test (valid_reverse ha) ha ha ha h g hg
  rw [word_reverse,word_decode,Int.sub_self] at e
  simp only [testChi,sign,List.count_reverse,show testRibbon g w.reverse = testRibbon g w by omega]

theorem reverse_compare {w f w' f' u v : Word} (h : Comparison w f u v)
    (hw : w' = w ∨ w' = w.reverse) (hf : f' = f ∨ f' = f.reverse) :
    Comparison w' f' u v := by
  have aux {z z' : Word} (e : z' = z ∨ z' = z.reverse) (hz : Cut.Ends z false false) :
      Cut.Ends z' false false ∧ z'.length = z.length ∧
      (∀ g, (∀ s t : Row, s.Perm t → g s = g t) → testChi g z' = testChi g z) := by
    rcases e with rfl|rfl
    · exact ⟨hz,rfl,fun _ _ => rfl⟩
    · exact ⟨⟨hz.2,by simpa [last] using hz.1⟩,by simp,fun g hg => test_rev g hg _⟩
  obtain ⟨e₁,l₁,t₁⟩ := aux hw h.hw
  obtain ⟨e₂,l₂,t₂⟩ := aux hf h.hf
  refine ⟨e₁,e₂,h.hu,h.hv,l₂.trans (h.fw.trans l₁.symm),h.uw.trans l₁.symm,
    h.vw.trans l₁.symm,?_⟩
  intro g hg
  rw [t₁ g hg,t₂ g hg,h.eq g hg]

/-- The signed test is exactly the sum over the six labelled orderings,
including equal factors. -/
theorem labelled (v : Word) {x y z : Nat} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    testChi (Descent.mult [x,y,z]) v = triple v x y z := by
  rw [testChi,Leading.test_mult v (a := [x,y,z]) (by simp [Valid,hx,hy,hz]),
    Descent.coeff_triple,show (-1 : Int)^(v.count true) = sign v from rfl]
  rcases sign_cases v with h|h <;> simp [h]

def T (w f : Word) (x y : Nat) :=
  bit w x * bit w.reverse y + bit w y * bit w.reverse x -
    bit f x * bit f.reverse y - bit f y * bit f.reverse x

def tri (w f : Word) (x y z : Nat) := T w f x y + T w f y z + T w f z x

theorem triple_difference (w f : Word) {x y z : Nat}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hs : w.length + 1 = x+y+z) (hl : f.length = w.length) :
    triple w x y z - triple f x y z = tri w f x y z := by
  rw [triple_eq hx hy hz hs,triple_eq hx hy hz (by rwa [hl])]
  unfold tri T
  omega

theorem three {w f u v : Word} (h : Comparison w f u v) {x y z : Nat}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hs : w.length + 1 = x+y+z) :
    tri w f x y z = tri u v x y z := by
  have e := h.eq (Descent.mult [x,y,z]) (fun _ _ p => Paths.single_perm p [x,y,z])
  simp only [labelled _ hx hy hz] at e
  rw [triple_difference _ _ hx hy hz hs h.fw,
    triple_difference _ _ hx hy hz (by rwa [h.uw]) (h.vw.trans h.uw.symm)] at e
  exact e

structure Scene (w f : Word) (A B C D : Nat) : Prop where
  par : BParams A B C D
  cmp : Comparison w f (ref A B C D) (ref A B D C)
  rw₁ : Run w B D
  rf₁ : Run f B C

namespace Scene
variable {w f : Word} {A B C D : Nat} (h : Scene w f A B C D)
include h

theorem len : w.length + 1 = A+B+C+D := by
  obtain ⟨hb,ha,_,_⟩ := h.par
  have e := ref_length (A:=A) (by omega) hb D C
  rw [h.cmp.uw] at e
  omega

theorem len' : f.length + 1 = A+B+C+D := by rw [h.cmp.fw,h.len]

theorem cube {x y z : Nat}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hs : x+y+z = A+B+C+D) :
    tri w f x y z = tri (ref A B C D) (ref A B D C) x y z :=
  three h.cmp hx hy hz (h.len.trans hs.symm)

theorem wrev {x y : Nat} (hx : 0 < x) (hy : 0 < y) (hs : x+y = A+B+C+D) :
    bit w.reverse x = bit w y := by
  have := h.len
  rw [bit_reverse _ _ hx (by omega),show w.length+1-x=y by omega]

theorem frev {x y : Nat} (hx : 0 < x) (hy : 0 < y) (hs : x+y = A+B+C+D) :
    bit f.reverse x = bit f y := by
  have := h.len'
  rw [bit_reverse _ _ hx (by omega),show f.length+1-x=y by omega]

theorem E {x : Nat} (hx : 0 < x) (hy : x < A+B+C+D) :
    bit w x + bit w.reverse x - (bit f x + bit f.reverse x) =
      atPos x (B+C) + atPos x (A+D) - atPos x (B+D) - atPos x (A+C) :=
  h.cmp.bit_difference h.par hx (by have := h.len; omega)

theorem Q : bit w (B+C) = 1 ∧ bit f (B+C) = 0 ∧
    bit w.reverse (B+C) = bit f.reverse (B+C) := by
  obtain ⟨hb,ha,hc,hd⟩ := h.par
  have hw := h.rw₁.1 (B+C) (by omega) (by omega)
  have hf := h.rf₁.2.2
  have he := h.E (x:=B+C) (by omega) (by omega)
  simp [atPos,show B+C ≠ A+D by omega] at he
  exact ⟨hw,hf,by omega⟩

theorem Rzero : bit w (B+D) = 0 := h.rw₁.2.2

end Scene

def Ordinary (A B C D x : Nat) : Prop :=
  0 < x ∧ x < A+B+C+D ∧ x ≠ B+C ∧ x ≠ B+D ∧ x ≠ A+C ∧ x ≠ A+D

theorem ordinary_sum {w f : Word} {A B C D x : Nat} (h : Scene w f A B C D)
    (o : Ordinary A B C D x) :
    bit w x + bit w.reverse x = bit f x + bit f.reverse x := by
  obtain ⟨hx,hy,p,q,r,s⟩ := o
  have e := h.E hx hy
  simp [atPos,p,q,r,s] at e
  omega



theorem ref_bit {B : Nat} (hB : 2 ≤ B) (A p q x : Nat) :
    bit (reference A B p q) x = 1 ↔
      (B ≤ x ∧ x < B+p) ∨ (B+p < x ∧ x ≤ B+p+q) := by
  by_cases h : 0 < x
  · have e : bit (reference A B p q) x = 1 ↔ (reference A B p q)[x-1]? = some true := by
      simp [bit,show x ≠ 0 by omega]
    rw [e]
    simp only [reference,List.getElem?_append,List.length_append,List.length_replicate,
      List.getElem?_replicate,List.length_cons,List.length_nil]
    split
    · split
      · split
        · split <;> simp <;> omega
        · rw [show x-1-(B-1+p) = 0 by omega]
          simp; omega
      · simp; omega
    · simp; omega
  · have e : x = 0 := by omega
    simp [bit,e]
    omega

theorem ref_zero {B : Nat} (hB : 2 ≤ B) (A p q : Nat) {x : Nat} (h : x < B) :
    bit (reference A B p q) x = 0 :=
  (bit_bool _ _).resolve_right (mt (ref_bit hB A p q x).mp (by omega))

theorem reference_eq {A B C D x : Nat} (hp : BParams A B C D)
    (h : Ordinary A B C D x) :
    bit (ref A B C D) x = bit (ref A B D C) x ∧
    bit (ref A B C D).reverse x = bit (ref A B D C).reverse x := by
  obtain ⟨hb,ha,hc,hd⟩ := hp
  obtain ⟨_,_,h₁,h₂,h₃,h₄⟩ := h
  unfold ref
  rw [ref_reverse,ref_reverse]
  have ha' : 2 ≤ A := by omega
  constructor
  · have := ref_bit hb A C D x
    have := ref_bit hb A D C x
    have := bit_bool (reference A B C D) x
    have := bit_bool (reference A B D C) x
    omega
  · have := ref_bit ha' B C D x
    have := ref_bit ha' B D C x
    have := bit_bool (reference B A C D) x
    have := bit_bool (reference B A D C) x
    omega

theorem cube_small {w f : Word} {A B C D x y z : Nat} (h : Scene w f A B C D)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hs : x+y+z = A+B+C+D)
    (h₁ : x < A) (h₂ : y < A) (h₃ : z < A) : tri w f x y z = 0 := by
  have ha : 2 ≤ A := Nat.le_trans h.par.1 (Nat.le_of_lt h.par.2.1)
  rw [h.cube hx hy hz hs]
  simp only [tri,T,ref,ref_reverse,ref_zero ha _ _ _ h₁,ref_zero ha _ _ _ h₂,
    ref_zero ha _ _ _ h₃,Int.mul_zero,Int.add_zero,Int.sub_zero]

theorem cube_ordinary {w f : Word} {A B C D x y z : Nat} (h : Scene w f A B C D)
    (hx : Ordinary A B C D x) (hy : Ordinary A B C D y) (hz : Ordinary A B C D z)
    (hs : x+y+z = A+B+C+D) : tri w f x y z = 0 := by
  obtain ⟨a,a'⟩ := reference_eq h.par hx
  obtain ⟨b,b'⟩ := reference_eq h.par hy
  obtain ⟨c,c'⟩ := reference_eq h.par hz
  rw [h.cube hx.1 hy.1 hz.1 hs]
  simp only [tri,T,a,a',b,b',c,c']
  omega

private theorem zero_test (a b c d u v p q : Int)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1)
    (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1)
    (hp : p = 0 ∨ p = 1) (hq : q = 0 ∨ q = 1)
    (he : a+b=c+d) (hf : u+v=p+q)
    (h : a*v + u*b - c*q - p*d = c+p) : c = 0 ∧ p = 0 := by
  rcases ha with rfl|rfl <;> rcases hu with rfl|rfl <;>
    rcases hc with rfl|rfl <;> rcases hp with rfl|rfl <;> omega

theorem force_zeros {w f : Word} {x y : Nat}
    (hx : bit w x + bit w.reverse x = bit f x + bit f.reverse x)
    (hy : bit w y + bit w.reverse y = bit f y + bit f.reverse y)
    (e : T w f x y = bit f x + bit f y) : bit f x = 0 ∧ bit f y = 0 :=
  zero_test _ _ _ _ _ _ _ _ (bit_bool _ _) (bit_bool _ _) (bit_bool _ _) (bit_bool _ _)
    (bit_bool _ _) (bit_bool _ _) (bit_bool _ _) (bit_bool _ _) hx hy e

theorem T_rev (w f : Word) (x y : Nat) : T w.reverse f.reverse x y = T w f x y := by
  simp only [T,List.reverse_reverse]
  grind

theorem T_swap (w f : Word) (x y : Nat) : T f w x y = - T w f x y := by
  unfold T; omega

theorem force_rev {w f : Word} {x y : Nat}
    (hx : bit w x + bit w.reverse x = bit f x + bit f.reverse x)
    (hy : bit w y + bit w.reverse y = bit f y + bit f.reverse y)
    (e : T w f x y = bit f.reverse x + bit f.reverse y) :
    bit f.reverse x = 0 ∧ bit f.reverse y = 0 := by
  apply force_zeros (w := w.reverse) (f := f.reverse)
  · rw [List.reverse_reverse,List.reverse_reverse]; omega
  · rw [List.reverse_reverse,List.reverse_reverse]; omega
  · rwa [T_rev]

theorem force_neg_rev {w f : Word} {x y : Nat}
    (hx : bit w x + bit w.reverse x = bit f x + bit f.reverse x)
    (hy : bit w y + bit w.reverse y = bit f y + bit f.reverse y)
    (e : T w f x y + (bit w.reverse x + bit w.reverse y) = 0) :
    bit w.reverse x = 0 ∧ bit w.reverse y = 0 := by
  apply force_rev hx.symm hy.symm
  rw [T_swap]
  omega


end Tom41.Align
