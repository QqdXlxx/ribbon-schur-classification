import Tom41.AlignLeading

/-!
# Identifying equal exteriors from the cubic terms

If the two exteriors coincide, write the common additional bits as
X and Y, measured from opposite ends. The three choices of a labelled
triple made in C9 force X to vanish on the left and Y to be supported
only at A-B on the right. No assumption on the number of cuts enters
this direction.
-/
namespace Tom41.Align
open Cut Tableaux Endpoints

def SameLeft (w f : Word) (B : Nat) := ∀ x, 0<x → x<B → bit w x=bit f x

def SameRight (w f : Word) (A : Nat) :=
  ∀ x, 0<x → x<A → bit w.reverse x=bit f.reverse x

structure Common (w f : Word) (A B C D : Nat) : Prop extends Scene w f A B C D where
  sw : Standard w B D C
  sf : Standard f B C D
  sl : SameLeft w f B
  sr : SameRight w f A

theorem std_middle {w : Word} {A B p q x : Nat}
    (hb : 2≤B) (hr : Standard w B p q)
    (hx : B≤x) (hy : x≤B+p+q+1) :
    bit w x = bit (reference A B p q) x := by
  have h := ref_bit hb A p q x
  have ht := bit_bool (reference A B p q) x
  by_cases hp : x<B+p
  · rw [hr.1.1 _ (by omega) hp];omega
  by_cases he : x=B+p
  · subst x;rw [hr.1.2.2];omega
  by_cases hq : x<B+p+1+q
  · rw [hr.2.1 _ (by omega) hq];omega
  have hh : x=B+p+1+q := by omega
  subst x;rw [hr.2.2.2];omega

def extra (w u : Word) (x : Nat) : Int := bit w x - bit u x

def X (w : Word) (A B C D : Nat) (x : Nat) := extra w (ref A B C D) x
def Y (w : Word) (A B C D : Nat) (x : Nat) := extra w.reverse (ref A B C D).reverse x

def gap (q r x : Nat) : Int := atPos x q - atPos x r

theorem ref_gap {A B C D x : Nat} (hb : 2≤B) (hc : 1≤C) (hd : 1≤D) :
    bit (ref A B C D) x - bit (ref A B D C) x = gap (B+C) (B+D) x := by
  have := ref_bit hb A D C x
  have := ref_bit hb A C D x
  have := bit_bool (reference A B D C) x
  have := bit_bool (reference A B C D) x
  unfold ref gap atPos
  omega

namespace Common
variable {w f : Word} {A B C D : Nat} (h : Common w f A B C D)
include h

theorem xpos {x : Nat} (hx : 0<x) (hy : x<A+B+C+D) :
    X w A B C D x = extra f (ref A B D C) x ∧ 0≤X w A B C D x := by
  obtain ⟨hb,ha,hc,hd⟩ := h.par
  by_cases middle : B≤x ∧ x≤B+C+D
  · have hw := std_middle (A:=A) hb h.sw middle.1 (x:=x) (by omega)
    have hf := std_middle (A:=A) hb h.sf middle.1 (x:=x) (by omega)
    simp [X,extra,ref,hw,hf]
  have eq : bit w x = bit f x := by
    by_cases hl : x<B
    · exact h.sl _ hx hl
    have e := h.sr (A+B+C+D-x) (by omega) (by omega)
    rw [h.wrev (y:=x) (by omega) hx (by omega),h.frev (y:=x) (by omega) hx (by omega)] at e
    exact e
  have e := ref_bit hb A D C x
  have e' := ref_bit hb A C D x
  have := bit_bool (reference A B D C) x
  have := bit_bool (reference A B C D) x
  have := bit_bool w x
  unfold X extra ref
  omega

theorem reflect {x y : Nat} (hx : 0<x) (hy : 0<y) (hs : x+y=A+B+C+D) :
    Y w A B C D x = X w A B C D y ∧
      extra f.reverse (ref A B D C).reverse x = extra f (ref A B D C) y := by
  have := h.len
  unfold X Y extra
  rw [h.wrev hx hy hs,h.frev hx hy hs,
    bit_reverse _ x hx (by rw [h.cmp.uw];omega),
    bit_reverse _ x hx (by rw [h.cmp.vw];omega),h.cmp.uw,h.cmp.vw,
    show w.length+1-x=y by omega]
  exact ⟨rfl,rfl⟩

theorem ypos {x : Nat} (hx : 0<x) (hy : x<A+B+C+D) :
    Y w A B C D x = extra f.reverse (ref A B D C).reverse x ∧ 0≤Y w A B C D x := by
  obtain ⟨e,e'⟩ := h.reflect hx (y:=A+B+C+D-x) (by omega) (by omega)
  rw [e,e']
  exact h.xpos (by omega) (by omega)

end Common


namespace Common
variable {w f : Word} {A B C D : Nat} (h : Common w f A B C D)
include h


theorem pair {x y : Nat} (hx : 0<x) (hy : 0<y) (hs : x+y<A+B+C+D) :
    T w f x y - T (ref A B C D) (ref A B D C) x y =
    X w A B C D x * gap (A+D) (A+C) y + X w A B C D y * gap (A+D) (A+C) x +
    Y w A B C D x * gap (B+C) (B+D) y + Y w A B C D y * gap (B+C) (B+D) x := by
  obtain ⟨hb,ha,hc,hd⟩ := h.par
  have hA : 2≤A := by omega
  have hD : 1≤D := by omega
  have r (i : Nat) :
      gap (A+D) (A+C) i = bit (ref A B C D).reverse i - bit (ref A B D C).reverse i := by
    rw [ref,ref,ref_reverse,ref_reverse]
    exact (ref_gap hA hD hc).symm
  rw [r,r,←ref_gap (A:=A) hb hc hD,←ref_gap (A:=A) hb hc hD]
  have ex := (h.xpos hx (by omega)).1
  have ey := (h.xpos hy (by omega)).1
  have ex' := (h.ypos hx (by omega)).1
  have ey' := (h.ypos hy (by omega)).1
  unfold X Y extra at *
  unfold T
  grind

theorem cubic {x y z : Nat} (hx : 0<x) (hy : 0<y) (hz : 0<z) (hs : x+y+z=A+B+C+D) :
    X w A B C D x * (gap (A+D) (A+C) y + gap (A+D) (A+C) z) +
    X w A B C D y * (gap (A+D) (A+C) z + gap (A+D) (A+C) x) +
    X w A B C D z * (gap (A+D) (A+C) x + gap (A+D) (A+C) y) +
    Y w A B C D x * (gap (B+C) (B+D) y + gap (B+C) (B+D) z) +
    Y w A B C D y * (gap (B+C) (B+D) z + gap (B+C) (B+D) x) +
    Y w A B C D z * (gap (B+C) (B+D) x + gap (B+C) (B+D) y) = 0 := by
  have p := h.pair hx hy (by omega)
  have q := h.pair hy hz (by omega)
  have r := h.pair hz hx (by omega)
  have e := h.cube hx hy hz hs
  unfold tri at e
  simp only [Int.mul_add]
  omega

end Common


theorem gap_zero {a b i : Nat} (ha : i≠a) (hb : i≠b) : gap a b i=0 := by
  simp [gap,atPos,ha,hb]

theorem gap_one {a b : Nat} (ha : a≠b) : gap a b a=1 := by simp [gap,atPos,ha]

theorem gap_neg {a b : Nat} (ha : a≠b) : gap a b b= -1 := by
  simp [gap,atPos,Ne.symm ha]


namespace Common
variable {w f : Word} {A B C D : Nat} (h : Common w f A B C D)
include h


theorem left : Clear w B := by
  obtain ⟨hb,ha,hc,hd⟩ := h.par
  intro x hx hu
  let y := B+C-x
  have ey : y=B+C-x := rfl
  have e := h.cubic hx (y:=y) (z:=A+D) (by omega) (by omega) (by omega)
  rw [gap_one (show A+D≠A+C by omega),gap_zero (i:=y) (by omega) (by omega),
    gap_zero (i:=x) (by omega) (by omega),gap_zero (i:=y) (by omega) (by omega),
    gap_zero (i:=x) (by omega) (by omega),gap_zero (i:=A+D) (by omega) (by omega)] at e
  simp at e
  have := (h.xpos hx (by omega)).2
  have := (h.xpos (x:=y) (by omega) (by omega)).2
  have eq : X w A B C D x=0 := by omega
  simpa [X,extra,ref_zero hb _ _ _ hu] using eq

theorem middle {x : Nat} (hx : 0<x) (hy : x≤B+C+D+1) : X w A B C D x = 0 := by
  have h' := std_bits (A:=A) h.par.1 h.sw h.left hx (by omega : x≤B+D+C+1)
  simp [X,extra,h']

theorem right {x : Nat} (hx : 0<x) (hu : x<A) (he : x≠A-B) :
    bit w.reverse x = 0 := by
  obtain ⟨hb,ha,hc,hd⟩ := h.par
  have py := (h.ypos hx (by omega)).2
  have eq : Y w A B C D x = 0 := by
    by_cases hr : x=B+D
    · subst x
      let y := A+C-(B+D)
      have ey : y=A+C-(B+D) := rfl
      have e := h.cubic hx (y:=y) (z:=B+D) (by omega) (by omega) (by omega)
      have := (h.ypos (x:=y) (by omega) (by omega)).2
      rw [gap_zero (a:=A+D) (b:=A+C) (i:=y) (by omega) (by omega),
        gap_zero (a:=A+D) (b:=A+C) (i:=B+D) (by omega) (by omega),
        gap_neg (show B+C≠B+D by omega)] at e
      by_cases h' : y=B+D
      · rw [h',gap_neg (show B+C≠B+D by omega)] at e
        simp at e;omega
      rw [gap_zero (i:=y) (by omega) h'] at e
      simp at e;omega
    let y := A+D-x
    have ey : y=A+D-x := rfl
    have e := h.cubic hx (y:=y) (z:=B+C) (by omega) (by omega) (by omega)
    have py' := (h.ypos (x:=y) (by omega) (by omega)).2
    have py'' := (h.ypos (x:=B+C) (by omega) (by omega)).2
    rw [gap_zero (a:=A+D) (b:=A+C) (i:=x) (by omega) (by omega),
      gap_zero (a:=A+D) (b:=A+C) (i:=B+C) (by omega) (by omega),
      h.middle (x:=B+C) (by omega) (by omega),gap_one (show B+C≠B+D by omega)] at e
    have hxy : X w A B C D x * (gap (A+D) (A+C) y + 0)=0 := by
      by_cases h' : y=A+C
      · rw [h.middle hx (by omega),Int.zero_mul]
      rw [gap_zero (by omega) h'];simp
    rw [hxy] at e
    have hxt : gap (B+C) (B+D) x = 0 ∨ gap (B+C) (B+D) x = 1 := by
      unfold gap atPos;omega
    have hyt : gap (B+C) (B+D) y = 0 ∨ gap (B+C) (B+D) y = 1 := by
      unfold gap atPos;omega
    rcases hxt with p|p <;> rcases hyt with q|q <;> simp [p,q] at e <;> omega
  simpa [Y,extra,ref,ref_reverse,ref_zero (show 2≤A by omega) _ _ _ hu] using eq

end Common


theorem depth_split {v : Word} {x y : Nat} (hs : x+y=v.length) :
    v.count true=depth v x + depth v.reverse y := by
  have he : v.reverse.take y=(v.drop x).reverse := by
    rw [List.reverse_drop,show v.length-x=y by omega]
  unfold depth
  rw [he,List.count_reverse,←List.count_append,List.take_append_drop]

theorem standard_count {v : Word} {A B p q : Nat} (hb : 2≤B) (ha : 2≤A)
    (hp : 0<p) (hq : 0<q) (hs : v.length+1=A+B+p+q)
    (hv : Standard v B p q) :
    v.count true=p+q+depth v (B-1)+depth v.reverse (A-1) := by
  have hl := depth_run hv.1.1 (i:=B+p-1) (by omega) (by omega) (by omega)
  have hr := depth_run hv.2.1 (i:=B+p+q) (by omega) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hr
  have hz := depth_succ v (B+p-1)
  rw [show B+p-1+1=B+p by omega,hv.1.2.2] at hz
  rw [depth_split (x:=B+p+q) (y:=A-1) (by omega)]
  omega

theorem only_cut {v : Word} {e b : Nat} (hb : 2≤b) (he : bit v b=1)
    (hc : depth v (b-1) ≤ 1) (hx : edge false v=e) :
    e≤b ∧ (e<b → depth v (b-1)=1) ∧
      ∀ i, 0<i → i<b → (bit v i=1 ↔ i=e) := by
  have cl := edge_zero v
  rw [hx] at cl
  have eu : e≤b := by
    by_cases h : b<e
    · rw [cl b (by omega) h] at he;contradiction
    omega
  have ep := edge_pos false v
  have ev : bit v e=1 := by
    have aux (i : Nat) (hi : 0<i) (hj : i≤b) (h : bit v i=1) : bit v e=1 := by
      induction i using Nat.strongRecOn with
      | ind i ih =>
        by_cases H : Clear v i
        · have := edge_cut hi h H
          rwa [show e=i by omega]
        · have ex : ∃ j, 0<j ∧ j<i ∧ bit v j=1 := by
            apply Classical.byContradiction
            intro hn
            exact H (fun j a b => (bit_bool v j).resolve_right (fun c => hn ⟨j,a,b,c⟩))
          obtain ⟨j,a,b,c⟩ := ex
          exact ih j b a (by omega) c
    exact aux b (by omega) (by omega) he
  refine ⟨eu,fun h => by have := depth_pos (show 0<e by omega) (show e≤b-1 by omega) ev;omega,?_⟩
  intro i hi hu
  constructor
  · intro he'
    by_cases el : i<e
    · rw [cl i hi el] at he';contradiction
    by_cases eh : i=e
    · assumption
    have hdep := depth_pos (show 0<e by omega) (show e≤i-1 by omega) ev
    have di := depth_succ v (i-1)
    rw [show i-1+1=i by omega,he'] at di
    have hmn : depth v i ≤ depth v (b-1) := by
      have h : v.take i ++ ((v.take (b-1)).drop i)=v.take (b-1) := by
        have H := List.take_append_drop i (v.take (b-1))
        rwa [List.take_take,Nat.min_eq_left (by omega)] at H
      unfold depth
      conv => rhs; rw [←h,List.count_append]
      omega
    omega
  · rintro rfl;exact ev

theorem count_common {w f : Word} {A B C D : Nat} (h : Scene w f A B C D)
    (hw : Standard w B D C) (hf : Standard f B C D)
    (he : Tableaux.Ends.Same (decode w) (decode f))
    (hl : w.count true=f.count true) (hn : w.count true ≤ C+D+1) :
    Common w f A B C D := by
  obtain ⟨hb,ha,hc,hd⟩ := h.par
  have hA : 2≤A := by omega
  have dw := standard_count hb hA (by omega) (by omega) (by have := h.len;omega) hw
  have df := standard_count hb hA (by omega) (by omega) h.len' hf
  have wa : bit w.reverse A=1 := by
    rw [h.wrev (y:=B+C+D) (by omega) (by omega) (by omega)]
    exact hw.2.1 _ (by omega) (by omega)
  have fa : bit f.reverse A=1 := by
    rw [h.frev (y:=B+C+D) (by omega) (by omega) (by omega)]
    exact hf.2.1 _ (by omega) (by omega)
  have ww := only_cut hb (hw.1.1 _ (by omega) (by omega)) (by omega) rfl
  have ff := only_cut hb (hf.1.1 _ (by omega) (by omega)) (by omega) rfl
  have wr := only_cut hA wa (by omega) rfl
  have fr := only_cut hA fa (by omega) rfl
  have es := same_edge he
  unfold SamePair at es
  have eq₁ : edge false w=edge false f := by omega
  have eq₂ : edge false w.reverse=edge false f.reverse := by omega
  refine ⟨h,hw,hf,?_,?_⟩
  · intro x hx hy
    have := ww.2.2 _ hx hy
    have := ff.2.2 _ hx hy
    have := bit_bool w x
    have := bit_bool f x
    omega
  · intro x hx hy
    have := wr.2.2 _ hx hy
    have := fr.2.2 _ hx hy
    have := bit_bool w.reverse x
    have := bit_bool f.reverse x
    omega


namespace Common
variable {w f : Word} {A B C D : Nat} (h : Common w f A B C D)
include h


/-- One implication of C9, in a form usable by the exclusion argument. -/
theorem bound : w.count true ≤ C+D+1 := by
  obtain ⟨hb,ha,hc,hd⟩ := h.par
  have dw := standard_count hb (by omega : 2≤A) (by omega) (by omega)
    (by have := h.len;omega) h.sw
  have dl := clear_depth h.left (i:=B-1) (by omega)
  have dr := depth_one (v:=w.reverse) (b:=A) (e:=A-B) (by
    intro i hi hj he
    by_cases H : i=A-B
    · assumption
    rw [h.right hi hj H] at he
    contradiction) (i:=A-1) (by omega)
  omega

end Common


theorem std_split {v : Word} {A B p q : Nat} (hb : 2≤B) (ha : B<A)
    (hs : v.length+1=A+B+p+q) (hv : Standard v B p q) (hc : Clear v B) :
    v = reference 1 B p q ++ (v.reverse.take (A-1)).reverse := by
  have hlen : (reference 1 B p q).length=B+p+q := by
    simp [reference];omega
  have h : v.take (B+p+q)=(reference 1 B p q).take (B+p+q) :=
    take_eq_bits (by omega) (by omega) (fun _ hx hy => std_bits hb hv hc hx (by omega))
  conv at h => rhs; rw [List.take_of_length_le (by omega)]
  have hdrop : v.reverse.take (A-1)=(v.drop (B+p+q)).reverse := by
    rw [List.reverse_drop,show v.length-(B+p+q)=A-1 by omega]
  rw [hdrop,List.reverse_reverse,←h,List.take_append_drop]

theorem std_empty {v : Word} {A B p q : Nat} (hb : 2≤B) (ha : B<A)
    (hs : v.length+1=A+B+p+q) (hv : Standard v B p q)
    (hc : Clear v B) (hr : Clear v.reverse A) : v=reference A B p q := by
  have h : v.reverse.take (A-1)=(List.replicate (A-1) false).take (A-1) := by
    apply take_eq_bits (by simp;omega) (by simp)
    intro i hi hj
    rw [hr i hi (by omega)]
    simp [bit,show i-1<A-1 by omega]
  conv at h => rhs; rw [List.take_of_length_le (by simp)]
  rw [std_split hb ha hs hv hc,h]
  simp [reference]

open Families

theorem std_extra {v : Word} {A B p q : Nat} (hb : 2≤B) (ha : B<A)
    (hp : 0<p) (hq : 0<q) (hs : v.length+1=A+B+p+q) (hv : Standard v B p q)
    (hc : Clear v B) (hr : ∀ x, 0<x → x<A → (bit v.reverse x=1 ↔ x=A-B)) :
    v = (word (fourthPair A B q p)).reverse := by
  let t := List.replicate (A-B-1) false ++ [true] ++ List.replicate (B-1) false
  have hl : t.length=A-1 := by simp [t];omega
  have h : v.reverse.take (A-1)=t.take (A-1) := by
    apply take_eq_bits (by simp;omega) (by omega)
    intro i hi hj
    have h' := hr i hi (by omega)
    have e := bit_bool v.reverse i
    have ht : bit t i=1 ↔ i=A-B := by
      simp only [t,bit,List.getElem?_append,List.length_append,List.length_replicate,
        List.getElem?_replicate,List.length_cons,List.length_nil,ite_eq_right (Nat.ne_of_gt hi)]
      split
      · split
        · simp;omega
        · rw [show i-1-(A-B-1)=0 by omega];simp;omega
      · simp;omega
    have := bit_bool t i
    omega
  conv at h => rhs; rw [List.take_of_length_le (by omega)]
  have hw : word (fourthPair A B q p) =
      List.replicate (A-B-1) false ++ true :: reference B B q p := by
    change word ([A-B] ++ shape B B q p) = _
    rw [word_append (by simp) (by simp [shape]),shape_word _ _ hq hp];rfl
  rw [std_split hb ha hs hv hc,h,hw]
  conv => rhs; rw [List.reverse_append,List.reverse_cons,ref_reverse]
  simp [reference,t,List.append_assoc]


namespace Common
variable {w f : Word} {A B C D : Nat} (h : Common w f A B C D)
include h


theorem positions :
    (w=ref A B C D ∧ f=ref A B D C) ∨
    (w=(word (fourthPair A B C D)).reverse ∧
     f=(word (fourthPair A B D C)).reverse) := by
  obtain ⟨hb,ha,hc,hd⟩ := h.par
  have cf : Clear f B := fun i hi hj => (h.sl i hi hj).symm.trans (h.left i hi hj)
  have hs : w.length+1=A+B+D+C := by rw [h.len];omega
  rcases bit_bool w.reverse (A-B) with he|he
  · have cw : Clear w.reverse A := by
      intro i hi hj
      by_cases e : i=A-B
      · rwa [e]
      exact h.right hi hj e
    have cf' : Clear f.reverse A := fun i hi hj => (h.sr i hi hj).symm.trans (cw i hi hj)
    exact .inl ⟨std_empty hb ha hs h.sw h.left cw,std_empty hb ha h.len' h.sf cf cf'⟩
  · have cw (i : Nat) (hi : 0<i) (hj : i<A) : bit w.reverse i=1 ↔ i=A-B := by
      by_cases e : i=A-B
      · simp [e,he]
      simp [e,h.right hi hj e]
    have cf' (i : Nat) (hi : 0<i) (hj : i<A) : bit f.reverse i=1 ↔ i=A-B := by
      rw [←h.sr i hi hj];exact cw i hi hj
    exact .inr ⟨std_extra hb ha (by omega) (by omega) hs h.sw h.left cw,
      std_extra hb ha (by omega) (by omega) h.len' h.sf cf cf'⟩

end Common

end Tom41.Align
