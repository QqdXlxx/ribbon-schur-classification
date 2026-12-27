import Tom41.AlignFront

/-!
# Detecting the first offset without a bound on the number of rows

Let k=B+C+l be the first discrepancy with the reference word on
the second run. The marked part has length N-k. Both right prefixes
are clear through min(l-1,B+C). This suffices for the leading-degree
argument even when l>B or the marked part is not unique.
-/
namespace Tom41.Align
open Cut Tableaux Endpoints

theorem take_eq_bits {w f : Word} {i : Nat}
    (hw : i≤w.length) (hf : i≤f.length)
    (h : ∀ x, 0<x → x≤i → bit w x = bit f x) : w.take i = f.take i := by
  apply List.ext_getElem
  · simp;omega
  intro a ha hb
  rw [List.getElem_take,List.getElem_take]
  have ha' : a<i := by simp at ha;omega
  have e := h (a+1) (by omega) (by omega)
  simp [bit,List.getElem?_eq_getElem (by omega : a<w.length),
    List.getElem?_eq_getElem (by omega : a<f.length)] at e
  grind

theorem std_bits {w : Word} {A B p q x : Nat}
    (hb : 2≤B) (hr : Standard w B p q) (hc : Clear w B)
    (hx : 0<x) (hy : x≤B+p+q+1) :
    bit w x = bit (reference A B p q) x := by
  have h := ref_bit hb A p q x
  have ht := bit_bool (reference A B p q) x
  by_cases hB : x<B
  · rw [hc x hx hB];omega
  by_cases hp : x<B+p
  · rw [hr.1.1 _ (by omega) hp];omega
  by_cases he : x=B+p
  · subst x;rw [hr.1.2.2];omega
  by_cases hq : x<B+p+1+q
  · rw [hr.2.1 _ (by omega) hq];omega
  have hh : x=B+p+1+q := by omega
  subst x;rw [hr.2.2.2];omega

abbrev K (B C l : Nat) := B+C+l
abbrev M (A D l : Nat) := A+D-l

structure Offset (w f : Word) (A B C D l : Nat) : Prop extends Scene w f A B C D where
  sw : Standard w B D C
  sf : Shifted f A B C D
  cf : Clear f B
  lo : 1≤l
  hi : l≤D+1
  leftA : K B C l<A
  mismatch : bit f (K B C l) ≠ bit (ref A B D C) (K B C l)
  prior : ∀ i, B+C<i → i<K B C l → bit f i=1 ∨ (l=2 ∧ i=B+C+1)

namespace Offset
variable {w f : Word} {A B C D l : Nat} (h : Offset w f A B C D l)
include h

theorem size :
    w.length+1=K B C l + M A D l ∧ 0<M A D l := by
  have := h.lo
  have := h.hi
  have := h.leftA
  have := h.len
  unfold K M at *
  omega

theorem wbit {i : Nat} (hi : 0<i) (hj : i≤K B C l) :
    bit w i = bit (ref A B C D) i := by
  have := h.hi
  exact std_bits h.par.1 h.sw (h.clear_w h.sf) hi (by unfold K at hj;omega)

theorem fbit {i : Nat} (hi : 0<i) (hj : i≤B+C) :
    bit f i = bit (ref A B D C) i := by
  have hb := h.par.1
  have e := ref_bit hb A C D i
  have e' := bit_bool (reference A B C D) i
  unfold ref
  by_cases hn : i<B
  · rw [h.cf i hi hn];omega
  by_cases ht : i=B+C
  · subst i;rw [h.Q.2.1];omega
  rw [h.rf₁.1 i (by omega) (by omega)];omega

theorem frev_bit {i : Nat} (hi : B+C<i) (hj : i≤K B C l) :
    bit f.reverse i = bit (ref A B D C) i := by
  have hb := h.par.1
  have hl := h.hi
  have hr := h.reflected h.sf
  have e := ref_bit hb A C D i
  have e' := bit_bool (reference A B C D) i
  unfold K at hj
  unfold ref
  by_cases hn : i<B+C+1+D
  · rw [hr.1 _ (by omega) hn];omega
  · have hh : i=B+C+1+D := by omega
    subst i;rw [hr.2.2];omega

theorem rev_delta {i : Nat} (hi : 0<i) (hj : i≤K B C l) :
    bit w.reverse i - bit f i = bit f.reverse i - bit (ref A B D C) i := by
  obtain ⟨hb,ha,hc,hd⟩ := h.par
  have hl := h.leftA
  have e := h.E hi (by omega)
  have hw := h.wbit hi hj
  have := ref_bit hb A C D i
  have := ref_bit hb A D C i
  have := bit_bool (reference A B C D) i
  have := bit_bool (reference A B D C) i
  have := h.hi
  unfold K at hj hl
  unfold ref at hw ⊢
  unfold atPos at e
  omega

theorem flip {i : Nat} (hi : B+C<i) (hj : i≤K B C l) :
    bit w.reverse i = bit f i := by
  have := h.frev_bit hi hj
  have := h.rev_delta (i:=i) (by omega) hj
  omega

end Offset


namespace Offset
variable {w f : Word} {A B C D l : Nat} (h : Offset w f A B C D l)
include h


theorem early_rev {i : Nat} (hi : 0<i) (hj : i≤B+C) :
    bit w.reverse i = bit f.reverse i := by
  have := h.lo
  have := h.rev_delta hi (by unfold K;omega)
  rw [h.fbit hi hj] at this;omega

theorem left_agree {i : Nat} (hi : i<K B C l) (hh : i≤B+C ∨ l≠2) :
    f.take i = (ref A B D C).take i := by
  have := h.size
  apply take_eq_bits (by rw [h.cmp.fw];omega) (by rw [h.cmp.vw];omega)
  intro x hx hxi
  by_cases he : x≤B+C
  · exact h.fbit hx he
  have hp := h.prior (i:=x) (by omega) (by omega)
  have hl := h.hi
  unfold K at hi
  rw [show bit f x=1 by omega]
  exact ((ref_bit h.par.1 _ _ _ _).mpr (by omega)).symm

theorem right_agree {i : Nat} (hi : i<K B C l) (hh : i≤B+C ∨ l≠2) :
    w.reverse.take i = f.reverse.take i := by
  have := h.size
  apply take_eq_bits (by rw [List.length_reverse];omega)
    (by rw [List.length_reverse,h.cmp.fw];omega)
  intro x hx hxi
  have := h.rev_delta hx (by omega)
  have he := h.left_agree hi hh
  have H := congrArg (fun u : Word => u[x-1]?) he
  simp only [List.getElem?_take,ite_eq_left (show x-1<i by omega)] at H
  have hb : bit f x=bit (ref A B D C) x := by simp [bit,H]
  omega

theorem tau {x : Nat} (hx : 0<x) (hy : x≤B+C) (hl : x<l) :
    bit w.reverse x = 0 := by
  obtain ⟨hb,ha,hc,hd⟩ := h.par
  have hK := h.leftA
  have hD := h.hi
  unfold K at hK
  by_cases he : x=B+C
  · rw [he,(h.qrev h.sf).1]
  by_cases h₁ : x=1
  · rw [h₁];exact end_zero h.cmp.hw.2
  have hk : B+C+x<K B C l := by unfold K;omega
  have hp := h.prior (i:=B+C+x) (by omega) hk
  have fk : bit f (B+C+x)=1 := by omega
  have fk' := (h.reflected h.sf).1 (B+C+x) (by omega) (by omega)
  have wx : bit w x = bit f x := by
    rw [h.wbit hx (by unfold K;omega),h.fbit hx hy]
    exact (reference_eq h.par (x:=x) (by unfold Ordinary;omega)).1
  have e := h.step_q (by omega) (h.qrev h.sf).1 hx (by omega) rfl (by omega)
  rw [h.flip (by omega) (Nat.le_of_lt hk),fk,fk',←h.early_rev hx hy,
    ←wx,h.wbit (i:=B+C+x) (by omega) (Nat.le_of_lt hk),
    h.wbit (i:=x) hx (by unfold K;omega),←h.frev_bit (by omega) (Nat.le_of_lt hk),fk'] at e
  rw [Int.mul_sub] at e
  simp at e
  omega

theorem zero_right {x : Nat} (hx : 0<x) (hy : x≤B+C) (hl : x<l) :
    bit f.reverse x=0 := (h.early_rev hx hy).symm.trans (h.tau hx hy hl)

theorem reference_right (p q : Nat) {i : Nat} (hi : i<K B C l) (F : Row → Int)
    (hs : (reference A B p q).length=w.length) :
    piece (reference A B p q) F (M A D l) i=0 := by
  have := h.size
  have := h.leftA
  obtain ⟨hb,ha,hc,hd⟩ := h.par
  apply piece_none F h.size.2 (j:=K B C l-i) (by omega)
  refine .inr ⟨by omega,?_⟩
  rw [ref_reverse]
  exact ref_zero (by omega : 2≤A) _ _ _ (by omega)

end Offset


namespace Offset
variable {w f : Word} {A B C D l : Nat} (h : Offset w f A B C D l)
include h


theorem far_low {i : Nat} (hi : i<K B C l) (hq : B+C<i)
    {F : Row → Int} {n : Nat} (hn : C+l+1≤n) (ht : Hom F n)
    {v : Word} (hs : v.length=w.length) (hc : Clear v B)
    (hz : ∀ x, 0<x → x≤B+C → x<l → bit v.reverse x=0) :
    piece v F (M A D l) i=0 := by
  let j := K B C l-i
  have ej : j=K B C l-i := rfl
  have H := h.size.1
  have hb := h.par.1
  unfold K at hi ej H
  by_cases hj : j≤B+C
  · exact piece_none F h.size.2 (j:=j) (by omega)
      (.inr ⟨by omega,hz j (by omega) hj (by omega)⟩)
  apply piece_low h.size.2 (j:=j) (by omega) ht
  have hz' : Clear v.reverse (B+C+1) := fun x hx hy => hz x hx (by omega) (by omega)
  have := clear_depth hc (i:=B-1) (by omega)
  have := clear_depth hz' (i:=B+C) (by omega)
  have := depth_between v (x:=B-1) (y:=i) (by omega)
  have := depth_between v.reverse (x:=B+C) (y:=j) (by omega)
  omega

theorem three_pieces {F : Row → Int} {n : Nat} (hn : C+l+1≤n) (ht : Hom F n)
    (hs : Sym F) :
    (piece w F (M A D l) 0 - piece f F (M A D l) 0) +
      piece w F (M A D l) (B+C) +
      (piece (ref A B D C) F (M A D l) (K B C l) - piece f F (M A D l) (K B C l)) = 0 := by
  have H := h.size.1
  have Hl := h.lo
  have hb := h.par.1
  have hc := h.par.2.2.1
  have hd := h.par.2.2.2
  have ha := h.par.2.1
  have hq : B+C<K B C l := by unfold K;omega
  have e := border_three h.cmp H hq (by omega) hs (by
    intro i hi hp he
    rw [excess,h.reference_right D C hi F h.cmp.uw,h.reference_right C D hi F h.cmp.vw]
    by_cases hq' : B+C<i
    · rw [h.far_low hi hq' hn ht rfl (h.clear_w h.sf) (fun _ => h.tau),
        h.far_low hi hq' hn ht h.cmp.fw h.cf (fun _ => h.zero_right)];rfl
    by_cases hB : i<B
    · rw [piece_none F h.size.2 (j:=K B C l-i) (v:=w) (i:=i) (by omega)
          (.inl ⟨hp,h.clear_w h.sf i hp hB⟩),
        piece_none F h.size.2 (j:=K B C l-i) (v:=f) (i:=i) (by rw [h.cmp.fw];omega)
          (.inl ⟨hp,h.cf i hp hB⟩)];rfl
    have left : w.take i = f.take i := by
      apply take_eq_bits (by omega) (by rw [h.cmp.fw];omega)
      intro x hx hxi
      rw [h.wbit hx (by omega),h.fbit hx (by omega)]
      exact (reference_eq h.par (x:=x) (by unfold Ordinary;omega)).1
    have right := h.right_agree (i:=K B C l-i) (by omega) (by unfold K;omega)
    rw [piece_eq F h.size.2 (by omega) (by rw [h.cmp.fw];omega) left right]
    omega)
  have hw : w.take (K B C l) = (ref A B C D).take (K B C l) :=
    take_eq_bits (by have := h.size.2;omega) (by rw [h.cmp.uw];have := h.size.2;omega)
      (fun _ => h.wbit)
  have ew := piece_eq F h.size.2 (j:=0) (by omega) (by rw [h.cmp.uw];omega) hw (by simp)
  have ef : piece f F (M A D l) (B+C) = 0 :=
    piece_none F h.size.2 (j:=K B C l-(B+C)) (by rw [h.cmp.fw];omega)
      (.inl ⟨by omega,h.Q.2.1⟩)
  have h₀ : 0<K B C l := by omega
  unfold excess at e
  rw [h.reference_right D C h₀ F h.cmp.uw,h.reference_right C D h₀ F h.cmp.vw,
    h.reference_right D C hq F h.cmp.uw,h.reference_right C D hq F h.cmp.vw,ew,ef] at e
  omega

end Offset


namespace Offset
variable {w f : Word} {A B C D l : Nat} (h : Offset w f A B C D l)
include h


theorem depth_q : depth w (B+C) = C+1 := by
  obtain ⟨hb,ha,hc,hd⟩ := h.par
  have := clear_depth (h.clear_w h.sf) (i:=B-1) (by omega)
  have := depth_run h.rw₁.1 (i:=B+C) (by omega) (by omega) (by omega)
  omega

theorem no_split {F : Row → Int} {n : Nat} (hn : C+l+1≤n) (ht : Hom F n)
    (hz : l=2 → bit w.reverse 2=0) :
    piece w F (M A D l) (B+C)=0 := by
  have H := h.size.1
  have Hl := h.lo
  have hb := h.par.1
  unfold K at H
  by_cases he : l=1
  · apply piece_none F h.size.2 (j:=1) (by omega)
    exact .inr ⟨by omega,end_zero h.cmp.hw.2⟩
  by_cases he' : l=2
  · apply piece_none F h.size.2 (j:=2) (by omega)
    exact .inr ⟨by omega,hz he'⟩
  have h₂ : Clear w.reverse 3 := fun i hi hj => h.tau hi (by omega) (by omega)
  have := clear_depth h₂ (i:=2) (by omega)
  have := depth_between w.reverse (x:=2) (y:=l) (by omega)
  apply piece_low h.size.2 (j:=l) (by omega) ht
  rw [h.depth_q]
  omega

end Offset

structure Blocks (w f : Word) (A B C D l : Nat) (u v : Word) : Prop where
  ul : u.length=w.length
  vl : v.length=w.length
  uc : bit u (K B C l)=1
  vc : bit v.reverse (K B C l)=1
  ue : u.take (K B C l-1)=(ref A B D C).take (K B C l-1)
  ve : v.reverse.take (K B C l-1)=f.reverse.take (K B C l-1)
  test : ∀ {F : Row → Int} {n : Nat}, C+l+1≤n → Hom F n → Sym F →
    piece u F (M A D l) (K B C l) + piece w F (M A D l) (B+C) = piece v F (M A D l) 0

namespace Offset
variable {w f : Word} {A B C D l : Nat} (h : Offset w f A B C D l)
include h

theorem blocks : ∃ u v, Blocks w f A B C D l u v := by
  obtain ⟨hb,ha,hc,hd⟩ := h.par
  have h₁ := h.lo
  have h₂ := h.hi
  have H := h.size.1
  have hk : B+C<K B C l := by unfold K;omega
  have e := h.flip hk (Nat.le_refl _)
  have e' := h.frev_bit hk (Nat.le_refl _)
  have hm := h.mismatch
  have ht := bit_bool (ref A B D C) (K B C l)
  rcases bit_bool f (K B C l) with he|he
  · refine ⟨ref A B D C,f,h.cmp.vw,h.cmp.fw,by omega,by omega,rfl,rfl,?_⟩
    intro F n hn ht hs
    have eq := h.three_pieces hn ht hs
    have a := piece_none F h.size.2 (i:=0) (j:=K B C l) (v:=w)
      (by omega) (.inr ⟨by omega,by omega⟩)
    have b := piece_none F h.size.2 (i:=K B C l) (j:=0) (v:=f)
      (by rw [h.cmp.fw];omega) (.inl ⟨by omega,he⟩)
    omega
  · have hD : l=D+1 := by
      have hu := ref_bit hb A C D (K B C l)
      unfold ref at ht hm
      unfold K at ht hm he hu
      omega
    refine ⟨f,w,h.cmp.fw,rfl,he,by omega,
      h.left_agree (by omega) (.inr (by omega)),h.right_agree (by omega) (.inr (by omega)),?_⟩
    intro F n hn ht hs
    have eq := h.three_pieces hn ht hs
    have a := piece_none F h.size.2 (i:=0) (j:=K B C l) (v:=f)
      (by rw [h.cmp.fw];omega) (.inr ⟨by omega,by omega⟩)
    have b := piece_none F h.size.2 (i:=K B C l) (j:=0) (v:=ref A B D C)
      (by rw [h.cmp.vw];omega) (.inl ⟨by omega,by omega⟩)
    have := h.no_split hn ht (by omega)
    omega

end Offset

end Tom41.Align
