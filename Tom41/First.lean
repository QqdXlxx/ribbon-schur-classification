import Tom41.Last
import Tom41.AlignOffset

/-! Local reproof of M5. Splitting the two small indices in a
labelled cubic test detects the two complementary prefix bits. -/
namespace Tom41.Mixed
open Cut Tableaux Endpoints Depth Align

variable {w f u v : Word} {A B C D k i j x y z : Nat} {α β : Row}

theorem three (h : Compare w f u v) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hs : x+y+z = w.length+1) :
    tri w f x y z = tri u v x y z := by
  have e := h.eq (Descent.mult [x,y,z]) (fun _ _ p => Paths.single_perm p [x,y,z])
  simp only [labelled _ hx hy hz] at e
  rw [triple_difference _ _ hx hy hz hs.symm h.fw,
    triple_difference _ _ hx hy hz (by rw [h.uw,hs]) (h.vw.trans h.uw.symm)] at e
  exact e

def Agree (w f : Word) (i : Nat) :=
  bit w i = bit f i ∧ bit w.reverse i = bit f.reverse i

theorem tri_linear (hl : f.length=w.length) (hi : 0<i) (hz : 0<z) (hs : i+z=w.length+1)
    (hx : Agree w f x) (hy : Agree w f y) :
    tri w f x y z =
      (bit w x + bit w y) * (bit w i - bit f i) +
      (bit w.reverse x + bit w.reverse y) * (bit w.reverse i - bit f.reverse i) := by
  have ez {a : Word} (l : a.length=w.length) :
      bit a.reverse z=bit a i ∧ bit a z=bit a.reverse i := by
    rw [bit_reverse _ _ hi (by omega),bit_reverse _ _ hz (by omega),
      show a.length+1-i=z by omega,show a.length+1-z=i by omega]
    exact ⟨rfl,rfl⟩
  have ew := ez (a:=w) rfl
  have ef := ez hl
  simp only [tri,T,←hx.1,←hx.2,←hy.1,←hy.2,ew.1,ew.2,ef.1,ef.2,Int.add_mul,Int.mul_sub]
  rw [Int.mul_comm (bit w.reverse i) (bit w.reverse x),
      Int.mul_comm (bit f.reverse i) (bit w.reverse x),
      Int.mul_comm (bit w.reverse i) (bit w.reverse y),
      Int.mul_comm (bit f.reverse i) (bit w.reverse y)]
  omega

theorem test_split (hp : BParams A B C D) (m : Depth.Mixed α β A B C D w f k)
    (hx : 0<x) (hy : 0<y) (hx' : x<k) (hy' : y<k) (hi : i≤B+C) (hs : x+y=i) :
    (bit w x + bit w y) * (bit w i - bit f i) +
    (bit w.reverse x + bit w.reverse y) * (bit w.reverse i - bit f.reverse i) =
    (bit (reference A B D C) x + bit (reference A B D C) y) *
    (bit (reference A B D C) i - bit (reference A B C D) i) := by
  have h := left_of hp m
  have hl := h.len
  have hw := h.cmp.uw
  have hv := h.cmp.vw
  have hb := m.bound
  have e (j : Nat) (hj : 0<j) (hj' : j<k) : Agree w f j := by
    have t := m.first j hj hj'
    unfold Agree Change at *;omega
  have r (j : Nat) (hj : j<k) : Agree (reference A B D C) (reference A B C D) j :=
    ⟨ref_left hp (by omega),by rw [ref_reverse,ref_reverse];exact ref_right hp (by omega)⟩
  have ha := hp.2.1
  have t := three h.cmp hx hy (show 0<w.length+1-i by omega) (by omega)
  rw [tri_linear h.cmp.fw (show 0<i by omega) (by omega) (by omega) (e x hx hx') (e y hy hy'),
      tri_linear (hv.trans hw.symm) (show 0<i by omega) (by omega) (by omega) (r x hx') (r y hy'),
      ref_reverse,ref_reverse,ref_right hp hi,Int.sub_self,Int.mul_zero,Int.add_zero] at t
  exact t

theorem left_bits (hp : BParams A B C D) (m : Depth.Mixed α β A B C D w f k)
    (hk : B+C ≤ k+1) (hi : 0<i) (hi' : i<k) :
    bit w i = (if i≤C then 1 else 0) ∧ bit f i = (if i≤C then 1 else 0) := by
  have h := left_of hp m
  have hb := m.bound
  have u := m.first i hi hi'
  unfold Change at u
  have hp' := h.p_eq
  by_cases ha : i≤C
  · have := initial_bits (w:=w) hi (by omega)
    simp only [ha,ite_true];omega
  have hc := hp.2.2.1
  have g := test_split hp m hi (show 0<B+C-i by omega) hi' (by omega)
    (Nat.le_refl (B+C)) (by omega)
  have z := ref_zero hp.1 A D C (show B+C-i<B by omega)
  have a := (ref_bit hp.1 A D C (B+C)).mpr (by have := hp.2.2.2;omega)
  have b := (bit_bool (reference A B C D) (B+C)).resolve_right
    (mt (ref_bit hp.1 A C D _).mp (by omega))
  rw [m.bit_w,m.bit_f,m.bit_rev,z,a,b,Int.sub_self,Int.mul_zero,
    Int.sub_zero,Int.mul_one,Int.mul_one] at g
  have t := bit_bool w i
  have v := bit_bool w (B+C-i)
  have e := ref_bit hp.1 A D C i
  have r := bit_bool (reference A B D C) i
  simp only [ha,ite_false]
  by_cases h' : B+C-i ≤ C
  · have := initial_bits (w:=w) (x:=B+C-i) (by omega) (by omega);omega
  omega

theorem right_bits (hp : BParams A B C D) (m : Depth.Mixed α β A B C D w f k)
    (hk : k+1=B+C) (hi : 0<i) (hi' : i<k) :
    bit w.reverse i = (if i≤B-2 then 0 else 1) ∧
    bit f.reverse i = (if i≤B-2 then 0 else 1) := by
  have h := left_of hp m
  have sw : Sw w f k := m.differs
  have hk' : k=B+C-1 := by omega
  have t := h.prev.2 (by rwa [←hk'])
  rw [←hk'] at t
  have p := h.p_eq
  have hs := h.start (by omega) sw
  have hb := h.beyond sw
  have u := m.first i hi hi'
  unfold Change at u
  split
  · rename_i h₁
    have hj : 0<k-i := by omega
    have hj' : k-i<k := by omega
    have g := test_split hp m hi hj hi' hj' (show k≤B+C by omega) (by omega)
    rw [ref_left hp (show k<B+C by omega),t.1,t.2.1,t.2.2.1,t.2.2.2.1] at g
    have ex := (left_bits hp m (by omega) hi hi').1
    have ey := (left_bits hp m (by omega) hj hj').1
    simp only [Int.sub_self,Int.mul_zero,Int.sub_zero,Int.mul_one,Int.zero_sub,
      Int.mul_neg] at g
    have := bit_bool w.reverse i
    have := bit_bool w.reverse (k-i)
    by_cases ha : i≤C
    · have := h.run_before (by omega) hs hj' (by omega)
      split at ex <;> split at ey <;> omega
    split at ex <;> split at ey <;> omega
  · exact h.run_before (by omega) hs hi' (by omega)

abbrev preL (C b : Nat) := List.replicate C true ++ List.replicate b false
abbrev preR (C b : Nat) := List.replicate b false ++ List.replicate C true

theorem preL_bit {b : Nat} (hi : 0<i) :
    bit (preL C b) i = if i≤C then 1 else 0 := by
  simp only [preL,bit,List.getElem?_append,List.length_replicate,
    List.getElem?_replicate]
  grind

theorem preR_bit {b : Nat} (hi : 0<i) (hi' : i≤C+b) :
    bit (preR C b) i = if i≤b then 0 else 1 := by
  simp only [preR,bit,List.getElem?_append,List.length_replicate,
    List.getElem?_replicate]
  grind

def bV (b : Bool) : Int := if b then 1 else 0

theorem expose {w : Word} {b : Bool} (hi : 0<i) (hi' : i≤w.length)
    (hb : bit w i = bV b) :
    ∃ t, w.drop (i-1) = b::t := by
  have e : w[i-1] = b := by
    simp [bit,show i ≠ 0 by omega,List.getElem?_eq_getElem (by omega : i-1<w.length),bV] at hb
    cases b <;> cases h : w[i-1] <;> simp_all
  exact ⟨w.drop (i-1+1),by rw [List.drop_eq_getElem_cons (by omega : i-1<w.length),e]⟩

theorem reveal {w r : Word} {b : Bool} (hl : r.length+1=i) (hw : i≤w.length)
    (h : ∀ j, 0<j → j<i → bit w j=bit r j) (hb : bit w i=bV b) :
    ∃ t, w=r++b::t := by
  have t := take_eq_bits (i:=i-1) (w:=w) (f:=r) (by omega) (by omega)
    (fun j hj hj' => h j hj (by omega))
  rw [List.take_of_length_le (by omega : r.length≤i-1)] at t
  obtain ⟨u,hu⟩ := expose (by omega) hw hb
  exact ⟨u,by rw [←t,←hu,List.take_append_drop]⟩

theorem reveal2 {w r : Word} {b c : Bool} (hl : r.length+1=i) (hw : i+1≤w.length)
    (h : ∀ j, 0<j → j<i → bit w j=bit r j) (hb : bit w i=bV b) (hc : bit w (i+1)=bV c) :
    ∃ t, w=r++b::c::t := by
  obtain ⟨u,hu⟩ := reveal hl (by omega) h hb
  obtain ⟨v,hv⟩ := expose (by omega) hw hc
  rw [hu,show i+1-1=r.length+1 by omega,List.drop_append] at hv
  exact ⟨v,by simpa [hu,List.drop_eq_nil_of_le (show r.length ≤ r.length+1 by omega)] using congrArg (fun x => r++b::x) hv⟩

theorem first_prefixes (hp : BParams A B C D) (m : Depth.Mixed α β A B C D w f k)
    (va : Valid α) (vb : Valid β) (he : TomNear α β (BShape A B C D)) :
    (k=B+C ∧ ∃ s t, w=preL C (B-1) ++ true::s ∧ f=preL C (B-1) ++ false::t) ∨
    (k+1=B+C ∧ 3≤B ∧ ∃ s t U V,
      w=preL C (B-2) ++ true::true::s ∧ f=preL C (B-2) ++ false::false::t ∧
      w.reverse=preR C (B-2) ++ false::false::U ∧ f.reverse=preR C (B-2) ++ true::false::V) := by
  have h := left_of hp m
  have hl := h.len
  have hf := h.cmp.fw
  have ha := hp.2.1
  have hb := hp.1
  rcases dichotomy hp m va vb he with hh|⟨hh,hB⟩
  · subst k
    have len : (preL C (B-1)).length+1=B+C := by simp [preL];omega
    obtain ⟨s,hs⟩ := reveal (b:=true) len (w:=w) (by omega)
      (fun i hi hj => ((left_bits hp m (by omega) hi hj).1).trans (preL_bit hi).symm) m.bit_w
    obtain ⟨t,ht⟩ := reveal (b:=false) len (w:=f) (by omega)
      (fun i hi hj => ((left_bits hp m (by omega) hi hj).2).trans (preL_bit hi).symm) m.bit_f
    exact Or.inl ⟨rfl,s,t,hs,ht⟩
  have len : (preL C (B-2)).length+1=k := by simp [preL];omega
  have len' : (preR C (B-2)).length+1=k := by simp [preR];omega
  have u := h.prev.2 (by rw [show B+C-1=k by omega];exact m.differs)
  rw [show B+C-1=k by omega] at u
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆⟩ := u
  obtain ⟨s,hs⟩ := reveal2 (b:=true) (c:=true) len (w:=w) (by omega)
    (fun i hi hj => ((left_bits hp m (by omega) hi hj).1).trans (preL_bit hi).symm)
      e₁ (by rw [hh];exact m.bit_w)
  obtain ⟨t,ht⟩ := reveal2 (b:=false) (c:=false) len (w:=f) (by omega)
    (fun i hi hj => ((left_bits hp m (by omega) hi hj).2).trans (preL_bit hi).symm)
      e₂ (by rw [hh];exact m.bit_f)
  obtain ⟨U,hU⟩ := reveal2 (b:=false) (c:=false) len' (w:=w.reverse) (by simp;omega)
    (fun i hi hj => ((right_bits hp m hh hi hj).1).trans (preR_bit hi (by omega)).symm)
      e₃ (by rw [hh];exact e₅)
  obtain ⟨V,hV⟩ := reveal2 (b:=true) (c:=false) len' (w:=f.reverse) (by simp;omega)
    (fun i hi hj => ((right_bits hp m hh hi hj).2).trans (preR_bit hi (by omega)).symm)
      e₄ (by rw [hh];exact e₆)
  exact Or.inr ⟨hh,hB,s,t,U,V,hs,ht,hU,hV⟩
end Tom41.Mixed
