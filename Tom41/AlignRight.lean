import Tom41.Align

/-!
# Alignment of the first word

English manuscript C3 and C7. Triangles whose three labels are less
than A have zero right-hand side. This forces the shorter run to start
at B+D+1, even when a different copy was chosen at A.
-/
namespace Tom41.Align
open Cut Tableaux Endpoints

namespace Scene
variable {w f : Word} {A B C D : Nat} (h : Scene w f A B C D)
include h

theorem shifted_bits (hw : Shifted w A B D C) :
    bit w.reverse (B+D) = 0 ∧ bit f (B+D) + bit f.reverse (B+D) = 1 := by
  obtain ⟨hb,ha,hc,hd⟩ := h.par
  have hc' := hw.2.1
  have wr : bit w.reverse (B+D) = 0 := by
    rw [h.wrev (y:=A+C) (by omega) (by omega) (by omega)]
    exact hw.2.2.2.2
  have e := h.E (x:=B+D) (by omega) (by omega)
  rw [h.Rzero,wr] at e
  unfold atPos at e
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left rfl,
    ite_eq_right (by omega)] at e
  exact ⟨wr,by omega⟩

/-- The triangle with first label B+D forces a gap on the side of f
opposite the cut at B+D. The exceptional partner B+D itself is allowed. -/
theorem gap (hw : Shifted w A B D C)
    {x y : Nat} (hx : C < x) (hy : C < y) (hs : x+y = A+C)
    (h₁ : x ≠ B+C) (h₂ : y ≠ B+C) :
    (bit f.reverse (B+D) = 1 → bit f x = 0) ∧
    (bit f (B+D) = 1 → bit f.reverse x = 0) := by
  obtain ⟨hb,ha,hc,hd⟩ := h.par
  have hl := hw.2.1
  obtain ⟨hw',hf'⟩ := h.shifted_bits hw
  have e := cube_small h (x:=B+D) (y:=x) (z:=y) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  by_cases ex : x = B+D
  · subst x; omega
  by_cases ey : y = B+D
  · subst y
    unfold tri T at e
    rw [h.Rzero,hw'] at e
    constructor
    · intro hh
      rw [hh,show bit f (B+D) = 0 by omega] at e
      simp at e
      omega
    · intro hh
      rw [hh,show bit f.reverse (B+D) = 0 by omega] at e
      simp at e
      omega
  have ox := ordinary_sum h (x:=x) (by unfold Ordinary; omega)
  have oy := ordinary_sum h (x:=y) (by unfold Ordinary; omega)
  rw [tri] at e
  conv at e => lhs; lhs; lhs; unfold T
  conv at e => lhs; rhs; unfold T
  rw [h.Rzero, hw'] at e
  constructor
  · intro hh
    rw [hh,show bit f (B+D) = 0 by omega] at e
    simp at e
    exact (force_zeros ox oy (by omega)).1
  · intro hh
    rw [hh,show bit f.reverse (B+D) = 0 by omega] at e
    simp at e
    exact (force_rev ox oy (by omega)).1

/-- If both reversed bits at q are zero, a second triangle forces the
opposite gap for w. The exceptional partner q itself is allowed. -/
theorem other_gap (hw : Shifted w A B D C)
    (hq : bit w.reverse (B+C) = 0)
    {x y : Nat} (hx : D < x) (hy : D < y) (hs : x+y = A+D)
    (h₁ : x ≠ B+D) (h₂ : y ≠ B+D) : bit w.reverse x = 0 := by
  obtain ⟨hb,ha,hc,hd⟩ := h.par
  have hl := hw.2.1
  obtain ⟨hwq,hfq,he⟩ := h.Q
  have hfq' := he.symm.trans hq
  have e := cube_small h (x:=B+C) (y:=x) (z:=y) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  by_cases ex : x = B+C
  · rwa [ex]
  by_cases ey : y = B+C
  · subst y
    simp [tri,T,hwq,hfq,hq,hfq'] at e
    omega
  have ox := ordinary_sum h (x:=x) (by unfold Ordinary; omega)
  have oy := ordinary_sum h (x:=y) (by unfold Ordinary; omega)
  rw [tri] at e
  conv at e => lhs; lhs; lhs; unfold T
  conv at e => lhs; rhs; unfold T
  rw [hwq,hfq,hq,hfq'] at e
  simp at e
  exact (force_neg_rev ox oy (by omega)).1

/-- Strictly nonstandard second runs cannot occur in both words. -/
theorem not_both (hw : Shifted w A B D C) (hf : Shifted f A B C D) : False := by
  obtain ⟨hb,ha,hc,hd⟩ := h.par
  have hl := hw.2.1
  have fr : bit f.reverse (B+D) = 1 := by
    rw [h.frev (y:=A+C) (by omega) (by omega) (by omega)]
    exact hf.2.2.1 _ (by omega) (by omega)
  have qzero : bit w.reverse (B+C) = 0 := by
    rw [h.Q.2.2,h.frev (y:=A+D) (by omega) (by omega) (by omega)]
    exact hf.2.2.2.2
  have forced (x : Nat) (h₁ : C < x) (h₂ : B ≤ x) (h₃ : x < B+C) :
      A+C-x = B+C := by
    apply Classical.byContradiction
    intro hn
    have e := (h.gap hw (x:=x) (y:=A+C-x) h₁ (by omega) (by omega) (by omega) hn).1 fr
    rw [h.rf₁.1 _ h₂ h₃] at e
    contradiction
  have e₁ := forced (B+C-1) (by omega) (by omega) (by omega)
  have ce : C = 1 := by
    by_cases he : C = 1
    · exact he
    have e₂ := forced (B+C-2) (by omega) (by omega) (by omega)
    omega
  have e₂ := h.other_gap hw qzero (x:=B+D+1) (y:=B-1) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  rw [h.wrev (y:=A) (by omega) (by omega) (by omega),
    hw.2.2.1 _ (by omega) (by omega)] at e₂
  contradiction



theorem zzero (hw : Shifted w A B D C) (hf : Standard f B C D)
    (z : bit w.reverse (B+C) = 0) : Standard w B D C := by
  obtain ⟨hb,ha,hc,hd⟩ := h.par
  have hl := hw.2.1
  have fr : bit f (B+D) = 1 := hf.2.1 _ (by omega) (by omega)
  have forced (i : Nat) (h₁ : 1 ≤ i) (h₂ : i ≤ C) (h₃ : B+D+i+1 ≤ A) :
      A-B-i = B+D := by
    apply Classical.byContradiction
    intro hn
    have e := h.other_gap hw z (x:=B+D+i) (y:=A-B-i) (by omega) (by omega)
      (by omega) (by omega) hn
    rw [h.wrev (y:=A+C-i) (by omega) (by omega) (by omega),
      hw.2.2.1 _ (by omega) (by omega)] at e
    contradiction
  have e₁ := forced 1 (by omega) (by omega) (by omega)
  have ce : C = 1 := by
    by_cases he : C = 1
    · exact he
    have e₂ := forced 2 (by omega) (by omega) (by omega)
    omega
  let e := B+D+1
  have ee : e = B+D+1 := rfl
  have we' : bit w.reverse e = 1 := by
    rw [h.wrev (y:=A) (by omega) (by omega) (by omega)]
    exact hw.2.2.1 _ (by omega) (by omega)
  have fe : bit f e = 1 := hf.2.1 _ (by omega) (by omega)
  have ob : Ordinary A B C D B := by unfold Ordinary; omega
  have oe : Ordinary A B C D e := by unfold Ordinary; omega
  have fb' := (h.gap hw (x:=B) (y:=A+C-B) (by omega) (by omega) (by omega)
    (by omega) (by omega)).2 fr
  have wb := h.rw₁.1 B (by omega) (by omega)
  have fb := h.rf₁.1 B (by omega) (by omega)
  have wb' : bit w.reverse B = 0 := by have := ordinary_sum h ob; omega
  have we : bit w e = 1 := by
    rcases bit_bool w e with he|he
    · have fe' : bit f.reverse e = 0 := by have := ordinary_sum h oe; omega
      have eq := cube_ordinary h oe ob oe (by omega)
      simp [tri,T,he,we',fe,fe',wb,wb',fb,fb'] at eq
    · exact he
  refine ⟨hw.1,?_,?_,?_⟩
  · intro x h₁ h₂
    rwa [show x=e by omega]
  · rw [show B+D+1-1 = B+D by omega,h.Rzero]
  · have fe₁ : bit f (e+1) = 0 := by
      rw [show e+1=B+C+1+D by omega]
      exact hf.2.2.2
    have fe₁' := (h.gap hw (x:=e+1) (y:=A+C-(e+1)) (by omega) (by omega) (by omega)
      (by omega) (by omega)).2 fr
    have := ordinary_sum h (x:=e+1) (by unfold Ordinary; omega)
    have := bit_bool w (e+1)
    have := bit_bool w.reverse (e+1)
    rw [show B+D+1+C=e+1 by omega]; omega

theorem zone (hw : Shifted w A B D C) (hf : Standard f B C D)
    (z : bit w.reverse (B+C) = 1) : False := by
  obtain ⟨hb,ha,hc,hd⟩ := h.par
  have hl := hw.2.1
  have fr : bit f (B+D) = 1 := hf.2.1 _ (by omega) (by omega)
  obtain ⟨wr',hh⟩ := h.shifted_bits hw
  have fr' : bit f.reverse (B+D) = 0 := by omega
  obtain ⟨wq,fq,z'⟩ := h.Q
  have fq' := z'.symm.trans z
  have eq := cube_small h (x:=B+C) (y:=B+D) (z:=A-B)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  simp [tri,T,wq,fq,z,fq',h.Rzero,wr',fr,fr'] at eq
  have ee : A-B = B+C := by
    have := h.E (x:=A-B) (by omega) (by omega)
    unfold atPos at this
    omega
  let x := B+D+1
  let y := B+C-1
  have ex : x = B+D+1 := rfl
  have ey : y = B+C-1 := rfl
  have wx' : bit w.reverse x = 1 := by
    rw [h.wrev (y:=A+C-1) (by omega) (by omega) (by omega)]
    exact hw.2.2.1 _ (by omega) (by omega)
  have fx : bit f x = 1 := hf.2.1 _ (by omega) (by omega)
  have wy := h.rw₁.1 y (by omega) (by omega)
  have fy := h.rf₁.1 y (by omega) (by omega)
  have fx' := (h.gap hw (x:=x) (y:=A+C-x) (by omega) (by omega)
    (by omega) (by omega) (by omega)).2 fr
  have fy' := (h.gap hw (x:=y) (y:=A+C-y) (by omega) (by omega)
    (by omega) (by omega) (by omega)).2 fr
  have wx : bit w x = 0 := by
    have := ordinary_sum h (x:=x) (by unfold Ordinary; omega)
    omega
  have wy' : bit w.reverse y = 0 := by
    have := ordinary_sum h (x:=y) (by unfold Ordinary; omega)
    omega
  have bad := cube_small h (x:=B+C) (y:=x) (z:=y)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  simp [tri,T,wq,fq,z,fq',wx,wx',fx,fx',wy,wy',fy,fy'] at bad

theorem standard_w (hw : Placed w A B D C) (hf : Placed f A B C D) : Standard w B D C := by
  rcases hw.2 with H|H
  · exact ⟨hw.1,H⟩
  have hs : Shifted w A B D C := ⟨hw.1,H⟩
  rcases hf.2 with H'|H'
  · have hf' : Standard f B C D := ⟨hf.1,H'⟩
    rcases bit_bool w.reverse (B+C) with z|z
    · exact h.zzero hs hf' z
    · exact (h.zone hs hf' z).elim
  exact (h.not_both hs ⟨hf.1,H'⟩).elim
end Scene

end Tom41.Align
