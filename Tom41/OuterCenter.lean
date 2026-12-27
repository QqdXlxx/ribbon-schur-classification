import Tom41.OuterCells

/-!
# Reflected additions and the two long intervals

Inside the central interval both forward bits agree with their
references. Any additional reflected cut there must be at E=A−B.
In particular the two marked positions cannot both acquire a cut.
-/
namespace Tom41.Outer
open Align Cut Endpoints
namespace Frame
variable (h : Frame)

theorem q_cell : Qcell (h.cell h.Q) := by
  have := h.arithmetic
  have := h.refs h.Q
  have hb := h.bits h.Q
  have hc := h.center (x:=h.Q) (by omega) (by omega)
  have he := h.data (x:=h.Q) (by omega) (by omega)
  unfold Bits at hb
  unfold Data at he
  unfold Qcell
  omega

theorem r_cell : Rcell (h.cell h.R) := by
  have := h.arithmetic
  have := h.refs h.R
  have hb := h.bits h.R
  have hc := h.center (x:=h.R) (by omega) (by omega)
  have he := h.data (x:=h.R) (by omega) (by omega)
  unfold Bits at hb
  unfold Data at he
  unfold Rcell
  omega

theorem early {x : Nat} (hx : x<h.Q) :
    Base (h.cell x) ∧ ((h.cell x).u=1 ↔ h.B≤x) := by
  have := h.arithmetic
  have := h.refs x
  have hb := h.bits x
  unfold Bits at hb
  unfold Base
  omega

theorem zero_back {x : Nat} (hx : x<h.A) :
    (h.cell x).p=0 ∧ (h.cell x).q=0 := by
  have := h.refs x
  have hb := h.bits x
  unfold Bits at hb
  omega

theorem before_R {x : Nat} (hx : x<h.R) :
    (Plain (h.cell x) ∨ Center (h.cell x)) ∧
    (h.cell x).u ≥ (h.cell x).v ∧ (h.cell x).p ≤ (h.cell x).q := by
  have := h.arithmetic
  refine ⟨?_,?_⟩
  · by_cases hb : x<h.B
    · exact Or.inl (h.plain (.inl hb))
    · exact Or.inr (h.center (by omega) (by omega))
  · have := h.refs x
    have hb := h.bits x
    unfold Bits at hb
    omega

theorem reversed_data {x : Nat} (hx : h.B≤x) (hy : x≤h.H) :
    (h.cell x).l - (h.cell x).p = (h.cell x).r - (h.cell x).q := by
  have := h.arithmetic
  have := h.center hx hy
  have ht := h.data (x:=x) (by omega) (by omega)
  unfold Data at ht
  omega

/-- If both orientations are central, all four bits agree. -/
theorem overlap {x : Nat} (hx : h.A≤x) (hy : x≤h.H) :
    (h.cell x).l=(h.cell x).p ∧ (h.cell x).r=(h.cell x).q := by
  have := h.arithmetic
  have he := h.center (x:=h.N-x) (by omega) (by omega)
  rw [←h.flip (by omega : 0<x) (by omega) (by omega)] at he
  exact he

theorem addition {x : Nat} (hx : h.B≤x) (hy : x≤h.H) (hA : x<h.A)
    (ha : (h.cell x).l=1 ∨ (h.cell x).r=1) : x=h.E := by
  have := h.arithmetic
  have hd := h.reversed_data hx hy
  have h0 := h.zero_back hA
  have h1 : (h.cell x).l=1 ∧ (h.cell x).r=1 ∧
      (h.cell x).p=0 ∧ (h.cell x).q=0 := by omega
  have hr := h.refs x
  have hb := h.bits x
  unfold Bits at hb
  by_cases he : x=h.R
  · have hu : (h.cell x).u=0 ∧ (h.cell x).v=1 := by omega
    have ht := center_negative (h.center hx hy) h1 hu
      (h.data (x:=x+x) (by omega) (by omega))
      (h.step (by omega) (by omega) rfl (by omega))
    have := h.refs (x+x)
    omega
  · have hu : ((h.cell x).u=1 ∧ (h.cell x).v=1) ∨
        ((h.cell x).u=1 ∧ (h.cell x).v=0) := by omega
    have ht := center_add (h.center hx hy) h1 hu h.q_cell
      (h.data (by omega) (by omega)) (h.data (x:=x+h.Q) (by omega) (by omega))
      (h.step (by omega) (by omega) rfl (by omega))
    have := h.refs (x+h.Q)
    omega

theorem shadow_clear {x : Nat} (hx : h.B≤x) (hy : x≤h.H) (hA : x<h.A)
    (hne : x≠h.E) : (h.cell x).l=0 ∧ (h.cell x).r=0 := by
  have hn : ¬((h.cell x).l=1 ∨ (h.cell x).r=1) := fun e => hne (h.addition hx hy hA e)
  have hb := h.bits x
  unfold Bits at hb
  omega

theorem marker {x : Nat} (hx : h.B≤x) (hy : x≤h.H) (hA : x<h.A)
    (hq : x≠h.Q) (hr : x≠h.R) (hc : (h.cell x).l=0) : Mark (h.cell x) := by
  have := h.arithmetic
  have := h.refs x
  have := h.center hx hy
  have := h.zero_back hA
  have := h.reversed_data hx hy
  unfold Mark Idle Base
  omega

theorem marked {x : Nat} (hx : h.B≤x) (hy : x≤h.H) (hA : x<h.A)
    (hq : x≠h.Q) (hr : x≠h.R) (he : x≠h.E) : Mark (h.cell x) :=
  h.marker hx hy hA hq hr (h.shadow_clear hx hy hA he).1

theorem q_low (hq : (h.cell h.Q).l=0) : h.Q<h.A := by
  have := h.arithmetic
  have := h.refs h.Q
  have ht := h.data (x:=h.Q) (by omega) (by omega)
  unfold Data at ht
  omega

theorem q_extra (hq : (h.cell h.Q).l=1) (he : h.C < h.E) : h.E=h.Q := by
  have := h.arithmetic
  exact (h.addition (x:=h.Q) (by omega) (by omega) (by omega) (.inl hq)).symm

theorem q_ref (he : h.E≤h.C) : (h.cell h.Q).l=1 ∧ (h.cell h.Q).p=1 := by
  have := h.arithmetic
  have := h.refs h.Q
  have ht := h.data (x:=h.Q) (by omega) (by omega)
  unfold Data Bits at ht
  omega

theorem minus_bound (hq : (h.cell h.Q).l=0)
    {x : Nat} (hx : 0<x) (ha : x<h.A) (hm : Minus (h.cell x)) :
    x≤h.D ∧ x≤h.E ∧ (h.C+x<h.E ∨ x=h.E) := by
  have := h.arithmetic
  have ht := step_minus hm h.q_cell hq (h.data (by omega) (by omega))
    (h.data (x:=x+h.Q) (by omega) (by omega)) (h.step hx (by omega) rfl (by omega))
  have := h.refs (x+h.Q)
  omega

theorem plus_bound (hr : (h.cell h.R).r=0)
    {x : Nat} (hx : 0<x) (ha : x<h.A) (hm : Plus (h.cell x)) :
    x≤h.C := by
  have := h.arithmetic
  have ht := step_plus hm h.r_cell hr (h.data (by omega) (by omega))
    (h.data (x:=x+h.R) (by omega) (by omega)) (h.step hx (by omega) rfl (by omega))
  have := h.refs (x+h.R)
  omega

/-- Two exterior points on the long side cannot be exchanged with their
reflections. One of Q and R has an empty reflected position. -/
theorem far {x : Nat} (hx : h.H < x) (ha : x < h.A) :
    (h.cell x).w=(h.cell x).f := by
  have := h.arithmetic
  have hp := h.plain (x:=x) (.inr ⟨hx,ha⟩)
  apply Classical.byContradiction
  intro hn
  have hs := h.swapped (by omega) (by omega) hp hn
  have hpair : ∃ y z, h.H<y ∧ y<h.A ∧ h.H<z ∧ z<h.A ∧
      Plus (h.cell y) ∧ Minus (h.cell z) := by
    have he := h.flip (x:=x) (y:=h.N-x) (by omega) (by omega) (by omega)
    rcases hs with hs|hs
    · refine ⟨x,h.N-x,hx,ha,by omega,by omega,hs,?_⟩
      rw [←he]
      simp only [Minus,Plain,Cell.flip]
      unfold Plus Plain at hs;omega
    · refine ⟨h.N-x,x,by omega,by omega,hx,ha,?_,hs⟩
      rw [←he]
      simp only [Plus,Plain,Cell.flip]
      unfold Minus Plain at hs;omega
  obtain ⟨y,z,hy,hy',hz,hz',hp,hm⟩ := hpair
  by_cases hh : h.Q=h.E
  · have h0 := h.shadow_clear (x:=h.R) (by omega) (by omega) (by omega) (by omega)
    have := h.plus_bound h0.2 (by omega) hy' hp
    omega
  · have h0 := h.shadow_clear (x:=h.Q) (by omega) (by omega) (by omega) hh
    have := h.minus_bound h0.1 (by omega) hz' hm
    omega

end Frame
end Tom41.Outer
