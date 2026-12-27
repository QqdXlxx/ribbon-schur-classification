import Tom41.OuterCenter

/-!
# Ruling out a common left cut and limiting discrepancies

At Q a negative discrepancy points to a common right cut. When
E ≤ C, the corresponding T-diagonal then forces a strictly larger
negative discrepancy, which is impossible in the finite left interval.
-/
namespace Tom41.Outer
open Align Cut Endpoints
namespace Frame
variable (h : Frame)

theorem negative_partner (hq : (h.cell h.Q).l=1)
    {x : Nat} (hx : 0<x) (hb : x<h.B) (hm : Minus (h.cell x)) :
    h.C<x ∧ Right (h.cell (h.Q-x)) := by
  have := h.arithmetic
  have he := h.early (x:=h.Q-x) (by omega)
  have ht := split_minus hm h.q_cell hq he.1 (h.data (by omega) (by omega))
    (h.step hx (by omega) (by omega) (by omega))
  have hp := h.plain (x:=h.Q-x) (.inl (by omega))
  exact ⟨by omega,hp,ht.2.1,ht.2.2.1,ht.2.2.2.2,ht.2.2.2.1⟩

theorem negative_later (he : h.E≤h.C) {x : Nat} (hx : 0<x) (hb : x<h.B)
    (hm : Minus (h.cell x)) :
    ∃ k, x<k ∧ k<h.B ∧ Minus (h.cell k) := by
  have := h.arithmetic
  obtain ⟨hq,hq'⟩ := h.q_ref he
  obtain ⟨hc,hy⟩ := h.negative_partner hq hx hb hm
  let k := h.T-(h.Q-x)
  have ht := descend_right hy h.q_cell hq hq'
    (h.data (x:=k) (by unfold k;omega) (by unfold k;omega))
    (h.tri (by omega) (by unfold k;omega) (by omega) (by unfold k;omega))
  have hk : x<k ∧ k<h.R := by unfold k;omega
  have hbk : k<h.B := by have := h.refs k;omega
  have hs := h.swapped (by omega) (by omega) (h.plain (.inl hbk)) (by omega)
  exact ⟨k,hk.1,hbk,hs.resolve_left (by intro h;unfold Plus at h;omega)⟩

theorem no_negative (he : h.E≤h.C) {x : Nat} (hx : 0<x) (hb : x<h.B) :
    ¬Minus (h.cell x) := by
  suffices ∀ n x, h.B-x=n → 0<x → x<h.B → ¬ Minus (h.cell x) from this _ x rfl hx hb
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x en h0 h1 h2
    obtain ⟨k,hk,hk',hm⟩ := h.negative_later he h0 h1 h2
    exact ih (h.B-k) (by omega) k rfl (by omega) hk' hm

theorem no_left {x : Nat} (hx : 0<x) (hb : x<h.B) :
    ¬((h.cell x).w=1 ∧ (h.cell x).f=1) := by
  have := h.arithmetic
  rintro ⟨hw,hf⟩
  have he := (h.early (x:=h.Q-x) (by omega)).1
  obtain ⟨hl,hq,_⟩ := shared_left_q (h.plain (.inl hb)) hw hf h.q_cell he
    (h.data hx (by omega)) (h.data (by omega) (by omega)) (h.data (by omega) (by omega))
    (h.step hx (by omega) (by omega) (by omega))
  have hy := h.before_R (x:=h.R-x) (by omega)
  obtain ⟨hr,hu,hv,h0,h1⟩ := shared_left_r hl h.r_cell hy.1 hy.2
    (h.data (by omega) (by omega)) (h.data (by omega) (by omega))
    (h.step hx (by omega) (by omega) (by omega))
  have hb' : h.R-x<h.B := by have := h.refs (h.R-x);omega
  have he' : h.E≤h.C := by
    apply Nat.le_of_not_gt
    intro hc
    have := h.q_extra hq hc
    have := h.addition (x:=h.R) (by omega) (by omega) (by omega) (.inl hr)
    omega
  have hs := h.swapped (by omega) (by omega) (h.plain (.inl hb')) (by omega)
  exact h.no_negative he' (by omega) hb' (hs.resolve_left (by intro h;unfold Plus at h;omega))

theorem partners {x y k : Nat} (hx : 0<x) (hy : 0<y) (hB : y<h.B)
    (he : x+y=k) (hk : k<h.N) (hm : Mark (h.cell k)) (hs : Swap (h.cell x)) :
    (Plus (h.cell x) ∧ Minus (h.cell y)) ∨ (Minus (h.cell x) ∧ Plus (h.cell y)) :=
  reflect_swap hs (h.plain (.inl hB)) (h.no_left hy hB) (h.data hy (by omega))
    hm (h.step hx hy he hk)

theorem min_swap {x : Nat} (hx : 0<x) (hs : Swap (h.cell x)) : 2≤x := by
  have zero {w : Word} (he : first w = false) : bit w 1=0 := by
    cases w with
    | nil => rfl
    | cons b w =>
      change b = false at he
      subst b;rfl
  have hw : (h.cell 1).w=0 := zero h.scene.cmp.hw.1
  have hf : (h.cell 1).f=0 := zero h.scene.cmp.hf.1
  by_cases he : x=1
  · subst x;unfold Swap Plus Minus at hs;omega
  · omega

theorem no_shift {x y k : Nat} (hx : 0<x) (hy : 0<y) (he : x+y=k)
    (hk : k<h.N) (hs : Swap (h.cell x)) (hi : Idle (h.cell y))
    (hz : (h.cell y).w≤(h.cell y).l) (hm : Mark (h.cell k)) : False := by
  have := translate hs hi hm.1 (h.step hx hy he hk)
  have := hm.2
  omega

/-- The zero immediately to the left of the central block cannot be
translated onto an unchanged 1 with reflected bit 0. -/
theorem location {x : Nat} (hx : 0<x) (hs : Swap (h.cell x))
    (hd : x≤h.D) (he : x≤h.E) : x=h.C+1 ∨ h.B+x-1=h.E := by
  have := h.arithmetic
  have := h.min_swap hx hs
  have h0 : (h.cell (h.B-1)).w=0 := h.hw.1.2.1
  have h1 : (h.cell (h.B-1)).f=0 := h.hf.1.2.1
  have hi := h.idle (x:=h.B-1) (by omega) (by omega) (h.early (by omega)).1 (by omega)
  have h2 := h.bits (h.B-1)
  unfold Bits at h2
  apply Classical.byContradiction
  intro hn
  have hm := h.marked (x:=h.B+x-1) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  exact h.no_shift hx (by omega) (by omega) (by omega) hs hi (by omega) hm

theorem small_mark {x : Nat} (hx : 0<x) (hb : x<h.B) (hs : Swap (h.cell x))
    (hn : ∀ y, 0<y → y<h.B → ¬Minus (h.cell y)) :
    ¬Mark (h.cell h.B) := by
  have := h.arithmetic
  intro hm
  have hh := h.partners (y:=h.B-x) hx (by omega) (by omega) (by omega) (by omega) hm hs
  exact hh.elim (fun e => hn _ (by omega) (by omega) e.2) (fun e => hn _ hx hb e.1)

theorem short_gap (he : h.E≤h.C) {x : Nat} (hx : 0<x) (hb : x<h.B) :
    ¬Swap (h.cell x) := by
  have := h.arithmetic
  intro hs
  have := h.min_swap hx hs
  have hn : ∀ y, 0<y → y<h.B → ¬Minus (h.cell y) := fun _ => h.no_negative he
  have hm := h.small_mark hx hb hs hn
  have hh : h.B=h.E := Classical.byContradiction
    (fun hne => hm (h.marked (by omega) (by omega) (by omega) (by omega) (by omega) hne))
  have hm' := h.marked (x:=h.B+1) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have hp := h.partners (y:=h.B+1-x) hx (by omega) (by omega) (by omega) (by omega) hm' hs
  exact hp.elim (fun e => hn _ (by omega) (by omega) e.2) (fun e => hn _ hx hb e.1)

end Frame
end Tom41.Outer
