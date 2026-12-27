import Tom41.OuterShift

/-!
# Agreement outside the two aligned central runs

The cubic argument proves equality of the exterior blocks directly.
Together with the common-exterior implication of Lemma 11.1 it gives
Proposition 11.4 without the polynomial evaluation or the comparison
of adjacent row pairs in the intervening lemmas.

The notation here is Q = B+C, R = B+D, S = A+C, T = A+D and E = A−B.
By the quadratic identity, an exterior discrepancy exchanges two bits
between a position and its reflection. At a central position i with
an extra reflected cut, testing (i,Q,N−i−Q), or (R,R,N−2R) at i=R,
forces i=E. This is the restriction proved in `Frame.addition`.

A left discrepancy with w-bit 0 is called negative. For E ≤ C it
would give a common right cut at Q−x and then a larger negative
discrepancy at T−(Q−x). The same diagonal tests rule out common left
cuts for every E. Where the central bits are 1 on the left and 0 on
the right, reflection about that sum must pair opposite discrepancies.
Translation of the zero at B−1 restricts any discrepancy x ≤ min(D,E)
to the two positions x=C+1 and B+x−1=E. The final cases use the tests
at B and B+1. The two exterior positions of a reflected pair both
lying on the long side are treated separately in `Frame.far`.
-/
namespace Tom41.Outer
open Align Cut Endpoints
namespace Frame
variable (h : Frame)

theorem plus_split {x : Nat} (hx : 0<x) (hb : x<h.B) (hp : Plus (h.cell x)) :
    ((h.cell h.Q).l=0 → x≤h.C) ∧
    ((h.cell h.Q).l=1 → x≤h.C → (h.cell (h.Q-x)).r=1) := by
  have := h.arithmetic
  have he := h.early (x:=h.Q-x) (by omega)
  obtain ⟨h1,h2⟩ := split_plus hp h.q_cell he.1 (h.data (by omega) (by omega))
    (h.step hx (by omega) (by omega) (by omega))
  constructor
  · intro h;have := h1 h;omega
  · exact fun hh h0 => h2 hh (by omega)

theorem pair_at_B {x : Nat} (hx : 0<x) (hb : x<h.B) (hs : Swap (h.cell x))
    (hm : Mark (h.cell h.B)) :
    ∃ i j, 0<i ∧ 0<j ∧ i+j=h.B ∧ Plus (h.cell i) ∧ Minus (h.cell j) := by
  have := h.arithmetic
  rcases h.partners (y:=h.B-x) hx (by omega) (by omega) (by omega) (by omega) hm hs with
    ⟨hi,hj⟩ | ⟨hj,hi⟩
  · exact ⟨x,h.B-x,hx,by omega,by omega,hi,hj⟩
  · exact ⟨h.B-x,x,by omega,hx,by omega,hi,hj⟩

theorem extra_gap (he : h.C<h.E) (hq : (h.cell h.Q).l=1)
    {x : Nat} (hx : 0<x) (hb : x<h.B) : ¬Swap (h.cell x) := by
  have := h.arithmetic
  have := h.q_extra hq he
  intro hs
  have hm := h.marked (x:=h.B) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨i,j,hi,hj,hsum,hp,hn⟩ := h.pair_at_B hx hb hs hm
  have hi' : h.C < i := by
    apply Nat.lt_of_not_ge
    intro hc
    have h1 := (h.plus_split hi (by omega) hp).2 hq hc
    have h2 := h.shadow_clear (x:=h.Q-i) (by omega) (by omega) (by omega) (by omega)
    omega
  have hd : h.E ≤ h.D := by
    apply Nat.le_of_not_gt
    intro hd
    have hr := h.shadow_clear (x:=h.R) (by omega) (by omega) (by omega) (by omega)
    have := h.plus_bound hr.2 hi (by omega) hp
    omega
  have h1 := h.location hi (.inl hp) (by omega) (by omega)
  have h2 := h.location hj (.inr hn) (by omega) (by omega)
  have heq : i=j := by omega
  subst j
  unfold Plus at hp
  unfold Minus at hn
  omega

/-- A negative discrepancy and a doubly occupied early central bit
cannot have sum R when R has no added reflected bit. -/
theorem negative_end {x : Nat} (hx : 0<x) (hm : Minus (h.cell x))
    (hb : h.B≤h.E) (hq : h.E<h.Q) (he : (h.cell h.E).l=1)
    (hs : x+h.E=h.R) (hd : h.D<h.E) : False := by
  have := h.arithmetic
  have hr := h.shadow_clear (x:=h.R) (by omega) (by omega) (by omega) (by omega)
  have hy := h.early hq
  have hc := h.center hb (by omega)
  have hi := h.idle (x:=h.E) (by omega) (by omega) hy.1 (by unfold Base at hy;omega)
  have ht := split_minus_r hm h.r_cell hr.2 (h.data (by omega) (by omega))
    (by change (h.cell h.E).u=1;omega)
    (.inr ⟨hi,by omega,he⟩)
    (h.step hx (by omega) hs (by omega))
  omega

set_option maxHeartbeats 400000 in
theorem paired_gap (hq : (h.cell h.Q).l=0) (hm : Mark (h.cell h.B))
    {x : Nat} (hx : 0<x) (hb : x<h.B) : ¬ Swap (h.cell x) := by
  have := h.arithmetic
  have := h.q_low hq
  intro hs
  obtain ⟨i,j,hi,hj,hsum,hp,hn⟩ := h.pair_at_B hx hb hs hm
  have h2 := h.min_swap hi (.inl hp)
  have h3 := h.min_swap hj (.inr hn)
  have hi' := (h.plus_split hi (by omega) hp).1 hq
  have hiE := h.location hi (.inl hp) (by omega) (by omega)
  have hj' := h.minus_bound hq hj (by omega) hn
  have hjE := h.location hj (.inr hn) hj'.1 hj'.2.1
  have hne : i ≠ j := by
    intro e;subst j;unfold Plus at hp;unfold Minus at hn;omega
  have hno : ¬ Mark (h.cell (h.B+1)) := by
    intro hmark
    have hpair := h.partners (y:=j+1) hi (by omega) (by omega)
      (by omega) (by omega) hmark (.inl hp)
    have hneg := (hpair.resolve_right (by
      intro ht;have h1 := ht.1;unfold Plus at hp;unfold Minus at h1;omega)).2
    have hbound := h.minus_bound hq (x:=j+1) (by omega) (by omega) hneg
    have hloc := h.location (x:=j+1) (by omega) (.inr hneg) hbound.1 hbound.2.1
    omega
  have hi2 : i=2 := by
    apply Classical.byContradiction
    intro hn2
    exact hno (h.marked (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have hC : h.C=2 := by omega
  have hJ : j=3 := by omega
  have h5 : h.B=5 := by omega
  have h6 : h.E=6 := by omega
  have hd : h.D=4 := by
    have ht := step_plus_q hp h.q_cell hq (h.data (by omega) (by omega))
      (h.center (x:=i+h.Q) (by omega) (by omega)) (h.step hi (by omega) rfl (by omega))
    have hh := h.shadow_clear (x:=i+h.Q) (by omega) (by omega) (by omega) (by omega)
    have := h.refs (i+h.Q)
    omega
  have he : (h.cell h.E).l=1 := by
    have hbits := h.bits h.E
    unfold Bits at hbits
    apply Classical.byContradiction
    intro he
    rw [←show h.E=h.B+1 by omega] at hno
    exact hno (h.marker (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  exact h.negative_end hj hn (by omega) (by omega) he (by omega) (by omega)

end Frame
namespace Frame
variable (h : Frame)

theorem missing_mark (hq : (h.cell h.Q).l=0) (hm : ¬Mark (h.cell h.B))
    {x : Nat} (hx : 0<x) (hb : x<h.B) : ¬Swap (h.cell x) := by
  have := h.arithmetic
  have := h.q_low hq
  have he : h.B=h.E := Classical.byContradiction
    (fun hn => hm (h.marked (by omega) (by omega) (by omega) (by omega) (by omega) hn))
  have hpos : (h.cell h.B).l=1 := by
    have hh := h.bits h.B
    unfold Bits at hh
    exact Classical.byContradiction
      (fun hn => hm (h.marker (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
  have hp : ∀ i, 0<i → i<h.B → ¬Plus (h.cell i) := by
    intro i hi hi' hp
    have := h.min_swap hi (.inl hp)
    have := (h.plus_split hi hi' hp).1 hq
    have := h.location hi (.inl hp) (by omega) (by omega)
    omega
  intro hs
  have hn := hs.resolve_left (hp _ hx hb)
  have h2 := h.min_swap hx hs
  have hbound := h.minus_bound hq hx (by omega) hn
  have hloc := h.location hx hs hbound.1 hbound.2.1
  have hC : h.C=1 := by
    apply Classical.byContradiction
    intro hne
    have hmark := h.marked (x:=h.B+1) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    rcases h.partners (y:=h.B+1-x) hx (by omega) (by omega)
        (by omega) (by omega) hmark hs with hh|hh
    · exact hp _ hx hb hh.1
    · exact hp _ (by omega) (by omega) hh.2
  have hx' : x=2 := by omega
  have hd : h.D=2 := by
    apply Classical.byContradiction
    intro hne
    have hmark := h.marked (x:=h.B+x) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have hi := h.idle (x:=h.B) (by omega) (by omega) (h.early (by omega)).1
      (by have := h.center (x:=h.B) (by omega) (by omega)
          have hh := (h.early (x:=h.B) (by omega)).1
          unfold Base at hh;omega)
    have hh := h.bits h.B
    unfold Bits at hh
    exact h.no_shift hx (by omega) (by omega) (by omega) hs hi (by omega) hmark
  rw [he] at hpos
  exact h.negative_end hx hn (by omega) (by omega) hpos (by omega) (by omega)

theorem no_swap {x : Nat} (hx : 0<x) (hb : x<h.B) : ¬Swap (h.cell x) := by
  by_cases he : h.E≤h.C
  · exact h.short_gap he hx hb
  by_cases hq : (h.cell h.Q).l=0
  · by_cases hm : Mark (h.cell h.B)
    · exact h.paired_gap hq hm hx hb
    · exact h.missing_mark hq hm hx hb
  · have hh := h.bits h.Q
    unfold Bits at hh
    exact h.extra_gap (by omega) (by omega) hx hb

theorem left_equal {x : Nat} (hx : 0<x) (hb : x<h.B) :
    (h.cell x).w=(h.cell x).f := by
  have := h.arithmetic
  apply Classical.byContradiction
  exact fun hn => h.no_swap hx hb (h.swapped hx (by omega) (h.plain (.inl hb)) hn)

theorem right_equal {x : Nat} (hx : 0<x) (ha : x<h.A) :
    (h.cell x).l=(h.cell x).r := by
  have := h.arithmetic
  have h0 := h.zero_back ha
  by_cases hb : x<h.B
  · exact (h.idle hx (by omega) (h.early (by omega)).1 (h.left_equal hx hb)).2.2
  by_cases hh : x≤h.H
  · have := h.reversed_data (by omega) hh
    omega
  · have hp := h.plain (x:=x) (.inr ⟨by omega,ha⟩)
    have hbase : Base (h.cell x) := by unfold Plain at hp;unfold Base;omega
    exact (h.idle hx (by omega) hbase (h.far (by omega) ha)).2.2
end Frame

/-- The two aligned exterior blocks agree. This stronger conclusion uses
only the quadratic and cubic identities, before any end-row data. -/
theorem exterior_equal {A B C D : Nat} {w f : Word}
    (h : Scene w f A B C D) (hw : Standard w B D C) (hf : Standard f B C D) :
    (∀ x, 0<x → x<B → bit w x=bit f x) ∧
    (∀ x, 0<x → x<A → bit w.reverse x=bit f.reverse x) := by
  let F : Frame := ⟨A,B,C,D,w,f,h,hw,hf⟩
  exact ⟨fun x hx hb => F.left_equal (x:=x) hx hb,fun x hx ha => F.right_equal (x:=x) hx ha⟩

theorem bound {A B C D : Nat} {w f : Word}
    (h : Scene w f A B C D) (hw : Standard w B D C) (hf : Standard f B C D)
    (_he : Tableaux.Ends.Same (decode w) (decode f)) (_hl : w.count true = f.count true)
    (eq : (∀ x, 0<x → x<B → bit w x=bit f x) →
      (∀ x, 0<x → x<A → bit w.reverse x=bit f.reverse x) → w.count true ≤ C+D+1) :
    w.count true ≤ C+D+1 := by
  obtain ⟨l,r⟩ := exterior_equal h hw hf
  exact eq l r

end Tom41.Outer
