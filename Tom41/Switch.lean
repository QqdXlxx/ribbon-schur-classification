import Tom41.Mixed

/-! Propagation at a switch before the first nonzero paired coefficient. -/
namespace Tom41.Mixed
open Cut Tableaux Endpoints Depth
open Tableaux.HIndep hiding sign

variable {w f : Word} {A B C D s i j a b : Nat}
def Sw (w f : Word) (s : Nat) : Prop := bit w s ≠ bit f s

theorem after_p {z : Word} : bit z (p z+1) = 0 := by
  induction z with
  | nil => rfl
  | cons c z ih =>
    cases c
    · rfl
    · rw [show p (true::z) = p z+1 by simp [p,runLength],bit_cons _ _ (by omega),ih]

theorem bit_zero (z : Word) : bit z 0 = 0 := by simp [bit]

theorem step_rule {x y u v x' y' u' v' : Int}
    (ex : x=0 ∨ x=1) (ey : y=0 ∨ y=1) (eu : u=0 ∨ u=1) (ev : v=0 ∨ v=1)
    (_ex' : x'=0 ∨ x'=1) (ey' : y'=0 ∨ y'=1) (eu' : u'=0 ∨ u'=1) (ev' : v'=0 ∨ v'=1)
    (h : x+y=u+v) (e : x*(1-x')+y'*(1-y)=u*(1-u')+v'*(1-v)) :
    (x'+y'=u'+v' →
      (x≠u → x'=u' → x'=1 ∧ y'=0) ∧ (x=u → x'≠u' → x=0 ∧ y=1) ∧
      (x≠u → x'≠u' → x=x' ∧ u=u')) ∧
    (x'=1 → u'=0 → y'=v' →
      (x=u → x=0) ∧ (x≠u → x=1 ∧ u=0 ∧ y'=0)) := by
  rcases ex with e₁|e₁ <;> rcases ey with e₂|e₂ <;>
    rcases eu with e₃|e₃ <;> rcases ev with e₄|e₄ <;>
    simp only [e₁,e₂,e₃,e₄,Int.sub_self,Int.sub_zero,Int.one_mul,Int.zero_mul,
      Int.mul_one,Int.mul_zero] at e <;> omega

namespace Frame
variable (h : Frame w f A B C D)
include h
theorem pair (hi : 0<i) (hi' : i<B+C) :
    bit w i + bit w.reverse i = bit f i + bit f.reverse i := by
  have t := (h.cmp.first_change h.par).1 i hi hi'
  unfold SamePair at t;omega

theorem beyond (e : Sw w f s) : p w + 2 ≤ s := by
  unfold Sw at e
  have hp := h.ep
  by_cases g : s=0
  · simp [g,bit_zero] at e
  by_cases u : s ≤ p w
  · exact False.elim (e ((initial_bits (by omega) u).trans (initial_bits (by omega) (by omega)).symm))
  by_cases v : s=p w+1
  · rw [v,after_p,hp,after_p] at e;contradiction
  omega

theorem transitions (hi : 2 ≤ i) (hi' : i+1<B+C) :
    (Sw w f i → ¬Sw w f (i+1) → bit w (i+1)=1 ∧ bit w.reverse (i+1)=0) ∧
    (¬Sw w f i → Sw w f (i+1) → bit w i=0 ∧ bit w.reverse i=1) ∧
    (Sw w f i → Sw w f (i+1) → bit w i=bit w (i+1) ∧ bit f i=bit f (i+1)) := by
  obtain ⟨_,_,_,_⟩ := h.par
  have := h.len
  have t := (step_rule (bit_bool _ _) (bit_bool _ _) (bit_bool _ _) (bit_bool _ _)
    (bit_bool _ _) (bit_bool _ _) (bit_bool _ _) (bit_bool _ _)
    (h.pair (by omega : 0<i) (by omega)) (h.balance hi (by omega))).1
    (h.pair (by omega) hi')
  simpa [Sw] using t

end Frame

theorem W_tail {z : Word} (ha : a≤b) (h : ∀ j, a≤j → j<b → bit z j=1) :
    W z a b = bit z b := by
  rcases bit_bool z b with e|e
  · rw [W_zero ha (Nat.le_refl _) e,e]
  rw [e,W_seg ha]
  intro j hj hj'
  by_cases g : j=b
  · rwa [g]
  exact h _ hj (by omega)

theorem W_first {z : Word} (ha : a≤b) (h : ∀ j, a<j → j≤b → bit z j=1) :
    W z a b = bit z a := by
  rcases bit_bool z a with e|e
  · rw [W_zero (Nat.le_refl _) ha e,e]
  rw [e,W_seg ha]
  intro j hj hj'
  by_cases g : j=a
  · rwa [g]
  exact h _ (by omega) hj'

theorem W_add (z : Word) (h : a ≤ b) :
    W z a (b+1) = W z a b * bit z (b+1) := by
  rcases bit_bool z (b+1) with e|e
  · rw [W_zero (by omega) (Nat.le_refl _) e,e,Int.mul_zero]
  rw [e,Int.mul_one]
  have a₁ := W_bool z a b
  have a₂ := W_bool z a (b+1)
  have t : W z a b = 1 ↔ W z a (b+1) = 1 := by
    rw [W_seg h,W_seg (by omega)]
    constructor
    · intro q i hi hi'
      by_cases t : i = b+1
      · rwa [t]
      exact q _ hi (by omega)
    · intro q i hi hi'
      exact q _ hi (by omega)
  omega

theorem diff_zero (h : ∀ j, a ≤ j → j ≤ b → bit w j = bit f j) :
    diff w f a b = 0 := by rw [diff,W_congr h,Int.sub_self]

theorem diff_gap (hi : a≤i) (hj : i≤b) (hw : bit w i=0) (hf : bit f i=0) :
    diff w f a b = 0 := by rw [diff,W_zero hi hj hw,W_zero hi hj hf,Int.sub_self]

theorem tot_one_at {F : Nat → Int} {n i : Nat} (hi : i≤n)
    (h : ∀ j, j≤n → j≠i → F j=0) :
    total (List.range (n+1)) F = F i :=
  tot_at List.nodup_range (by simp;omega) (fun j hj => h _ (Nat.le_of_lt_succ (List.mem_range.mp hj)))

def Start (w f : Word) (s : Nat) := Sw w f s ∧ ¬Sw w f (s-1)

namespace Frame
variable (h : Frame w f A B C D)
include h

theorem pre (hs : s<B+C) (e : Start w f s) :
    bit w (s-1)=0 ∧ bit f (s-1)=0 ∧ bit w.reverse (s-1)=1 ∧ bit f.reverse (s-1)=1 := by
  have := h.beyond e.1
  have := h.pos
  have t := h.transitions (show 2≤s-1 by omega) (by omega)
  rw [show s-1+1=s by omega] at t
  have u := t.2.1 e.2 e.1
  have := h.pair (show 0<s-1 by omega) (by omega)
  have := e.2
  unfold Sw at *
  omega

theorem diag (hs : s<B+C) (e : Start w f s) (ha : 2≤a) (ha' : a≤s) (hap : s≤a+p w) :
    total (List.range (p w+1)) (L w f a s) = bit w s - bit f s := by
  obtain ⟨u,v,_,_⟩ := h.pre hs e
  rw [tot_one_at (show s-a ≤ p w by omega)]
  · rw [L,show a+(s-a) = s by omega,diff,W_one,W_one]
  intro j hj hj'
  unfold L
  by_cases g : a+j ≤ s
  · exact diff_gap (by omega) (by omega) u v
  exact diff_zero (by intro i hi hi';omega)

theorem run_before (hs : s<B+C) (e : Start w f s) (ha : a<s) (hap : s≤a+p w) :
    bit w.reverse a=1 ∧ bit f.reverse a=1 := by
  have sb := h.beyond e.1
  induction d : s-a using Nat.strongRecOn generalizing a with
  | ind d ih =>
    by_cases g : a+1=s
    · have u := (h.pre hs e).2.2
      rwa [show a=s-1 by omega]
    have one (j : Nat) (hj : a<j) (hj' : j<s) : bit w.reverse j=1 ∧ bit f.reverse j=1 :=
      ih (s-j) (by omega) (by omega) (by omega) rfl
    have r := one (a+1) (by omega) (by omega)
    have u := h.pair (show 0<a+1 by omega) (by omega)
    have t := (h.transitions (show 2≤a by omega) (by omega)).1
    have v := h.pair (show 0<a by omega) (by omega)
    have eq : bit w.reverse a=bit f.reverse a := by unfold Sw at t;omega
    rcases bit_bool w.reverse a with q|q
    · have he := h.early (show 2≤a by omega) (by omega) hs
      rw [net,h.diag hs e (by omega) (by omega) hap,tot_zero (f:=R' w f a s)] at he
      · have := e.1;unfold Sw at this;omega
      intro j _
      by_cases y : a ≤ s-j
      · exact diff_gap (Nat.le_refl _) y q (eq.symm.trans q)
      exact diff_zero (by intro i hi hi';omega)
    omega

theorem right_run (hs : s<B+C) (e : Start w f s) (ha : a≤s) (hap : s≤a+p w) :
    W w.reverse a s = bit w.reverse s ∧ W f.reverse a s = bit f.reverse s :=
  ⟨W_tail ha (fun _ _ hb => (h.run_before hs e hb (by omega)).1),
    W_tail ha (fun _ _ hb => (h.run_before hs e hb (by omega)).2)⟩

theorem isolated (hs : s+1<B+C) (e : Start w f s) : ¬Sw w f (s+1) := by
  intro e'
  have sb := h.beyond e.1
  have hp := h.pos
  let a := s-p w
  have ha : 2≤a := by unfold a;omega
  have hap : a+p w=s := by unfold a;omega
  have t := (h.transitions (by omega) hs).2.2 e.1 e'
  have u := h.pair (show 0<s by omega) (by omega)
  have v := h.pair (show 0<s+1 by omega) hs
  have bw := bit_bool w s
  have bf := bit_bool f s
  have cw := bit_bool w.reverse s
  have cf := bit_bool f.reverse s
  have ee := e.1
  unfold Sw at ee
  have r := h.right_run (by omega) e (show a≤s by omega) (by omega)
  obtain ⟨z,z',_,_⟩ := h.pre (by omega) e
  have hn := h.early ha (by omega) hs
  rw [net,tot_one_at (Nat.le_refl (p w)) (F:=L w f a (s+1)),tot_two hp (F:=R' w f a (s+1))] at hn
  · simp only [L,R',hap,diff,Nat.sub_zero,Nat.add_sub_cancel,
      W_add _ (show a≤s by omega),r.1,r.2,W_pair,←t.1,←t.2,
      show bit w.reverse (s+1) = bit w.reverse s by
        have := bit_bool w.reverse (s+1);have := bit_bool f.reverse (s+1);omega,
      show bit f.reverse (s+1) = bit f.reverse s by
        have := bit_bool w.reverse (s+1);have := bit_bool f.reverse (s+1);omega] at hn
    rcases bw with ew|ew <;> rcases bf with ef|ef <;>
      rcases cw with er|er <;> rcases cf with eg|eg <;>
      simp only [ew,ef,er,eg,Int.one_mul,Int.zero_mul] at hn <;> omega
  · intro i hi
    exact diff_zero (fun j hj hj' => by
      have := h.run_before (by omega) e (show j<s by omega) (by omega);omega)
  · intro i hi hi'
    exact diff_gap (by omega) (by omega) z z'

theorem start (hs : s<B+C) (e : Sw w f s) : Start w f s := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    have := h.beyond e
    refine ⟨e,fun g => ?_⟩
    have t := h.isolated (s:=s-1) (by omega) (ih (s-1) (by omega) (by omega) g)
    rw [show s-1+1=s by omega] at t; exact t e

theorem follow (hs : s+1<B+C) (e : Sw w f s) :
    bit w (s+1)=1 ∧ bit f (s+1)=1 ∧ bit w.reverse (s+1)=0 ∧ bit f.reverse (s+1)=0 := by
  have := h.beyond e
  have t := h.isolated hs (h.start (by omega) e)
  have u := (h.transitions (by omega) hs).1 e t
  have := h.pair (by omega) hs
  unfold Sw at t
  omega

theorem propagate (e : Sw w f s) (hi : s<i) (hi' : i<B+C) (hip : i≤s+p w) :
    bit w i=1 ∧ bit f i=1 := by
  have := h.beyond e
  obtain ⟨e₁,e₂,r₁,r₂⟩ := h.follow (by omega) e
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases ee : s+1=i
    · rw [←ee, e₁,e₂] <;> simp
    have common (j : Nat) (hj : s<j) (hj' : j<i) : bit w j=1 ∧ bit f j=1 :=
      ih j hj' hj (by omega) (by omega)
    have prev := common (i-1) (by omega) (by omega)
    have eq : ¬Sw w f i := by
      intro g
      have := h.pre hi' (h.start hi' g)
      omega
    unfold Sw at eq
    rcases bit_bool w i with c|c
    · have hn := h.early (show 2≤s by omega) (by omega) hi'
      rw [net,tot_zero (f:=L w f s i),
        tot_one_at (F:=R' w f s i) (show i-s≤p w by omega)] at hn
      · rw [R',show i-(i-s)=s by omega,diff,W_one,W_one] at hn
        have := h.pair (show 0<s by omega) (by omega)
        unfold Sw at e;omega
      · intro j _ hj
        by_cases g : s<i-j
        · exact diff_gap (by omega) (by omega) r₁ r₂
        exact diff_zero (by intro a ha ha';omega)
      · intro j _
        by_cases g : s+j ≤ i
        · exact diff_gap g (Nat.le_refl _) c (by omega : bit f i = 0)
        exact diff_zero (by intro a ha ha';omega)
    omega

theorem spaced (e : Sw w f s) (g : Sw w f i) (hi : s<i) (hi' : i<B+C) :
    s+p w+2 ≤ i := by
  have := h.pre hi' (h.start hi' g)
  have := h.follow (by omega : s+1<B+C) e
  by_cases t : s+1=i
  · rw [←t] at g; unfold Sw at g;omega
  by_cases t : i-1 ≤ s+p w
  · have := h.propagate e (show s<i-1 by omega) (by omega) t;omega
  omega

theorem no_right (hb : b<B+C) (e : ¬Sw w f b) (ha : 0<a) :
    diff w.reverse f.reverse a b = 0 := by
  induction b with
  | zero => exact diff_zero (by intro j hj hj';omega)
  | succ b ih =>
    by_cases g : Sw w f b
    · have t := h.follow hb g
      by_cases m : a≤b+1
      · exact diff_gap m (Nat.le_refl _) t.2.2.1 t.2.2.2
      exact diff_zero (by intro j hj hj';omega)
    have eq : bit w.reverse (b+1) = bit f.reverse (b+1) := by
      have := h.pair (by omega) hb;unfold Sw at e;omega
    by_cases hh : a≤b
    · have t := ih (by omega) g
      unfold diff at t ⊢
      rw [W_add _ hh,W_add _ hh,eq,show W w.reverse a b=W f.reverse a b by omega]
      omega
    exact diff_zero (by intro i hi hi';rwa [show i=b+1 by omega])
end Frame
end Tom41.Mixed
