import Tom41.Switch

namespace Tom41.Mixed
open Cut Tableaux Endpoints Depth
open Tableaux.HIndep hiding sign

variable {w f : Word} {A B C D s i j a b : Nat}

structure Left (w f : Word) (A B C D : Nat) : Prop extends Frame w f A B C D where
  bw : bit w (B+C)=1
  bf : bit f (B+C)=0
  br : bit w.reverse (B+C) = bit f.reverse (B+C)

namespace Left
variable (h : Left w f A B C D)
include h

theorem bounds : p w + 2 ≤ B+C :=
  h.beyond (by unfold Sw;rw [h.bw,h.bf];decide)

theorem prev :
    (¬Sw w f (B+C-1) → bit w (B+C-1)=0 ∧ bit f (B+C-1)=0) ∧
    (Sw w f (B+C-1) → bit w (B+C-1)=1 ∧ bit f (B+C-1)=0 ∧
       bit w.reverse (B+C-1)=0 ∧ bit f.reverse (B+C-1)=1 ∧
       bit w.reverse (B+C)=0 ∧ bit f.reverse (B+C)=0) := by
  obtain ⟨_,_,_,_⟩ := h.par
  have := h.len
  have ep := h.pair (show 0<B+C-1 by omega) (by omega)
  have t := (step_rule (bit_bool _ _) (bit_bool _ _) (bit_bool _ _) (bit_bool _ _)
    (bit_bool _ _) (bit_bool _ _) (bit_bool _ _) (bit_bool _ _) ep
    (h.balance (by omega) (by omega))).2
  rw [show B+C-1+1=B+C by omega] at t
  have v := t h.bw h.bf h.br
  have := h.br
  have := bit_bool w.reverse (B+C-1)
  have := bit_bool f.reverse (B+C-1)
  unfold Sw;omega

theorem clear (hi : i<B+C-1) (hl : B+C ≤ i+p w) : ¬Sw w f i := by
  intro e
  by_cases t : Sw w f (B+C-1)
  · have := h.spaced e t hi (by omega);omega
  have := h.propagate e hi (by omega) (by omega)
  have := h.prev.1 t;omega

theorem right_zero (ha : 2≤a) : R' w f a (B+C) 0=0 := by
  rw [R',Nat.sub_zero]
  by_cases t : Sw w f (B+C-1)
  · obtain ⟨_,_,_,_,u,v⟩ := h.prev.2 t
    by_cases ht : a≤B+C
    · exact diff_gap ht (Nat.le_refl _) u v
    exact diff_zero (by intro i hi hi';omega)
  have hb := h.bounds
  by_cases ht : a≤B+C-1
  · have q := h.no_right (by omega) t (by omega : 0<a)
    unfold diff at q ⊢
    have u := W_add w.reverse ht
    have v := W_add f.reverse ht
    rw [show B+C-1+1=B+C by omega] at u v
    rw [u,v,h.br,show W w.reverse a (B+C-1) = W f.reverse a (B+C-1) by omega]
    omega
  exact diff_zero (by intro i hi hi';rw [show i=B+C by omega,h.br])

theorem right (ha : 2≤a) (ha' : a≤B+C-1) (hp : B+C-1≤a+p w) :
    total (List.range (p w+1)) (R' w f a (B+C)) = -bit w (B+C-1) := by
  have hb := h.bounds
  rw [tot_one_at (F:=R' w f a (B+C)) h.pos]
  · unfold R'
    by_cases t : Sw w f (B+C-1)
    · have e := h.start (by omega) t
      obtain ⟨u,v⟩ := h.right_run (by omega) e ha' hp
      obtain ⟨e₁,_,e₂,e₃,_⟩ := h.prev.2 t
      rw [diff,u,v,e₁,e₂,e₃];decide
    rw [h.no_right (by omega) t (by omega), (h.prev.1 t).1];decide
  · intro i hi hi'
    by_cases g : i=0
    · rw [g,h.right_zero ha]
    exact h.no_right (by omega) (h.clear (by omega) (by omega)) (by omega)

theorem shape_left (j : Nat) :
    diff w f j (B+C) = (if j=B+C then 1 else 0) +
      (if j=B+C-1 then bit w (B+C-1) else 0) := by
  have := h.bounds
  by_cases hj : j=B+C
  · subst j
    rw [diff,W_one,W_one,h.bw,h.bf]
    simp [show B+C≠B+C-1 by omega]
  by_cases gj : j=B+C-1
  · subst j
    have h₁ := W_pair w (B+C-1)
    have h₂ := W_pair f (B+C-1)
    rw [show B+C-1+1=B+C by omega] at h₁ h₂
    simp [diff,h₁,h₂,h.bw,h.bf,hj]
  simp only [hj,gj,ite_false,Int.add_zero]
  by_cases jj : j≤B+C
  · rw [diff,W_zero jj (Nat.le_refl _) h.bf,Int.sub_zero]
    by_cases t : Sw w f (B+C-1)
    · exact W_zero (by omega) (by omega) (h.pre (by omega) (h.start (by omega) t)).1
    exact W_zero (by omega) (by omega) (h.prev.1 t).1
  exact diff_zero (by intro i hi hi';omega)

theorem coefficient (ha : 2≤a) (ha' : a≤B+C-1) (hp : B+C-1≤a+p w) :
    B ≤ a ↔ B+C ≤ a+p w := by
  have := h.bounds
  have e := h.final_eq ha (by omega : a≤B+C)
  rw [net,h.right ha ha' hp] at e
  have u : L w f a (B+C) = fun i =>
      (if i=B+C-a then 1 else 0) + (if i=B+C-1-a then bit w (B+C-1) else 0) := by
    funext i
    rw [L,h.shape_left]
    simp only [show a+i=B+C ↔ i=B+C-a by omega,show a+i=B+C-1 ↔ i=B+C-1-a by omega]
  rw [u,tot_add,tot_single,tot_single] at e
  split at e <;> split at e <;> split at e <;> omega

theorem p_eq : p w=C := by
  have := h.bounds
  have := h.pos
  have := h.par.1
  have := h.coefficient (show 2≤B+C-p w by omega) (by omega) (by omega)
  by_cases t : C≤p w
  · omega
  have := h.coefficient (show 2≤B+C-p w-1 by omega) (by omega) (by omega)
  omega

end Left

theorem dualrev {z : Word} {i : Nat} (hi : 0<i) (hj : i≤z.length) :
    bit (dual z).reverse i = 1-bit z i := by
  have he : (dual z).reverse = dual z.reverse := by simp [dual,List.map_reverse]
  rw [he,dual_bit hi (by simpa),List.reverse_reverse]

theorem left_of {α β : Row} {k : Nat} (hp : BParams A B C D)
    (m : Depth.Mixed α β A B C D w f k) : Left w f A B C D :=
  ⟨⟨hp,m.comparison,m.leftEnds,m.rightEnds,m.p_eq,m.p_pos⟩,m.bit_w,m.bit_f,m.bit_rev⟩

theorem transform {α β : Row} {k : Nat} (hp : BParams A B C D)
    (m : Depth.Mixed α β A B C D w f k) (va : Valid α) (vb : Valid β)
    (he : TomNear α β (BShape A B C D)) :
    Frame (dual f) (dual w) (D+1) (C+1) (B-1) (A-1) := by
  have t := (omegaB hp va vb).mp he
  rw [conjugate_B hp] at t
  obtain ⟨u,v,ho,cmp⟩ := Depth.reference_comparison t hp.dual
    (transpose_valid _).2 (transpose_valid _).2
  have hg : (u=dual f ∧ v=dual w) ∨ (u=dual w ∧ v=dual f) := by
    unfold Ordered at ho
    simp only [word_transpose] at ho
    have := m.order
    unfold Ordered at this
    grind
  refine ⟨hp.dual,?_,dual_mixed m.rightEnds,dual_mixed m.leftEnds,?_,?_⟩
  · rcases hg with ⟨rfl',rfl''⟩|⟨hu,hv⟩
    · rwa [rfl',rfl''] at cmp
    have e := (cmp.first_change hp.dual).2
    have hl := (left_of hp m).len
    have hf := m.comparison.fw
    obtain ⟨_,_,_,_⟩ := hp
    rw [hu,hv,show C+1+(B-1)=B+C by omega,
      dualrev (by omega) (by omega),dualrev (by omega) (by omega),m.bit_w,m.bit_f] at e
    omega
  · rw [(dual_runs _).1,(dual_runs _).1,m.q_eq]
  · rw [(dual_runs _).1,←m.q_eq];exact m.q_pos

namespace Left
variable (h : Left w f A B C D)
include h

theorem switched (hi : 0<i) (hi' : i<B+C) (e : Sw w f i) : Sw (dual f) (dual w) i := by
  have := h.cmp.fw
  have := h.len
  have := h.pair hi hi'
  unfold Sw at *
  rw [dual_bit hi (by omega),dual_bit hi (by omega)]
  omega

theorem no_last (g : Frame (dual f) (dual w) (D+1) (C+1) (B-1) (A-1))
    (e : Sw w f s) (hs : s < B+C-1) (hlast : ∀ i, s<i → i<B+C-1 → ¬Sw w f i) :
    False := by
  have sp := h.beyond e
  have hp := h.p_eq
  have hw := h.len
  have hf := h.cmp.fw
  have hh := g.final_eq (show 2≤s+1 by omega)
    (by have := h.par.1;omega)
  have hB := h.par.1
  have hA := h.par.2.1
  rw [show C+1+(B-1)=B+C by omega,net,tot_zero (f:=R' (dual f) (dual w) (s+1) (B+C)),
     tot_zero (f:=L (dual f) (dual w) (s+1) (B+C))] at hh
  · split at hh <;> omega
  · intro t ht
    have ht' := List.mem_range.mp ht
    unfold L
    by_cases u : Sw w f (B+C-1)
    · have r := g.spaced (h.switched (by omega) (by omega) e)
        (h.switched (by omega) (by omega) u) hs (by omega)
      have a := h.pre (by omega) (h.start (by omega) u)
      exact diff_gap (i:=B+C-1-1) (by omega) (by omega)
        (by rw [dual_bit (by omega) (by omega),a.2.2.2];decide)
        (by rw [dual_bit (by omega) (by omega),a.2.2.1];decide)
    apply diff_zero
    intro i hi hi'
    rw [dual_bit (by omega) (by omega),dual_bit (by omega) (by omega)]
    by_cases v : i=B+C
    · rw [v,h.br]
    have := h.pair (by omega : 0<i) (by omega)
    have v' : ¬Sw w f i := by
      by_cases l : i=B+C-1
      · rwa [l]
      exact hlast _ (by omega) (by omega)
    unfold Sw at v';omega
  · intro t _
    have a := h.follow (show s+1<B+C by omega) e
    by_cases hs' : s+1≤B+C-t
    · exact diff_gap (Nat.le_refl _) hs'
        (by rw [dualrev (by omega) (by omega),a.2.1];decide)
        (by rw [dualrev (by omega) (by omega),a.1];decide)
    exact diff_zero (by intro i hi hi';omega)

theorem no_early (g : Frame (dual f) (dual w) (D+1) (C+1) (B-1) (A-1))
    (hs : s<B+C-1) : ¬Sw w f s := by
  induction d : B+C-1-s using Nat.strongRecOn generalizing s with
  | ind d ih =>
    intro e
    apply h.no_last g e hs
    intro i hi hi'
    exact ih (B+C-1-i) (by omega) hi' rfl
end Left

theorem dichotomy {α β : Row} {k : Nat} (hp : BParams A B C D)
    (m : Depth.Mixed α β A B C D w f k) (va : Valid α) (vb : Valid β)
    (he : TomNear α β (BShape A B C D)) :
    k = B+C ∨ (k+1=B+C ∧ 3≤B) := by
  have h := left_of hp m
  have u := h.no_early (transform hp m va vb he) (s:=k)
  have := m.bound
  have := h.beyond (s:=k) m.differs
  have := h.p_eq
  have := m.differs
  unfold Sw at u
  omega
end Tom41.Mixed
