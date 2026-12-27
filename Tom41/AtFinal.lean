import Tom41.AtBlocks
import Tom41.AtThin
import Tom41.AtSplit

/-! A long zero run and the two horizontal boundary coefficients
determine the middle block.  The exceptional single-zero exchange is
settled by a signed interval test. -/
namespace Tom41.At
open Cut Depth Prefix Tom41.Mixed

theorem sizes {B v q a b l j r d g y z : Nat}
    (hB : 2≤B) (hq : 0<q) (_hv : 0<v) (hu : b≤y) (hr : r≤z)
    (hd : v+d≤z) (he : y+z+l+j=a+b+1)
    (hQ : q+g≤B-1+l)
    (hl : B-1+v=r+g ∨ B-1+v+r≤z)
    (hm : y=b → r=z) (opt : Options v q a l j r d) :
    y=b ∧ z+g=B-1+v ∧
    ((g=0 → (j=1 ∧ v=1 ∧ a=q+1 ∧ z=B ∧ q=B-1+l) ∨
              (j=0 ∧ z=a ∧ q=B ∧ l=1)) ∧
     (g=B-1 → z=v ∧ ((z=a ∧ q=1 ∧ l=1 ∧ j=0) ∨
            (z=1 ∧ 2≤a ∧ 1<l+j)))) := by
  rcases opt with e|⟨e₁,e₂,e|e⟩|⟨e₁,e₂,e₃,e₄,e₅,e|e⟩ <;> omega

variable {α β : List Nat} {w f s t : Word} {A B C D k : Nat}
set_option maxHeartbeats 1400000 in
theorem at_rows (hp : BParams A B C D) (m : Depth.Mixed α β A B C D w f k)
    (va : Valid α) (vb : Valid β) (hw : w.count true=f.count true)
    (hi : w.count true<B+C+D) (hj : D<w.count true)
    (hr : (decode w).Perm (decode f)) (hc : (decode (dual w)).Perm (decode (dual f)))
    (hk : k=B+C) (ew : w=preL C (B-1) ++ true::s) (ef : f=preL C (B-1) ++ false::t) :
    D=C+1 ∧ BRows α β A B C D := by
  obtain ⟨S,T,Q,es,et,h₁,h₂,hs,ht,hS,hT,hh,hq,hl,hj',opt⟩ := At.split hp m hw hi hj hk ew ef
  have h := left_of hp m
  have hB := hp.1
  have hC := hp.2.2.1
  have hD := hp.2.2.2
  have hA := hp.2.1
  have hQ : true∈Q := List.count_pos_iff.mp (by omega)
  have u := run_bound true S
  have hS' : true ∈ S := List.count_pos_iff.mp (by omega)
  have qeq : q w=runLength false Q := by rw [q,es,List.reverse_append,List.reverse_reverse,run_append hQ]
  let g := runLength false Q.reverse
  have hd := zero_ends hT
  have e := runs_piece es et hr hB (by omega) hT hQ (g:=g) rfl
  have mem := e.mem_iff.mpr (show B-1+runLength false T ∈
      (B-1+runLength false T)::runs (next false T++Z g) by simp)
  have bd := bound_run hS' ((List.mem_cons.mp mem).resolve_left (by omega))
  have ln := h.len
  rw [es] at ln
  simp only [preL,List.length_append,List.length_replicate,List.length_reverse] at ln
  have l₁ := word_total S
  have l₂ := word_total Q
  have r := run_bound false S.reverse
  rw [List.count_reverse] at r
  have qh := zero_ends hQ
  change runLength false Q + g ≤ Q.count false ∧ _ at qh
  have out := sizes hB m.q_pos ht (by omega : D-C≤S.count true) r
    (by omega) (by omega) (by omega) bd (fun hy => r_eq (by omega) (by omega)) opt
  obtain ⟨hy,hz,hg₀,hg⟩ := out
  have ep := starts_all (show S.count true ≤ runLength true S by omega)
  rw [hy] at ep
  rw [ep] at es
  have rr := r_eq (show S.count true ≤ runLength true S by omega) (by omega)
  have ht' : 0<runLength true T.reverse := by
    have hp' := ((run_pos_iff false S.reverse).mp
      (by have := List.count_pos_iff.mpr hS;omega)).2
    apply run_positive (by intro t;have := List.reverse_eq_nil_iff.mp t;subst T;contradiction)
    cases e : first T.reverse
    · exact False.elim (hh (hp'.trans e.symm))
    · rfl
  by_cases g0 : g=0
  · have qeq' := qh.2 (by rcases hg₀ g0 with e|e <;> omega)
    change Q=Z _ ++ O _ ++ Z g at qeq'
    rw [g0,show Z 0=[] by rfl,List.append_nil,←qeq] at qeq'
    rcases hg₀ g0 with ⟨j1,v1,eq,zB,ql⟩|⟨j0,za,qB,l1⟩
    · rw [zB] at es
      exact (thin hp m hw hi hj hc es et
        (by rw [qeq',show A-B-1=q w by omega,show Q.count true=C+1 by omega])
        (l:=Q.count false-(B-1)) (by omega) ht' v1).elim
    · rw [za] at es
      rw [qB,show Q.count true=C by omega] at qeq'
      exact finish hp m va vb hr hc hk es et (.inr (.inl ⟨qeq',ht'⟩))
  have gp := trailing es et hr hB (by omega) (by omega) ht' hQ (g:=g) rfl (by omega)
  obtain ⟨zv,l|l⟩ := hg gp
  · have qt := qh.2 (by omega)
    have tq := starts_all' (show T.count false ≤ runLength false T by omega)
    rw [←h₁,←h₂,hy,l.1] at tq
    rw [l.1] at es
    exact finish hp m va vb hr hc hk es et (.inl ⟨by
      change Q=Z _ ++ O _ ++ Z g at qt
      rw [qt,←qeq,l.2.1,gp,show Q.count true=C by omega],tq⟩)
  · have tq := starts_all' (show T.count false ≤ runLength false T by omega)
    rw [←h₁,←h₂,hy,l.1] at tq
    rw [l.1] at es
    rw [tq] at et
    exact (fourth hp m hk l.2.1 es et (by omega)).elim
end Tom41.At
