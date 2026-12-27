import Tom41.First
import Tom41.PrefixThree

/-!
# Axes at the first discrepancy B+C

Evaluate the prefix product on each coordinate axis, keeping the other
variable equal to one. The distinct heads at the far discrepancy make
the residual factor nonzero at zero, so its extracted monomial can
only have nonnegative exponents.
-/
namespace Tom41.At
open Cut Depth Mixed Prefix

theorem pow_bound {F : Int → Int} {a b : Int} {i j : Nat}
    (hf : Jet F a b) (ha : a ≠ 0)
    (hd : ∀ t : Int, t ≠ 0 → ∃ u, t^j * F t = t^i * u) : i ≤ j := by
  by_cases h : i≤j
  · exact h
  let t : Int := (a.natAbs+1 : Nat)
  have ht : t≠0 := by unfold t;omega
  obtain ⟨u,hu⟩ := hd t ht
  have H : F t = t*(t^(i-j-1)*u) := by
    apply Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero ht (m:=j))
    rw [hu,←Int.mul_assoc,←Int.mul_assoc,←Int.pow_succ,←Int.pow_add,
      show j+1+(i-j-1)=i by omega]
  obtain ⟨r,hr⟩ := hf t
  have E : t ∣ a := ⟨t^(i-j-1)*u - b - t*r,by grind⟩
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natAbs_dvd_natAbs.mpr E)
  unfold t at this
  omega

theorem first_neq_run {U V : Word} (hu : U≠[]) (hv : V≠[])
    (e : first U ≠ first V) (b : Bool) : runLength b V ≠ runLength b U := by
  by_cases x : first U=b
  · have := run_positive hu x
    have := run_empty (b:=b) (w:=V) (by grind)
    omega
  have y : first V=b := by cases b <;> cases hu' : first U <;> cases hv' : first V <;> grind
  have := run_positive hv y
  have := run_empty x
  omega

theorem run_append {s t : Word} {b : Bool} (h : (!b) ∈ s) :
    runLength b (s++t) = runLength b s := by
  conv => lhs; rw [run_spec h, List.append_assoc,List.cons_append]
  exact run_fixed _ _ _

theorem first_append {s : Word} (t : Word) (h : s≠[]) :
    first (s++t)=first s := by cases s <;> simp_all [Cut.first]


theorem bounds {w f s t Q U V : Word} {A B C D I J : Nat}
    (h : Tom41.Mixed.Frame w f A B C D) (hw : w.count true=f.count true)
    (hi : I+w.count true=B+C+D) (hj : J+D=w.count true)
    (ew : w=preL C (B-1) ++ s) (ef : f=preL C (B-1) ++ t)
    (eu : w.reverse=Q++U) (ev : f.reverse=Q++V)
    (hu : U≠[]) (hv : V≠[]) (e : first U ≠ first V) :
    B-1≤Q.count false ∧ C≤Q.count true := by
  have g := unscaled h hw hi hj ew ef eu ev
  have hp : (preL C (B-1)).count false=B-1 := by simp [preL,List.count_replicate]
  have hq : (preL C (B-1)).count true=C := by simp [preL,List.count_replicate]
  simp only [hp,hq] at g
  constructor
  · obtain ⟨_,ju⟩ := jet_x 1 U
    obtain ⟨_,jv⟩ := jet_x 1 V
    obtain ⟨_,jf⟩ := jet_x 1 f
    apply pow_bound ((jv.sub ju).mul jf)
    · have := first_neq_run hu hv e true
      rw [p_y,p_y,p_y,geom_one,geom_one,geom_one]
      apply Int.mul_ne_zero <;> omega
    intro x _
    refine ⟨(P x 1 1 s-P x 1 1 t)*P x 1 1 w.reverse -
      (1-x)*geometric x (A-B)*geometric 1 (D-C)*(1-x^(A-B+2*I)),?_⟩
    have eq := g x 1
    simp only [Int.one_pow,Int.mul_one] at eq
    grind (splits := 0) only
  · obtain ⟨_,ju⟩ := jet_y 1 U
    obtain ⟨_,jv⟩ := jet_y 1 V
    obtain ⟨_,jf⟩ := jet_y 1 f
    apply pow_bound ((jv.sub ju).mul jf)
    · have := first_neq_run hu hv e false
      rw [p_x,p_x,p_x,geom_one,geom_one,geom_one]
      apply Int.mul_ne_zero <;> omega
    intro y _
    refine ⟨(P 1 y 1 s-P 1 y 1 t)*P 1 y 1 w.reverse -
      (y-1)*geometric 1 (A-B)*geometric y (D-C)*(1-y^(D-C+2*J)),?_⟩
    have eq := g 1 y
    simp only [Int.one_pow,Int.mul_one,Int.one_mul] at eq
    grind (splits := 0) only


theorem axis {w f S T Q : Word} {A B C D : Nat} (h : Tom41.Mixed.Frame w f A B C D)
    (hw : w.count true=f.count true) (hi : w.count true<B+C+D) (hj : D<w.count true)
    (ew : w=preL C (B-1) ++ S ++ Q.reverse)
    (ef : f=preL C (B-1) ++ T ++ Q.reverse)
    (hs : 0<runLength true S) (ht : 0<runLength false T)
    (hS : false ∈ S) (hT : true ∈ T) (endne : first S.reverse≠first T.reverse) :
    B-1≤Q.count false ∧ C≤Q.count true ∧ ∀ x : Int, x≠0 →
    geometric x (runLength false T)*geometric x (q w+1) = geometric x (A-B) +
      x^(Q.count false-(B-1))*(if Q.count true=C then 1 else 0)*
      (geometric x (runLength false S.reverse)-geometric x (runLength false T.reverse)) := by
  let U := S.reverse ++ (preL C (B-1)).reverse
  let V := T.reverse ++ (preL C (B-1)).reverse
  let I := B+C+D-w.count true
  let J := w.count true-D
  have hi' : I+w.count true=B+C+D := by unfold I;omega
  have hj' : J+D=w.count true := by unfold J;omega
  have eu : w.reverse = Q++U := by simp [U,ew]
  have ev : f.reverse = Q++V := by simp [V,ef]
  have sn : S.reverse≠[] := by simp;intro H;rw [H] at hS;contradiction
  have tn : T.reverse≠[] := by simp;intro H;rw [H] at hT;contradiction
  have hu : U≠[] := fun e => sn (List.append_eq_nil_iff.mp e).1
  have hv : V≠[] := fun e => tn (List.append_eq_nil_iff.mp e).1
  have ene : first U≠first V := by rwa [show first U=first S.reverse from first_append _ sn,
    show first V=first T.reverse from first_append _ tn]
  rw [List.append_assoc] at ew ef
  obtain ⟨hz,ho⟩ := bounds h hw hi' hj' ew ef eu ev hu hv ene
  refine ⟨hz,ho,?_⟩
  have hp : (preL C (B-1)).count false=B-1 := by simp [preL,List.count_replicate]
  have hq : (preL C (B-1)).count true=C := by simp [preL,List.count_replicate]
  have hpath := Prefix.path h hw hi' hj' ew ef eu ev
    (c:=0) (l:=Q.count false-(B-1)) (j:=Q.count true-C)
    (by omega) hq (by omega) (by omega)
  have hd := h.par.2.2.2
  have hpf : 0<p f := h.ep ▸ h.pos
  have tS : true∈S := List.count_pos_iff.mp (Nat.lt_of_lt_of_le hs (run_bound _ _))
  have eS : runLength true (S++Q.reverse)=runLength true S := run_append hS
  have eT : runLength false (T++Q.reverse)=runLength false T := run_append hT
  have eU : runLength false U=runLength false S.reverse :=
    run_append (by simpa using tS)
  have eV : runLength false V=runLength false T.reverse :=
    run_append (by simpa using hT)
  intro x hx
  have hx' := axis_x hpath (by rw [eS];exact hs) (by rw [eT];exact ht)
    hpf (by omega) (by omega) x hx
  simpa only [eT,eU,eV,Int.pow_zero,Int.one_mul,show Q.count true-C=0 ↔ Q.count true=C by omega] using hx'

end Tom41.At
