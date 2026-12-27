import Tom41.AtFamily

/-! # The remaining single-zero case in M8

The common right prefix ends in at least two ones. We compare the
coefficient of y in the path identity at x=1. A zero run of length
B on the right would force B−1 to be a multiple of A−B, even though
0 < B−1 < A−B.
-/
namespace Tom41.At
open Cut Depth Prefix Tableaux
open Tom41.Mixed (Frame preL)

private theorem thin_long {A B C D : Nat} {w f Q T : Word}
    (hp : BParams A B C D) (hc : (decode (dual w)).Perm (decode (dual f)))
    (ew : w=preL C (B-1) ++ (O (D-C) ++ Z B) ++ Q.reverse)
    (ef : f=preL C (B-1) ++ T ++ Q.reverse)
    (hq : Q=Z (A-B-1) ++ O (C+1))
    (ht : 0<runLength true T.reverse) (hv : runLength false T = 1) :
    C+1<D-C := by
  obtain ⟨hB,hA,hC,hD⟩ := hp
  have ed : dual w = Prefix.three (A-B-1) (C+1) B (D-C) (B-1) C := by
    rw [ew,hq]
    simp [Prefix.three,preL,dual,O,Z,List.append_assoc]
  have ev : f.reverse=Z (A-B-1) ++ O (C+1) ++ T.reverse ++ (preL C (B-1)).reverse := by
    rw [ef,hq];simp only [List.reverse_append,List.reverse_reverse,List.append_assoc]
  have hz : false ∈ T := List.count_pos_iff.mp (by have := run_bound false T;omega)
  have ex := run_spec (w:=T.reverse) (b:=true) (by simpa)
  have ev' : f.reverse=Z (A-B-1) ++ O (C+1+runLength true T.reverse) ++
      false::(next true T.reverse ++ (preL C (B-1)).reverse) := by
    rw [ev,List.append_assoc (Z (A-B-1) ++ O (C+1))]
    rw [show O (C+1+runLength true T.reverse)=O (C+1) ++ O (runLength true T.reverse) from
        List.replicate_append_replicate.symm,←List.append_assoc (Z (A-B-1)),
        List.append_assoc (Z (A-B-1) ++ O (C+1))]
    have he := congrArg (· ++ (preL C (B-1)).reverse) ex
    rw [List.append_assoc,List.cons_append] at he
    exact congrArg ((Z (A-B-1) ++ O (C+1)) ++ ·) he
  have hs : C+1+runLength true T.reverse ∈ runs (dual f) := by
    rw [dual,ev']
    simp only [List.map_append,O,Z,List.map_replicate,Bool.not_false,Bool.not_true,List.map_cons]
    rw [runs_split,runs_pre,runs_z (by omega)]
    simp
  rw [←(runs_perm hc).mem_iff,ed,
    runs_three (A-B-1) (by omega) (by omega) (by omega) (by omega) hC] at hs
  simp at hs
  omega

private theorem thin_jet {w f s t U V : Word} {a b l X Y B : Nat}
    (h : Path w f s t U V a b 0 l 1 X Y)
    (ha : B ≤ a) (hB : 2 ≤ B) (hb : 2 ≤ b) (hY : 2 ≤ Y)
    (hs : 2 ≤ runLength true s) (ht : true ∈ t)
    (hv : runLength false t=1)
    (hu : runLength false U=B) (hV : runLength false V=0)
    (hf : runLength false f=0)
    (jw : Jet (fun y => P 1 y 1 w.reverse) (a : Int) 1) : False := by
  have js := row_jet 1 hs ht
  obtain ⟨_,jf⟩ := jet_y 1 f
  obtain ⟨_,ju⟩ := jet_y 1 U
  obtain ⟨_,jv⟩ := jet_y 1 V
  have he (y : Int) (hy : y≠0) := h 1 y (by decide) hy
  simp only [Int.one_pow,Int.pow_one,Int.one_mul,Int.mul_one,geom_one] at he
  have hh := ((js.mul jw).sub ((Jet.var.mul (jv.sub ju)).mul jf)).eq
    ((((Jet.var.sub (.const 1)).mul (.const a)).mul (.geom (k:=b) (by omega))).mul
      ((Jet.const 1).sub (Jet.pow2 hY))) he
  have e := hh.2
  simp only [p_x,hv,hf,hu,hV,geom_one,ite_eq_right (show b≠1 by omega),
    Int.zero_mul,Int.mul_zero,Int.one_mul,Int.mul_one,Int.zero_add,Int.sub_zero,
    Int.natCast_one,Int.natCast_add,Int.natCast_zero] at e
  have hd : 1 ≤ beforeSecond false t := by unfold beforeSecond;omega
  by_cases h₁ : beforeSecond false t = 1
  · rw [h₁] at e
    simp at e
    omega
  have h₂ := Int.mul_le_mul_of_nonneg_right
    (show 1 - (beforeSecond false t : Int) ≤ -1 by omega) (show 0≤(a : Int) by omega)
  rw [Int.neg_one_mul] at h₂
  omega

theorem thin {A B C D k l : Nat} {α β : Row} {w f Q T : Word}
    (hp : BParams A B C D) (m : Depth.Mixed α β A B C D w f k)
    (hw : w.count true=f.count true) (hi : w.count true<B+C+D) (hj : D<w.count true)
    (hc : (decode (dual w)).Perm (decode (dual f)))
    (ew : w=preL C (B-1) ++ (O (D-C) ++ Z B) ++ Q.reverse)
    (ef : f=preL C (B-1) ++ T ++ Q.reverse)
    (hq : Q=Z (A-B-1) ++ O (C+1)) (hl : B-1+l=A-B-1)
    (ht : 0<runLength true T.reverse) (hv : runLength false T = 1) : False := by
  have hb := thin_long hp hc ew ef hq ht hv
  have h := Mixed.left_of hp m
  obtain ⟨hB,hA,hC,hD⟩ := hp
  let U := Z B ++ (O (D-C) ++ (preL C (B-1)).reverse)
  let V := T.reverse ++ (preL C (B-1)).reverse
  have eu : w.reverse=Q++U := by
    rw [ew];simp only [U,List.reverse_append,List.reverse_reverse,Z,O,List.reverse_replicate,
      List.append_assoc]
  have ev : f.reverse=Q++V := by rw [ef];simp only [V,List.reverse_append,List.reverse_reverse,List.append_assoc]
  rw [List.append_assoc (preL C (B-1))] at ew ef
  have he := Prefix.path (I:=B+C+D-w.count true) (J:=w.count true-D) (c:=0) (l:=l) (j:=1)
    h.toFrame hw (by omega) (by omega) ew ef eu ev
    (by simp [preL,List.count_replicate]) (by simp [preL,List.count_replicate])
    (by simp [preL,hq,O,Z,List.count_replicate];omega) (by simp [hq,O,Z,List.count_replicate])
  have ht' : true ∈ T := by
    have := run_bound true T.reverse
    rw [List.count_reverse] at this
    exact List.count_pos_iff.mp (by omega)
  apply thin_jet (B:=B) he (by omega) hB (by omega) (by omega)
  · rw [List.append_assoc,run_rep];omega
  · exact List.mem_append_left _ ht'
  · have e := run_spec (w:=T) (b:=false) ht'
    rw [e,List.append_assoc,List.cons_append,run_fixed]
    exact hv
  · unfold U
    rw [run_rep,prefix_left (s:=O (D-C) ++ _) (by rw [run_rep];omega),Nat.add_zero]
  · unfold V
    obtain ⟨s,hs⟩ := head_of_run (n:=1) ht
    rw [hs,List.append_assoc]
    exact prefix_left (by rw [run_rep];omega)
  · exact prefix_left (h.ep ▸ h.pos : 0 < p f)
  · have jw := after_zeros 1 (A-B-1) (O C ++ U)
    have hzero : runLength false (O C ++ U)=0 := prefix_left (by rw [run_rep];omega)
    rw [hzero,Int.one_pow,geom_one,geom_one,show A-B-1+1=A-B by omega] at jw
    rw [eu,hq,List.append_assoc,show O (C+1)=true::O C from List.replicate_succ,List.cons_append]
    exact jw

end Tom41.At
