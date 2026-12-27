import Tom41.PrefixThree

/-! # M12 and M13. Reconstruction before the critical depth -/
namespace Tom41.Prefix
open Cut Depth Tom41.Mixed

variable {w f s t U V : Word} {A B C D q₀ m : Nat}

theorem reverse_zero (e : w.reverse=Z q₀ ++ O C ++ U) (h : 0 < runLength false U) :
    bit w.reverse (q₀+C+1) = 0 := by
  obtain ⟨u,hu⟩ := head_of_run (n:=1) h
  rw [hu] at e
  exact bit_zero (s:=Z q₀ ++ O C) (t:=u) e (by simp [Z,O])

theorem two_between {p r x y : Word}
    (ew : w=p++false::x) (er : w=(y++[true])++r)
    (h : w.length=p.length+2+r.length) :
    w=p++Z 1++O 1++r := by
  obtain ⟨z,hz⟩ := join ew er (by omega)
  have hl := congrArg List.length hz
  rw [List.length_append,List.length_append] at hl
  have he₁ := (List.append_right_inj p).mp (by
    rw [←List.append_assoc]
    exact hz.symm.trans ew : p++(z++r)=p++false::x)
  have he₂ := (List.append_left_inj r).mp (hz.symm.trans er)
  have he₃ := congrArg List.reverse he₂
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append] at he₃
  have hh : z=[false,true] := by
    match z with
    | [] | [_] | _::_::_::_ => simp at hl;omega
    | [a,b] =>
      simp only [List.cons_append,List.cons.injEq] at he₁
      simp only [List.reverse_cons,List.reverse_nil,List.nil_append,
        List.cons_append,List.cons.injEq] at he₃
      rw [he₁.1,he₃.1]
  rw [hz,hh]
  simp [Z,O,List.append_assoc]

namespace Early
variable (e : Early w f s t U V q₀ C)
include e

theorem left_bit (hw : w.count true = f.count true) (hf : f.length=w.length)
    (hs : runLength true s=C+1) :
    ∃ x, w=O C ++ Z q₀ ++ O (C+1) ++ false::x := by
  have hh : w.count false=f.count false := by
    have := word_total w;have := word_total f;omega
  simp only [e.ew,e.ef,List.count_append] at hh
  have ht := e.ht
  have := run_bound false t
  have hz := run_spec (w:=s) (b:=true) (List.count_pos_iff.mp (by change 0 < s.count false;omega))
  rw [hs] at hz
  exact ⟨next true s,by rw [e.ew,List.append_assoc (O C ++ Z q₀)];exact congrArg ((O C ++ Z q₀) ++ ·) hz⟩

theorem upper (h : Frame w f A B C D) (hw : w.count true=f.count true)
    (hq : q₀+2=B) (hs : runLength true s=C+1) : D-C ≤ C := by
  have hh := h.ep.trans e.pf
  have hc := e.hc
  have hu := e.hu
  obtain ⟨x,hx⟩ := e.left_bit hw h.cmp.fw hs
  have hi := bit_zero hx (i:=q₀+2*C+2) (by simp [O,Z];omega)
  have hj := reverse_zero e.eu (by omega)
  by_cases hd : D-C ≤ C
  · exact hd
  have he := (net_bound w f B (B+D-1) _ _ (by omega) (by omega) (by omega) (by omega) hi hj).1
  rw [net_one h] at he
  omega

theorem occurrences (hw : w.count true=f.count true) (hf : f.length=w.length) :
    true ∈ t ∧ true ∈ U ∧ false ∈ V := by
  have hs := e.hs
  have hv := e.hv
  have hu := e.hu
  have hh : w.reverse.count false=f.reverse.count false := by
    rw [List.count_reverse,List.count_reverse]
    have := word_total w;have := word_total f;omega
  have hr : w.reverse.count true=f.reverse.count true := by simpa
  simp only [e.eu,e.ev,List.count_append] at hh hr
  simp only [e.ew,e.ef,List.count_append] at hw
  have := run_bound true s
  have := run_bound true V
  have := run_bound false U
  exact ⟨List.count_pos_iff.mp (by omega),List.count_pos_iff.mp (by omega),
    List.count_pos_iff.mp (by omega)⟩

theorem forced (h : Frame w f A B C D) (hw : w.count true=f.count true)
    (hq : q₀+2=B) (hs : runLength true s=C+1) (hd : D-C=C)
    (hv : q₀=1 ∧ runLength false t=m ∨ runLength false t=2 ∧ q₀+1=m)
    (hm : runLength false U=m ∧ A-B=m ∨ runLength false U=m+1 ∧ A-B+1=m)
    (hr : (decode w).Perm (decode f)) :
    A-B+1=m ∧ w=three C q₀ (C+1) (m+1) C q₀ ∧ f=three C (m+1) C q₀ (C+1) q₀ := by
  have h₁ := e.hq
  have h₂ := e.hc
  have h₃ := e.ht
  have h₄ := e.hv
  have h₅ := h.len
  have h₆ := h.cmp.fw
  obtain ⟨htt,huu,hvv⟩ := e.occurrences hw h.cmp.fw
  obtain ⟨x,hx⟩ := e.left_bit hw h.cmp.fw hs
  obtain ⟨y,hy⟩ := left_run e.ef htt
  rw [show q₀+runLength false t=m+1 by omega] at hy
  obtain ⟨z,hz⟩ := right_run e.ev hvv
  rw [h₄] at hz
  have hur := run_spec (b:=false) huu
  have heu : w.reverse=Z q₀ ++ O C ++ Z (runLength false U) ++ true::next false U := by
    rw [List.append_assoc (Z q₀ ++ O C),e.eu]
    exact congrArg ((Z q₀ ++ O C) ++ ·) hur
  have her : w=((next false U).reverse ++ [true]) ++ (Z (runLength false U) ++ O C ++ Z q₀) := by
    simpa only [Z,O,List.reverse_reverse,List.reverse_append,List.reverse_cons,List.reverse_replicate,
      List.append_assoc] using congrArg List.reverse heu
  have hr' := runs_perm hr
  have ha : A-B+1=m ∧ runLength false U=m+1 := by
    rcases hm with ⟨hu,ha⟩|hm
    · rw [hu] at her
      have he := two_between hx her (by simp [Z,O];omega)
      have hmem : m+1 ∈ runs w := by
        rw [hr'.mem_iff,hy,runs_split,runs_pre,runs_z (by omega)]
        simp
      rw [he] at hmem
      simp only [←List.append_assoc] at hmem
      rw [runs_mid _ _ h₂,runs_mid _ _ (i:=1) (by decide),runs_mid _ _ (i:=C+1) (by omega),
        runs_pre,runs_z h₁,runs_z (i:=1) (by decide),runs_z (i:=m) (by omega)] at hmem
      simp at hmem;omega
    · omega
  rw [ha.2] at her
  obtain ⟨v,he⟩ := join hx her (by simp [O,Z];omega)
  have hl := congrArg List.length he
  simp only [List.length_append,List.length_replicate,O,Z] at hl
  have hh : v=[] := List.eq_nil_of_length_eq_zero (by omega)
  have hw' : w=three C q₀ (C+1) (m+1) C q₀ := by
    rw [he,hh,List.append_nil,three]
    simp only [List.append_assoc]
  rw [hw',runs_three _ h₁ (by omega) (by omega) h₂ h₁] at hr'
  exact ⟨ha.1,hw',recover_three hy hz (by omega) (by omega) h₂ h₁ (by omega) h₁
    (hr'.symm.trans (List.Perm.swap _ _ _))⟩

end Early

theorem reflected (h : Frame w f A B C D) (hv : q₀ < m)
    (hq : 0 < q₀)
    (ew : w=three C q₀ (C+1) (m+1) C q₀)
    (ef : f=three C (m+1) C q₀ (C+1) q₀) : C=q₀ := by
  have hc := h.par.2.2.1
  have hl : w.length=C+q₀+(C+1)+(m+1)+C+q₀ := by rw [ew];simp only [three,O,Z,List.length_append,List.length_replicate]
  let i := C+q₀+(C+1)
  have hi : i=C+q₀+(C+1) := rfl
  have e := h.drop10 (i:=i) (by omega) (by omega)
  have hw' {r : Nat} := fall_three (r:=r) ew hq (by omega) (by omega) hc hq
  have hf' {r : Nat} := fall_three (r:=r) ef (by omega) hc hq (by omega) hq
  rw [hw' (r:=i) (by omega) (by omega),hf' (r:=i) (by omega) (by omega),
    hw' (r:=w.length-i) (by omega) (by omega),hf' (r:=w.length-i) (by omega) (by omega)] at e
  (repeat' split at e) <;> omega

/-- The probe at (B+1,B+D) excludes all q>1 at once. -/
theorem reduce_q (h : Frame w f A B C D) (hq : 0 < q₀) (hq' : q₀+2=B)
    (ha : A-B+1=m) (hv : q₀=1 ∨ q₀+1=m) (hd : D-C=C) (he : C=q₀)
    (hp : p w=C) (ew : w=three C q₀ (C+1) (m+1) C q₀)
    (ef : f=three C (m+1) C q₀ (C+1) q₀) : q₀=1 := by
  by_cases h1 : q₀=1
  · exact h1
  have hi : bit w (B+D)=0 :=
    (bit_bool w (B+D)).resolve_right (mt (bit_three ew (by omega) (by omega)).mp (by omega))
  have hj : bit w.reverse (q₀+C+1)=0 := by
    apply reverse_zero (U:=Z (m+1) ++ O (C+1) ++ Z q₀ ++ O C)
    · rw [ew];simp only [three,O,Z,List.reverse_append,List.reverse_replicate,List.append_assoc]
    · rw [List.append_assoc,List.append_assoc,run_rep];omega
  have hf : W f (B+1+C) (B+D) = 1 :=
    (W_seg (by omega)).mpr (fun i hi hj =>
      (bit_three ef (by omega) (by omega)).mpr (by omega))
  have hh := (net_bound w f (B+1) (B+D) _ _ (by omega) (by omega) (by omega) (by omega) hi hj).2
    C (by omega) hf
  rw [net_zero h (by omega)] at hh
  omega

theorem Early.words (e : Early w f s t U V q₀ C)
    (h : Frame w f A B C D) (hw : w.count true=f.count true)
    (hi : w.count true < B+C+D) (hj : D < w.count true) (hq : q₀+2=B)
    (hr : (decode w).Perm (decode f)) :
    B=3 ∧ C=1 ∧ D=2 ∧ w=three 1 1 2 (A-1) 1 1 ∧ f=three 1 (A-1) 1 1 2 1 := by
  obtain ⟨hs,hd,m,hv,hm⟩ := e.parameters h hw hi hj hq
  have h₁ := e.hq
  have h₂ := e.hc
  have h₃ := e.ht
  have h₄ := h.par.2.1
  have h₅ := e.upper h hw hq hs
  have hD : D-C=C := by omega
  obtain ⟨ha,ew,ef⟩ := e.forced h hw hq hs hD hv hm hr
  have he := reflected h (by omega) h₁ ew ef
  have hq' := reduce_q h h₁ hq ha (by omega) hD he (h.ep.trans e.pf) ew ef
  rw [show C=1 by omega,show q₀=1 by omega,show m+1=A-1 by omega] at ew ef
  exact ⟨by omega,by omega,by omega,ew,ef⟩

end Tom41.Prefix
