import Tom41.First
import Tom41.PrefixThree

/-! The first new run at B+C.  The interval test starting at B
tracks the forward letters together with the reversed interval difference. -/
namespace Tom41.At
open Cut Depth Tom41.Mixed Endpoints

variable {A B C D i : Nat} {w f s t : Word}

private theorem initial (e : w = preL C (B-1) ++ s) (hi : 0<i) (hi' : i<B+C) :
    bit w i = if i≤C then 1 else 0 := by
  rw [e,←preL_bit (b:=B-1) hi]
  have hl : i-1 < (preL C (B-1)).length := by simp [preL]; omega
  simp only [bit,List.getElem?_append,ite_eq_left hl]

private theorem offset_bit (u v : Word) (k : Nat) :
    bit (u++v) (u.length+k+1) = bit v (k+1) := by
  simp [bit,List.getElem?_append]

private theorem interval (h : Left w f A B C D) (hi : B+C≤i) (hi' : i<B+D) :
    net w f B i = 1 := by
  obtain ⟨hB,hA,hC,hD⟩ := h.par
  have := h.len
  have hz := (bit_bool (reference A B C D) (B+C)).resolve_right
    (mt (Align.ref_bit hB A C D _).mp (by omega))
  have hw : W (reference A B D C) B i = 1 :=
    (W_seg (by omega)).mpr (fun j hj hj' => (Align.ref_bit hB A D C j).mpr (by omega))
  have ha : 2≤A := by omega
  rw [h.eval hB (by omega) (by omega),
    diff_gap (Nat.le_refl B) (by omega) (Align.ref_zero ha B C D hA)
      (Align.ref_zero ha B D C hA),
    diff, hw, W_zero (by omega) hi hz]
  decide

/-- If the reversed intervals separate for the first time at i, then the
paired-bit identity forces a fall in w alone, contrary to balance. -/
private theorem no_break (h : Left w f A B C D) (hi : B+C<i) (hi' : i<B+D)
    (prev : bit w (i-1)=1 ∧ diff w.reverse f.reverse B (i-1)=0)
    (e : bit w i + diff w.reverse f.reverse B i = 1) :
    bit w i=1 ∧ diff w.reverse f.reverse B i=0 := by
  rcases bit_bool w i with hw|hw
  · obtain ⟨hB,hA,hC,hD⟩ := h.par
    have := h.len
    have hw' := W_bool w.reverse B i
    have hf' := W_bool f.reverse B i
    unfold diff at e
    have ew : W w.reverse B i=1 := by omega
    have ef : W f.reverse B i=0 := by omega
    have ones := (W_seg (by omega)).mp ew
    have wr := ones i (by omega) (by omega)
    have wp := ones (i-1) (by omega) (by omega)
    have ep : W w.reverse B (i-1)=1 :=
      (W_seg (by omega)).mpr (fun j hj hj' => ones j hj (by omega))
    obtain ⟨hw₀,e₀⟩ := prev
    unfold diff at e₀
    have fp : W f.reverse B (i-1)=1 := by omega
    have fr : bit f.reverse i=0 := by
      rw [W_tail (by omega) (fun j hj hj' => (W_seg (by omega)).mp fp j hj (by omega))] at ef
      exact ef
    have pair := h.cmp.bit_difference h.par (x:=i) (by omega) (by omega)
    have hf : bit f i=1 := by
      have := bit_bool f i
      simp only [atPos,ite_eq_right (show i ≠ B+C by omega),
        ite_eq_right (show i ≠ A+D by omega),ite_eq_right (show i ≠ B+D by omega)] at pair
      split at pair <;> omega
    have bal := h.balance (i:=i-1) (by omega) (by omega)
    simp [fall,back,show i-1+1=i by omega,hw₀,hw,wr,wp,fr,hf] at bal
  · exact ⟨hw,by omega⟩

theorem long_run {A B C D : Nat} {w f s t : Word}
    (h : Tom41.Mixed.Left w f A B C D)
    (ew : w=preL C (B-1) ++ true::s) (ef : f=preL C (B-1) ++ false::t)
    (same : ∀ i, 0<i → i≤B+C → bit w.reverse i=bit f.reverse i) :
    D-C ≤ runLength true (true::s) := by
  obtain ⟨hB,hA,hC,hD⟩ := h.par
  have hp : p w=C := by
    by_cases g : C<p w
    · have q := initial ew (i:=C+1) (by omega) (by omega)
      rw [ite_eq_right (by omega),initial_bits (by omega) (by omega)] at q
      omega
    by_cases g' : p w<C
    · have q := initial ew (i:=p w+1) (by omega) (by omega)
      rw [ite_eq_left (by omega),after_p] at q
      omega
    omega
  have w₀ := initial ew (i:=B+C-1) (by omega) (by omega)
  have f₀ := initial ef (i:=B+C-1) (by omega) (by omega)
  rw [ite_eq_right (by omega)] at w₀ f₀
  have run (i : Nat) (hi : B+C≤i) (hi' : i<B+D) :
      bit w i=1 ∧ diff w.reverse f.reverse B i=0 := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases k : i=B+C
      · subst i
        exact ⟨h.bw,diff_zero (fun j hj hj' => same _ (by omega) hj')⟩
      have l (j : Nat) (hj : j≤C) (hne : j≠C) : L w f B i j=0 :=
        diff_gap (by omega) (by omega) w₀ f₀
      have r (j : Nat) (hj : j≤C) (hne : j≠0) : R' w f B i j=0 := by
        by_cases hk : B+C≤i-j
        · exact (ih (i-j) (by omega) hk (by omega)).2
        exact diff_zero (fun a ha ha' => same a (by omega) (by omega))
      have val := interval h hi hi'
      rw [net,hp,tot_one_at (Nat.le_refl C) l,tot_one_at (Nat.zero_le C) r,
        L,R',Nat.sub_zero,diff,W_zero (Nat.le_refl _) hi h.bf,
        W_tail hi (fun j hj hj' => (ih j hj' hj (by omega)).1),Int.sub_zero] at val
      exact no_break h (by omega) hi' (ih (i-1) (by omega) (by omega) (by omega)) val
  change D-C ≤ p (true::s)
  by_cases le : D-C ≤ p (true::s)
  · exact le
  have e := (run (B+C+p (true::s)) (by omega) (by omega)).1
  rw [ew,show B+C+p (true::s)=(preL C (B-1)).length+p (true::s)+1 by
    simp [preL]; omega,offset_bit,after_p] at e
  omega

end Tom41.At
