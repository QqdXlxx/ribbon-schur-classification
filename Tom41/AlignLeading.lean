import Tom41.AlignOffset

/-!
# Leading terms at a marked boundary

Only the top homogeneous piece is needed. Its degree fixes the number
of cuts, and its monomial forces the initial row to be B or 2.
-/
namespace Tom41.Align
open Cut Tableaux Endpoints Families

def prefixRows (B C l : Nat) : Row :=
  [B] ++ ones (C-1) ++ [2] ++ ones (l-1)

theorem prefix_eq {A B C D l : Nat} (hp : BParams A B C D)
    (h₁ : 1≤l) (h₂ : l≤D+1) :
    decode ((ref A B D C).take (K B C l-1)) = prefixRows B C l := by
  obtain ⟨hb,ha,hc,hd⟩ := hp
  have hv : Valid (prefixRows B C l) := by
    refine ⟨by simp [prefixRows],?_⟩
    intro x hx
    simp [prefixRows,ones,List.mem_replicate] at hx;omega
  have e := shape_word A B (p:=C) (q:=l) (by omega) (by omega)
  change word (prefixRows B C l ++ [A]) = _ at e
  rw [word_append hv.1 (by simp)] at e
  have hn : (word (prefixRows B C l)).length = K B C l - 1 := by
    have := word_size hv
    simp [prefixRows,ones,List.sum_replicate_nat] at this
    unfold K
    simp [prefixRows,ones]
    omega
  have hu : (reference A B C D).take (K B C l-1) = (reference A B C l).take (K B C l-1) := by
    apply take_eq_bits
    · have := ref_length (A:=A) (by omega) hb C D;unfold K;omega
    · have := ref_length (A:=A) (by omega) hb C l;unfold K;omega
    intro x hx hy
    have := ref_bit hb A C D x
    have := ref_bit hb A C l x
    have := bit_bool (reference A B C D) x
    have := bit_bool (reference A B C l) x
    unfold K at hy;omega
  rw [ref,hu,←e,←hn,List.take_left,decode_word hv]

theorem top_exact {v : Word} {i j m : Nat}
    (hm : 0<m) (hs : v.length+1=i+m+j)
    (hl : 0<i → bit v i=1) (hr : 0<j → bit v.reverse j=1) :
    piece v (exactDegree (depth v i + depth v.reverse j + 1)) m i =
      (-1:Int)^(depth v i + depth v.reverse j) := by
  have aux {u : Word} {x : Nat} (hx : 0<x → bit u x=1) : ∃ a, Top u x a := by
    by_cases e : 0<x
    · exact ⟨_,top_of_cut e (hx e)⟩
    rw [show x=0 by omega];exact ⟨_,top_zero _⟩
  obtain ⟨a,ha⟩ := aux hl
  obtain ⟨b,hb⟩ := aux hr
  rw [piece_top hm hs ha hb (exact_hom _)]
  simp [exactDegree,ha.len,hb.len,Nat.add_assoc]

namespace Blocks
variable {w f u v : Word} {A B C D l : Nat} (h : Offset w f A B C D l)
  (d : Blocks w f A B C D l u v)
include h d

theorem len_left : depth u (K B C l) = C+l := by
  obtain ⟨hb,ha,hc,hd⟩ := h.par
  have hl := h.lo
  have ht := (top_of_cut (show 0<K B C l by unfold K;omega) d.uc).len
  rw [d.ue,prefix_eq h.par h.lo h.hi] at ht
  simp [prefixRows,ones] at ht
  omega

end Blocks


namespace Blocks
variable {w f u v : Word} {A B C D l : Nat} (h : Offset w f A B C D l)
  (d : Blocks w f A B C D l u v)
include h d


theorem leading :
    depth v.reverse (K B C l) = C+l ∧ (l=2 → bit w.reverse 2=0) := by
  obtain ⟨hb,ha,hc,hd⟩ := h.par
  have H := h.size.1
  have hl := h.lo
  have hk : 0<K B C l := by unfold K;omega
  have du := len_left h d
  have hu : u.length+1=K B C l + M A D l := by rw [d.ul,H]
  have hv : v.length+1=0+M A D l + K B C l := by rw [d.vl,H];omega
  have up := piece_exact h.size.2 hu hk d.uc
  have vp := top_exact h.size.2 hv (by omega) (fun _ => d.vc)
  rw [depth_zero,Nat.zero_add] at vp
  rw [du] at up
  have HQ : w.length+1=B+C+M A D l+l := by unfold K at H;omega
  have bound : depth w (B+C)+depth w.reverse l ≤ C+l := by
    rw [h.depth_q]
    have := depth_first (v:=w.reverse) h.cmp.hw.2 hl
    omega
  have hdv : depth v.reverse (K B C l) ≤ C+l := by
    apply Classical.byContradiction
    intro hn
    let n := depth v.reverse (K B C l)+1
    have hn' : n=depth v.reverse (K B C l)+1 := rfl
    have eq := d.test (by omega) (exact_hom n) (exact_sym n)
    have a := piece_low h.size.2 (v:=u) (i:=K B C l) (j:=0) (by omega)
      (exact_hom n) (by rw [depth_zero];omega)
    have b := piece_low h.size.2 HQ (exact_hom n) (by omega)
    rw [a,b,vp] at eq
    exact Int.pow_ne_zero (by decide : (-1:Int) ≠ 0)
      (by omega : (-1:Int)^depth v.reverse (K B C l)=0)
  let n := C+l+1
  have hn' : n=C+l+1 := rfl
  have eq := d.test (by omega) (exact_hom n) (exact_sym n)
  rw [up] at eq
  have aux : piece v (exactDegree n) (M A D l) 0 = 0 ∨
      (depth v.reverse (K B C l)=C+l ∧ piece v (exactDegree n) (M A D l) 0 = (-1:Int)^(C+l)) := by
    by_cases he : depth v.reverse (K B C l)=C+l
    · rw [he] at vp;exact .inr ⟨he,vp⟩
    exact .inl (piece_low h.size.2 hv (exact_hom n) (by rw [depth_zero];omega))
  have Hne : (-1:Int)^(C+l)≠0 := Int.pow_ne_zero (by decide)
  have h₂ : l=2 → bit w.reverse 2=0 := by
    intro he
    apply (bit_bool w.reverse 2).resolve_right
    intro hc'
    have ht : depth w.reverse l=1 := by
      have h₁ := depth_first (v:=w.reverse) h.cmp.hw.2 hl
      have h₂ := depth_pos (by omega) (show 2≤l by omega) hc'
      omega
    have e := top_exact h.size.2 HQ (fun _ => h.Q.1) (by rw [he];exact fun _ => hc')
    rw [show depth w (B+C)+depth w.reverse l=C+l by rw [h.depth_q];omega] at e
    change piece w (exactDegree n) _ _ = _ at e
    omega
  have h₃ := h.no_split (by omega) (exact_hom n) h₂
  exact ⟨by omega,h₂⟩

end Blocks


def occurrenceTest (x n : Nat) (a : Row) : Int :=
  exactDegree n a * (a.count x : Int)

theorem occurrence_hom (x n : Nat) : Hom (occurrenceTest x n) n := by
  intro s h; simp [occurrenceTest,exactDegree,h]

theorem occurrence_sym (x n : Nat) : Sym (occurrenceTest x n) := by
  intro u v p
  rw [occurrenceTest,occurrenceTest,p.count_eq,exact_sym n u v p]

abbrev early (v : Word) (B C l : Nat) := decode (v.take (K B C l-1))


namespace Blocks
variable {w f u v : Word} {A B C D l : Nat} (h : Offset w f A B C D l)
  (d : Blocks w f A B C D l u v)
include h d


theorem first_mem : (early f.reverse B C l).headD 0 ∈ prefixRows B C l := by
  obtain ⟨hb,ha,hc,hd⟩ := h.par
  obtain ⟨dv,ht⟩ := leading h d
  have du := len_left h d
  have hl := h.lo
  have H := h.size.1
  have hk : 0<K B C l := by unfold K;omega
  let x := (early f.reverse B C l).headD 0
  let F := occurrenceTest x (C+l+1)
  have t := occurrence_hom x (C+l+1)
  have e := d.test (Nat.le_refl _) t (occurrence_sym x _)
  rw [h.no_split (Nat.le_refl _) t ht,Int.add_zero] at e
  have up := top_of_cut hk d.uc
  have vp := top_of_cut hk d.vc
  have uL := up.len
  have vL := vp.len
  rw [du] at uL
  rw [dv] at vL
  have hu := piece_top h.size.2 (by rw [d.ul,H];omega :
    u.length+1=K B C l + M A D l+0) up (top_zero _) (F:=F)
    (by rw [depth_zero,du,Nat.add_zero];exact t)
  have hv := piece_top h.size.2 (by rw [d.vl,H];omega :
    v.length+1=0+M A D l+K B C l) (top_zero _) vp (F:=F)
    (by rw [depth_zero,dv,Nat.zero_add];exact t)
  rw [hu,hv,depth_zero,depth_zero,du,dv,Nat.add_zero,Nat.zero_add] at e
  have ee := Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero (by decide : (-1:Int) ≠ 0)) e
  simp [F,occurrenceTest,exactDegree,uL,vL,List.count_cons] at ee
  rw [d.ue,prefix_eq h.par h.lo h.hi,d.ve] at ee
  have hx : x ∈ early f.reverse B C l := by
    have hne : early f.reverse B C l ≠ [] := (decode_valid _).1
    unfold x
    cases he : early f.reverse B C l with
    | nil => contradiction
    | cons a s => simp
  have hp := List.count_pos_iff.mpr hx
  change x ∈ _
  apply List.count_pos_iff.mp
  unfold early at hp
  omega

end Blocks


theorem take_bit {w : Word} {i j : Nat} (hi : 0<i) (hj : i≤j) :
    bit (w.take j) i = bit w i := by
  simp [bit,show i-1<j by omega]

theorem full_depth {v : Word} {B C : Nat} (hb : 2≤B) (_hc : 1≤C)
    (he : Clear v B) (hd : C≤depth v (B+C-1)) : Segment v B C := by
  intro i hi hj
  have h := depth_between v (x:=B-1) (y:=i-1) (by omega)
  have h' := depth_between v (x:=i) (y:=B+C-1) (by omega)
  have := clear_depth he (i:=B-1) (by omega)
  have ht := depth_succ v (i-1)
  rw [show i-1+1=i by omega] at ht
  have := bit_bool v i
  omega


namespace Offset
variable {w f : Word} {A B C D l : Nat} (h : Offset w f A B C D l)
include h


theorem not_two : l=2 → bit w.reverse 2=0 := by
  obtain ⟨u,v,d⟩ := h.blocks
  exact (Blocks.leading h d).2

theorem rev_standard (hz : 2<B → l=1 → bit w.reverse 2=0) :
    Standard f.reverse B C D := by
  obtain ⟨hb,ha,hc,hd⟩ := h.par
  obtain ⟨u,v,d⟩ := h.blocks
  have hl := h.lo
  have ht := h.hi
  obtain ⟨dv,htwo⟩ := Blocks.leading h d
  have hmem := Blocks.first_mem h d
  have step : B+C ≤ K B C l-1 := by unfold K;omega
  have clear : Clear f.reverse B := by
    intro x hx hu
    induction x using Nat.strongRecOn with
    | ind x ih =>
      apply (bit_bool f.reverse x).resolve_right
      intro e
      have ex : bit (f.reverse.take (K B C l-1)) x=1 :=
        (take_bit hx (by omega)).trans e
      have ce : Clear (f.reverse.take (K B C l-1)) x := by
        intro i hi hj
        rw [take_bit hi (by omega)]
        exact ih i hj hi (by omega)
      have hx' := edge_cut hx ex ce
      rw [edge_false] at hx'
      unfold early at hmem
      rw [hx'] at hmem
      simp [prefixRows,ones,List.mem_replicate] at hmem
      have h1 := end_zero (v:=f.reverse) h.cmp.hf.2
      by_cases he : x=1
      · rw [he] at e;omega
      have h2 : x=2 := by omega
      have h2' : bit w.reverse 2=0 := by
        by_cases el : l=1
        · exact hz (by omega) el
        by_cases el' : l=2
        · exact htwo el'
        exact h.tau (by omega) (by omega) (by omega)
      rw [h2,←h.early_rev (by omega) (by omega)] at e
      omega
  have hq : C≤depth f.reverse (B+C-1) := by
    have e := depth_succ v.reverse (K B C l-1)
    rw [show K B C l-1+1=K B C l by omega,d.vc,dv] at e
    have er : depth v.reverse (K B C l-1) = depth f.reverse (K B C l-1) := by
      rw [depth,depth,d.ve]
    have hq := depth_succ f.reverse (B+C-1)
    rw [show B+C-1+1=B+C by omega,(h.qrev h.sf).2] at hq
    have hh := depth_between f.reverse step
    unfold K at hh e er
    omega
  exact ⟨⟨full_depth hb hc clear hq,clear _ (by omega) (by omega),(h.qrev h.sf).2⟩,h.reflected h.sf⟩

end Offset


namespace Offset
variable {w f : Word} {A B C D l : Nat} (h : Offset w f A B C D l)
include h


theorem standard : Standard f.reverse B C D := by
  apply h.rev_standard
  intro hB h₁
  apply (bit_bool w.reverse 2).resolve_right
  intro hw
  obtain ⟨hb,ha,hc,hd⟩ := h.par
  have hs := h.sf.2.1
  let j := K B C 2
  have he : j=B+C+2 := rfl
  have wu : bit w j=bit (ref A B C D) j :=
    std_bits hb h.sw (h.clear_w h.sf) (by omega) (by omega)
  have wt := h.step_q (by omega) (h.qrev h.sf).1 (x:=2) (k:=j) (by omega)
    (by omega) he.symm (by omega)
  have fj := (h.reflected h.sf).1 j (by omega) (by omega)
  have vf : bit (ref A B D C) j=1 := (ref_bit hb _ _ _ _).mpr (by omega)
  have h2 := (h.early_rev (i:=2) (by omega) (by omega)).symm.trans hw
  rw [hw,h2,fj,h.cf 2 (by omega) hB,h.clear_w h.sf 2 (by omega) hB,wu,
    ref_zero hb _ _ _ hB] at wt
  simp at wt
  have wj : bit w.reverse j=0 := by omega
  have hj : j<A := by
    by_cases H : j=A
    · rw [h.wrev (y:=B+C+D) (by omega) (by omega) (by omega),
        h.sw.2.1 _ (by omega) (by omega)] at wj
      contradiction
    omega
  have fzero : bit f j=0 := by
    have e := h.E (x:=j) (by omega) (by omega)
    have := ref_bit hb A D C j
    have := bit_bool (reference A B D C) j
    unfold atPos at e
    unfold ref at wu
    omega
  have h' : Offset w f A B C D 2 :=
    ⟨h.toScene,h.sw,h.sf,h.cf,by omega,by omega,hj,
      by change bit f j ≠ bit (ref A B D C) j;omega,
      fun _ _ _ => .inr ⟨rfl,by unfold K at *;omega⟩⟩
  have := h'.not_two rfl
  omega

end Offset


theorem least_nat {P : Nat → Prop} (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ i, i<x → ¬P i := by
  obtain ⟨x,hx⟩ := h
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases e : ∃ i, i<x ∧ P i
    · obtain ⟨i,hi,h⟩ := e;exact ih i hi h
    exact ⟨x,hx,fun i hi h => e ⟨i,hi,h⟩⟩

namespace Scene
variable {w f : Word} {A B C D : Nat} (h : Scene w f A B C D)
include h

theorem mismatch_exists (hn : ¬Standard f B C D) :
    ∃ l, 1≤l ∧ l≤D+1 ∧ bit f (K B C l)≠bit (ref A B D C) (K B C l) := by
  obtain ⟨hb,ha,hc,hd⟩ := h.par
  apply Classical.byContradiction
  intro no
  have he (i : Nat) (hi : B+C<i) (hj : i≤B+C+D+1) :
      bit f i=bit (ref A B D C) i := by
    have e : K B C (i-(B+C))=i := by unfold K;omega
    apply Classical.byContradiction
    intro hn
    exact no ⟨i-(B+C),by omega,by omega,by rw [e];exact hn⟩
  apply hn
  refine ⟨h.rf₁,?_,?_,?_⟩
  · intro i hi hj
    rw [he i (by omega) (by omega)]
    exact (ref_bit hb _ _ _ _).mpr (by omega)
  · rw [Nat.add_sub_cancel,h.Q.2.1]
  · rw [he _ (by omega) (by omega)]
    exact (bit_bool _ _).resolve_right (mt (ref_bit hb _ _ _ _).mp (by omega))

theorem offset_exists (sw : Standard w B D C) (sf : Shifted f A B C D)
    (cf : Clear f B) (hn : ¬Standard f B C D) : ∃ l, Offset w f A B C D l := by
  obtain ⟨hb,ha,hc,hd⟩ := h.par
  obtain ⟨l,⟨hl,hu,he⟩,min⟩ := least_nat (h.mismatch_exists hn)
  have hp (i : Nat) (hi : B+C<i) (hj : i<K B C l) : bit f i=1 := by
    have e : K B C (i-(B+C))=i := by unfold K;omega
    unfold K at hj
    have g : bit f i=bit (ref A B D C) i := by
      apply Classical.byContradiction
      intro hm
      exact min (i-(B+C)) (by omega) ⟨by omega,by omega,by rw [e];exact hm⟩
    rw [g]
    exact (ref_bit hb _ _ _ _).mpr (by omega)
  have ht := sf.2.1
  have ha' : K B C l<A := by
    apply Classical.byContradiction
    intro H
    have e := hp (A-1) (by omega) (by omega)
    rw [sf.2.2.2.1] at e;contradiction
  exact ⟨l,h,sw,sf,cf,hl,hu,ha',he,fun i hi hj => .inl (hp i hi hj)⟩

/-- English manuscript C8 after independently orienting the two words. -/
theorem simultaneous (hw : Placed w A B D C) (hf : Placed f A B C D)
    (he : Tableaux.Ends.Same (decode w) (decode f)) :
    Standard w B D C ∧ Aligned f B C D := by
  have sw := h.standard_w hw hf
  refine ⟨sw,?_⟩
  by_cases hs : Standard f B C D
  · exact .inl hs
  have sf : Shifted f A B C D := ⟨hf.1,hf.2.resolve_left (fun x => hs ⟨hf.1,x⟩)⟩
  by_cases hc : Clear f B
  · obtain ⟨l,d⟩ := h.offset_exists sw sf hc hs
    exact .inr d.standard
  exact .inr (h.early_aligned sf he hc)

end Scene

end Tom41.Align
