import Tom41.AlignRight
import Tom41.AlignMark

/-!
# The two outer positions of the first discrepancy

English manuscript C4 and C5. The marked-part calculation also
handles the case of a cut in just one word before B.
-/
namespace Tom41.Align
open Cut Tableaux Endpoints
open Tableaux.HIndep hiding sign

theorem force_w {w f : Word} {x y : Nat}
    (hx : bit w x + bit w.reverse x = bit f x + bit f.reverse x)
    (hy : bit w y + bit w.reverse y = bit f y + bit f.reverse y)
    (e : T w f x y + (bit w x + bit w y) = 0) :
    bit w x = 0 ∧ bit w y = 0 := by
  apply force_zeros hx.symm hy.symm
  rw [T_swap];omega

def Clear (v : Word) (b : Nat) := ∀ x, 0<x → x<b → bit v x = 0

namespace Scene
variable {w f : Word} {A B C D : Nat} (h : Scene w f A B C D)
include h

theorem reflected (hf : Shifted f A B C D) : Run f.reverse (B+C+1) D := by
  obtain ⟨hb,ha,hc,hd⟩ := h.par
  have := h.len'
  exact Run.reflect (by simpa using hf.2.2) (i:=A) (by omega) (by omega)
    (by omega) (by simp;omega)

theorem qrev (hf : Shifted f A B C D) :
    bit w.reverse (B+C) = 0 ∧ bit f.reverse (B+C) = 0 := by
  have he := (h.reflected hf).2.1
  rw [Nat.add_sub_cancel] at he
  exact ⟨h.Q.2.2.trans he,he⟩

theorem split_q (hq : B+C<A) (hz : bit w.reverse (B+C)=0)
    {x y : Nat} (hx : 0<x) (hy : 0<y) (hs : x+y=B+C) :
    T w f x y + (bit w x + bit w y) =
      bit (ref A B C D) x + bit (ref A B C D) y := by
  obtain ⟨hb,ha,hc,hd⟩ := h.par
  have hA : 2≤A := by omega
  obtain ⟨wq,fq,hz'⟩ := h.Q
  have wt := h.wrev (x:=B+C) (y:=A+D) (by omega) (by omega) (by omega)
  have ft := h.frev (x:=B+C) (y:=A+D) (by omega) (by omega) (by omega)
  have wt' := h.wrev (x:=A+D) (y:=B+C) (by omega) (by omega) (by omega)
  have ft' := h.frev (x:=A+D) (y:=B+C) (by omega) (by omega) (by omega)
  have ut : bit (reference A B D C) (A+D) = 0 :=
    (bit_bool _ _).resolve_right (mt (ref_bit hb _ _ _ _).mp (by omega))
  have vt : bit (reference A B C D) (A+D) = 0 :=
    (bit_bool _ _).resolve_right (mt (ref_bit hb _ _ _ _).mp (by omega))
  have ut' : bit (reference B A C D) (A+D) = 1 :=
    (ref_bit hA _ _ _ _).mpr (by omega)
  have vt' : bit (reference B A D C) (A+D) = 0 :=
    (bit_bool _ _).resolve_right (mt (ref_bit hA _ _ _ _).mp (by omega))
  have e := h.cube (x:=x) (y:=y) (z:=A+D) hx hy (by omega) (by omega)
  unfold tri at e
  conv at e => lhs; lhs; rhs; unfold T
  conv at e => lhs; rhs; unfold T
  conv at e => rhs; unfold T
  simp only [ref,ref_reverse,ref_zero hA _ _ _ (show x<A by omega),
    ref_zero hA _ _ _ (show y<A by omega),ut,vt,ut',vt',←wt,←ft,←hz',hz,
    wt',ft',wq,fq,Int.zero_mul,Int.mul_zero,Int.mul_one,Int.zero_add,Int.add_zero,
    Int.sub_zero] at e
  unfold ref
  omega

end Scene


namespace Scene
variable {w f : Word} {A B C D : Nat} (h : Scene w f A B C D)
include h

theorem step_q (hq : B+C<A) (hz : bit w.reverse (B+C)=0)
    {x k : Nat} (hx : 0<x) (hy : x<B+C) (hs : B+C+x=k)
    (hk : k<A+B+C+D) :
    bit w.reverse x + bit w k +
      (bit w.reverse k * bit w.reverse x + bit w x * bit w k -
        bit f.reverse k * bit f.reverse x - bit f x * bit f k) =
    bit (ref A B C D) k +
      bit (ref A B C D) x * (bit (ref A B C D) k - bit (ref A B D C) k) := by
  obtain ⟨hb,ha,hc,hd⟩ := h.par
  have hA : 2≤A := by omega
  obtain ⟨wq,fq,hz'⟩ := h.Q
  let z := A+B+C+D-k
  have ez : z=A+B+C+D-k := rfl
  have e := h.cube (x:=x) (y:=B+C) (z:=z) hx (by omega) (by omega) (by omega)
  have uq : bit (reference A B D C) (B+C) = 1 :=
    (ref_bit hb _ _ _ _).mpr (by omega)
  have vq : bit (reference A B C D) (B+C) = 0 :=
    (bit_bool _ _).resolve_right (mt (ref_bit hb _ _ _ _).mp (by omega))
  have eu := bit_reverse (ref A B C D) z (by omega) (by rw [h.cmp.uw];have := h.len;omega)
  have ev := bit_reverse (ref A B D C) z (by omega) (by rw [h.cmp.vw];have := h.len;omega)
  rw [h.cmp.uw,h.len,show A+B+C+D-z=k by omega] at eu
  rw [h.cmp.vw,h.len,show A+B+C+D-z=k by omega] at ev
  have ex := (reference_eq h.par (x:=x) (by unfold Ordinary;omega)).1
  have wz := h.wrev (x:=k) (y:=z) (by omega) (by omega) (by omega)
  have fz := h.frev (x:=k) (y:=z) (by omega) (by omega) (by omega)
  have wz' := h.wrev (x:=z) (y:=k) (by omega) (by omega) (by omega)
  have fz' := h.frev (x:=z) (y:=k) (by omega) (by omega) (by omega)
  simp only [tri,T,eu,ev,←ex,←wz,←fz,wz',fz',←hz',hz,wq,fq] at e
  simp [ref,ref_reverse,ref_zero hA _ _ _ (show x<A by omega),
    ref_zero hA _ _ _ hq,uq,vq] at e
  unfold ref
  rw [Int.mul_sub]
  omega

end Scene


namespace Scene
variable {w f : Word} {A B C D : Nat} (h : Scene w f A B C D)
include h


theorem early_w (hf : Shifted f A B C D) {x y : Nat}
    (hx : 0<x) (hB : x<B) (hs : x+y=B+C) (hw : bit w x=1) :
    bit f x=0 ∧ B≤y ∧ bit w.reverse y=0 := by
  obtain ⟨hb,ha,hc,hd⟩ := h.par
  have ht := hf.2.1
  have e := h.split_q (by omega) (h.qrev hf).1 hx (by omega) hs
  rw [ref_zero hb _ _ _ hB] at e
  have ox := ordinary_sum h (x:=x) (by unfold Ordinary;omega)
  have oy := ordinary_sum h (x:=y) (by unfold Ordinary;omega)
  by_cases hy : y<B
  · rw [ref_zero hb _ _ _ hy] at e
    have := force_w ox oy e
    omega
  have wy := h.rw₁.1 y (by omega) (by omega)
  have fy := h.rf₁.1 y (by omega) (by omega)
  have uy : bit (ref A B C D) y=1 := (ref_bit hb _ _ _ _).mpr (by omega)
  rcases bit_bool f x with H|H <;> simp [T,hw,wy,fy,uy,H] at e <;> omega

theorem early_f (hf : Shifted f A B C D) {x : Nat}
    (hx : 0<x) (hB : x<B) (he : bit f x=1) :
    x=A-B ∧ bit w x=0 ∧ bit w.reverse x=1 ∧ bit f.reverse x=0 ∧
    bit f.reverse (B+C-x)=0 := by
  obtain ⟨hb,ha,hc,hd⟩ := h.par
  have ht := hf.2.1
  have wx := (bit_bool w x).resolve_right (by
    intro a
    have := h.early_w hf (y:=B+C-x) hx hB (by omega) a
    omega)
  have ox := ordinary_sum h (x:=x) (by unfold Ordinary;omega)
  have wx' : bit w.reverse x=1 := by have := bit_bool w.reverse x; have := bit_bool f.reverse x;omega
  have fx' : bit f.reverse x=0 := by omega
  let k := B+C+x
  have ek : B+C+x=k := rfl
  have e := h.step_q (by omega) (h.qrev hf).1 hx (by omega) ek (by omega)
  simp [wx,wx',fx',he,ref_zero hb _ _ _ hB] at e
  have es := h.E (x:=k) (by omega) (by omega)
  have xe : x=A-B := by
    have := ref_bit hb A D C k
    have := bit_bool (reference A B D C) k
    have := bit_bool f.reverse k
    unfold atPos at es
    unfold ref at e
    by_cases H : x ≤ D
    · have := (h.reflected hf).1 k (by omega) (by omega)
      omega
    · omega
  let y := B+C-x
  have ey : y=B+C-x := rfl
  have s := h.split_q (by omega) (h.qrev hf).1 hx (by omega) (show x+y=B+C by omega)
  rw [ref_zero hb _ _ _ hB,ref_zero hb _ _ _ (show y<B by omega)] at s
  simp [T,wx,wx',fx',he] at s
  have fy' : bit f.reverse y=0 := by have := bit_bool w y;have := bit_bool f.reverse y;omega
  exact ⟨xe,wx,wx',fx',fy'⟩

end Scene


theorem depth_succ (v : Word) (i : Nat) :
    (depth v (i+1) : Int) = depth v i + bit v (i+1) := by
  unfold depth
  rw [List.take_add_one]
  cases h : v[i]? with
  | none => simp [bit,h]
  | some b => cases b <;> simp [bit,h]

@[simp] theorem depth_zero (v : Word) : depth v 0 = 0 := rfl

theorem depth_bound (v : Word) (i : Nat) : depth v i ≤ i := by
  unfold depth
  exact Nat.le_trans List.count_le_length (by simp;omega)

theorem depth_pos {v : Word} {x b : Nat} (hx : 0<x) (hb : x≤b)
    (he : bit v x=1) : 0 < depth v b := by
  have e : v[x-1]? = some true := by simpa [bit,Nat.ne_of_gt hx] using he
  apply List.count_pos_iff.mpr
  have : (v.take b)[x-1]? = some true := by rw [List.getElem?_take,ite_eq_left (by omega),e]
  obtain ⟨hl,he⟩ := List.getElem?_eq_some_iff.mp this
  exact he ▸ List.getElem_mem hl

theorem clear_depth {v : Word} {b : Nat} (h : Clear v b) {i : Nat}
    (hi : i < b) : depth v i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have := depth_succ v i
    have := h (i+1) (by omega) hi
    have := ih (by omega)
    omega

theorem depth_between (v : Word) {x y : Nat} (h : x ≤ y) :
    depth v y ≤ depth v x + (y-x) := by
  induction y with
  | zero => simp
  | succ y ih =>
    by_cases he : x=y+1
    · simp [he]
    have := depth_succ v y
    have := bit_bool v (y+1)
    have := ih (by omega)
    omega

theorem depth_run {v : Word} {b d i : Nat} (hr : Segment v b d)
    (hb : 0<b) (h₁ : b-1 ≤ i) (h₂ : i < b+d) :
    depth v i = depth v (b-1) + (i-(b-1)) := by
  induction i with
  | zero => rw [show b-1=0 by omega]; simp
  | succ i ih =>
    by_cases he : b-1=i+1
    · simp [he]
    have := depth_succ v i
    have := hr (i+1) (by omega) h₂
    have := ih (by omega) (by omega)
    omega

theorem end_zero {v : Word} (h : first v=false) : bit v 1=0 := by
  cases v with
  | nil => rfl
  | cons a t =>
    change a=false at h
    subst a;rfl

theorem depth_first {v : Word} (h : first v=false) {i : Nat} (hi : 0<i) :
    depth v i < i := by
  have he := depth_succ v 0
  change (depth v 1 : Int) = depth v 0 + bit v 1 at he
  have hl := depth_between v (x:=1) (y:=i) (by omega)
  rw [depth_zero,end_zero h] at he
  omega

theorem depth_one {v : Word} {b e : Nat}
    (h : ∀ x, 0<x → x<b → bit v x=1 → x=e) {i : Nat} (hi : i<b) :
    depth v i ≤ 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have he := depth_succ v i
    rcases bit_bool v (i+1) with hn|hn
    · have := ih (by omega);omega
    · have := h (i+1) (by omega) hi hn
      have h' : Clear v (i+1) := by
        intro x hx hu
        exact (bit_bool v x).resolve_right (fun he => by have := h x hx (by omega) he;omega)
      have := clear_depth h' (i:=i) (by omega)
      omega

theorem piece_exact {v : Word} {m i : Nat} (hm : 0<m)
    (hs : v.length+1=i+m) (hi : 0<i) (hc : bit v i=1) :
    piece v (exactDegree (depth v i+1)) m i = (-1:Int)^(depth v i) := by
  have h := piece_top hm (by omega : v.length+1=i+m+0)
    (top_of_cut hi hc) (top_zero v.reverse) (exact_hom _)
  have hl := (top_of_cut hi hc).len
  simpa [exactDegree,hl] using h


namespace Scene
variable {w f : Word} {A B C D : Nat} (h : Scene w f A B C D)
include h


theorem clear_w (hf : Shifted f A B C D) : Clear w B := by
  obtain ⟨hb,ha,hc,hd⟩ := h.par
  have ht := hf.2.1
  have hA : 2≤A := by omega
  intro x hx hB
  apply (bit_bool w x).resolve_right
  intro hw
  have hw' := depth_pos hx (show x≤B-1 by omega) hw
  have dw := depth_run h.rw₁.1 (i:=B+C) (by omega) (by omega) (by omega)
  have df := depth_one (v:=f) (b:=B) (e:=A-B) (fun i hi h' he =>
    (h.early_f hf hi h' he).1) (i:=B-1) (by omega)
  let n := depth w (B+C)+1
  let F := exactDegree n
  have hF : Hom F n := exact_hom _
  have hn : n = depth w (B+C)+1 := rfl
  have hwL := h.len
  have hfL := h.len'
  have huL := h.cmp.uw
  have hvL := h.cmp.vw
  have hr (i : Nat) (hi : i<B+C) :
      piece (ref A B C D) F (A+D) i = 0 ∧ piece (ref A B D C) F (A+D) i = 0 := by
    have j : 0<B+C-i := by omega
    have t : B+C-i<A := by omega
    constructor
    · apply piece_none F (by omega) (j:=B+C-i) (by omega)
      exact .inr ⟨j,by rw [ref,ref_reverse];exact ref_zero hA _ _ _ t⟩
    · apply piece_none F (by omega) (j:=B+C-i) (by omega)
      exact .inr ⟨j,by rw [ref,ref_reverse];exact ref_zero hA _ _ _ t⟩
  have he := border_two h.cmp (m:=A+D) (k:=B+C) (l:=0) (by omega) (by omega)
    (exact_sym n) (by
      intro i hi h₀
      have j : 0<B+C-i := by omega
      have pw : piece w F (A+D) i = 0 := by
        by_cases e : i<B
        · apply piece_none F (by omega) (j:=B+C-i) (by omega)
          rcases bit_bool w i with hi'|hi'
          · exact .inl ⟨by omega,hi'⟩
          · exact .inr ⟨j,(h.early_w hf (by omega) e (by omega) hi').2.2⟩
        · apply piece_low (j:=B+C-i) (by omega) (by omega) hF
          have := depth_first (v:=w.reverse) h.cmp.hw.2 j
          have := depth_between w (x:=B-1) (y:=i) (by omega)
          omega
      have pf : piece f F (A+D) i = 0 := by
        by_cases e : i<B
        · apply piece_none F (by omega) (j:=B+C-i) (by omega)
          rcases bit_bool f i with hi'|hi'
          · exact .inl ⟨by omega,hi'⟩
          · exact .inr ⟨j,(h.early_f hf (by omega) e hi').2.2.2.2⟩
        · apply piece_low (j:=B+C-i) (by omega) (by omega) hF
          have := depth_first (v:=f.reverse) h.cmp.hf.2 j
          have := depth_between f (x:=B-1) (y:=i) (by omega)
          omega
      change excess _ _ _ _ F _ _ = _
      rw [excess,pw,pf,(hr i hi).1,(hr i hi).2];rfl)
  have hr' := hr 0 (by omega)
  have h₀ : piece w F (A+D) 0 = 0 := piece_none F (j:=B+C) (by omega) (by omega)
    (.inr ⟨by omega,(h.qrev hf).1⟩)
  have h₁ : piece f F (A+D) 0 = 0 := piece_none F (j:=B+C) (by omega) (by omega)
    (.inr ⟨by omega,(h.qrev hf).2⟩)
  have h₂ : piece w F (A+D) (B+C) = (-1:Int)^depth w (B+C) :=
    piece_exact (by omega) (by omega) (by omega) h.Q.1
  have h₃ : piece f F (A+D) (B+C) = 0 :=
    piece_none F (j:=0) (by omega) (by omega) (.inl ⟨by omega,h.Q.2.1⟩)
  have h₄ (p q : Nat) (hl : (reference A B p q).length=w.length) :
      piece (reference A B p q) F (A+D) (B+C) = 0 := by
    apply piece_low (j:=0) (by omega) (by omega) hF
    rw [depth_zero]
    have := depth_between (reference A B p q) (x:=B-1) (y:=B+C) (by omega)
    have hc' : Clear (reference A B p q) B := fun _ _ h => ref_zero hb _ _ _ h
    have := clear_depth hc' (i:=B-1) (by omega)
    omega
  change excess _ _ _ _ F _ _ + excess _ _ _ _ F _ _ = _ at he
  rw [excess,excess,h₀,h₁,hr'.1,hr'.2,h₂,h₃,h₄ D C huL,h₄ C D hvL] at he
  exact Int.pow_ne_zero (by decide : (-1:Int) ≠ 0) (by omega : (-1:Int)^depth w (B+C)=0)

end Scene


theorem edge_zero (v : Word) : Clear v (edge false v) := by
  intro x hx he
  have hs := Depth.initial_value (b:=false) (w:=v) (x:=x-1)
    (by change x < Depth.runLength false v + 1 at he;omega)
  simp [bit,hs]

theorem edge_cut {v : Word} {x : Nat}
    (hx : 0<x) (he : bit v x=1) (hc : Clear v x) : edge false v = x := by
  induction v generalizing x with
  | nil => simp [bit] at he
  | cons a t ih =>
    cases a with
    | true =>
      have : x=1 := by
        by_cases h : x=1
        · assumption
        have := hc 1 (by omega) (by omega)
        simp [bit] at this
      rw [this];rfl
    | false =>
      have ha : 1<x := by
        by_cases h : x=1
        · rw [h] at he; simp [bit] at he
        omega
      have hh (i : Nat) (hi : 0<i) : bit (false::t) (i+1) = bit t i := by
        cases i
        · omega
        · simp [bit]
      rw [show x=x-1+1 by omega,hh _ (by omega)] at he
      have H := ih (by omega) he (by
        intro i hi h
        rw [←hh _ hi]
        exact hc _ (by omega) (by omega))
      simp [edge] at H ⊢; omega

theorem same_edge {w f : Word} (he : Tableaux.Ends.Same (decode w) (decode f)) :
    SamePair (edge false w) (edge false w.reverse) (edge false f) (edge false f.reverse) := by
  simpa [edge_false,decode_reverse,Tableaux.Ends.Same] using he

theorem no_cross {w f : Word} {x k j : Nat}
    (h₁ : bit w x = 0) (h₂ : bit f x = 1) (h₃ : bit w.reverse x=1)
    (h₄ : bit f.reverse x=0)
    (e : bit w j = bit f.reverse j)
    (e' : bit f j = bit w.reverse j)
    (hj : bit w j ≤ bit f j)
    (hs : bit w k + bit w.reverse k = bit f k + bit f.reverse k)
    (ht : tri w f x j k = 0) : bit w.reverse k = bit f k := by
  unfold tri T at ht
  rw [h₁,h₂,h₃,h₄,←e,←e'] at ht
  rcases bit_bool w j with a|a <;> rcases bit_bool f j with b|b <;>
    simp [a,b] at ht <;> omega


namespace Scene
variable {w f : Word} {A B C D : Nat} (h : Scene w f A B C D)
include h


theorem early_aligned (hf : Shifted f A B C D) (he : Tableaux.Ends.Same (decode w) (decode f))
    (hn : ¬Clear f B) : Standard f.reverse B C D := by
  obtain ⟨hb,ha,hc,hd⟩ := h.par
  have ht := hf.2.1
  have cw := h.clear_w hf
  have ef : ∃ e, 0<e ∧ e<B ∧ bit f e=1 := by
    apply Classical.byContradiction
    intro hno
    apply hn
    intro i hi hj
    exact (bit_bool f i).resolve_right (fun a => hno ⟨i,hi,hj,a⟩)
  obtain ⟨e,he₁,he₂,fe⟩ := ef
  obtain ⟨eb,ew,ew',ef',_⟩ := h.early_f hf he₁ he₂ fe
  have hw' := edge_cut (x:=B) (by omega) (h.rw₁.1 _ (by omega) (by omega)) cw
  have hf' := edge_cut he₁ fe (by
    intro i hi hu
    exact (bit_bool f i).resolve_right (fun a => by
      have := (h.early_f hf hi (by omega) a).1; omega))
  have cfr := edge_zero f.reverse
  have h' := same_edge he
  unfold SamePair at h'
  rw [show edge false f.reverse=B by omega] at cfr
  have agree (i : Nat) (hi : 0<i) (hj : i<B+C) : bit w i = bit f.reverse i := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases hie : i ≤ e
      · rw [cw i hi (by omega),cfr i hi (by omega)]
      let j := i-e
      let k := A+B+C+D-i
      have ej : j=i-e := rfl
      have ek : k=A+B+C+D-i := rfl
      have oj : Ordinary A B C D j := by unfold Ordinary;omega
      have ok : Ordinary A B C D k := by unfold Ordinary;omega
      have oe : Ordinary A B C D e := by unfold Ordinary;omega
      have a := ih j (by omega) (by omega) (by omega)
      have b := ordinary_sum h oj
      have c : bit w j ≤ bit f j := by
        by_cases hB : j<B
        · rw [cw _ (by omega) hB]
          have := bit_bool f j;omega
        · rw [h.rw₁.1 j (by omega) (by omega),h.rf₁.1 j (by omega) (by omega)]
          omega
      have t := no_cross ew fe ew' ef' a (by omega) c
        (ordinary_sum h ok) (cube_ordinary h oe oj ok (by omega))
      rw [h.wrev (x:=k) (y:=i) (by omega) hi (by omega),←h.frev (x:=i) (y:=k) hi
        (by omega) (by omega)] at t
      exact t
  refine ⟨⟨?_,cfr _ (by omega) (by omega),(h.qrev hf).2⟩,h.reflected hf⟩
  intro i a b
  rw [←agree _ (by omega) b]
  exact h.rw₁.1 i a (by omega)

end Scene

end Tom41.Align
