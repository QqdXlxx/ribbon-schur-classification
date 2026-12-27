import Tom41.PrefixFamily

/-! # Completing the critical-depth branch

The two-part test at (B+1,B+D) rules out a terminal one-run that is
too long. The single-zero exchange is treated separately by reflecting
a descent. The surviving order is that of Family 3 with D=C+1.
-/
namespace Tom41.At
open Cut Depth Prefix Endpoints
open Tom41.Mixed (Frame preL fall back W L R' net W_bool W_zero W_seg)
open Tableaux.HIndep hiding sign

variable {w f Q T s t : Word} {A B C D k : Nat} {α β : List Nat}

theorem narrow_bad (h : Frame w f A B C D)
    (ew : w = preL C (B-1) ++ (O (D-C) ++ Z (A-B)) ++ Q.reverse)
    (ef : f = preL C (B-1) ++ T ++ Q.reverse)
    (ha : A-B=1) (hb : 2 ≤ D-C) (ht : T=Z 1 ++ O (D-C)) : False := by
  obtain ⟨hB,hA,hC,hD⟩ := h.par
  have hl := h.len
  have eh : w = preL C (B-1) ++ O (D-C) ++ false::Q.reverse := by
    rw [ew,ha];simp only [List.append_assoc];rfl
  have ei : f = (preL C (B-1) ++ Z 1) ++ O (D-C) ++ Q.reverse := by
    rw [ef,ht];simp only [List.append_assoc]
  have fw (i : Nat) (hi : B+C<i) (hj : i≤B+D) : bit f i=1 :=
    bit_block ei (by simp [preL,Z];omega) (by simp [preL,Z];omega)
  have wu : bit w (B+D-1)=1 :=
    bit_block eh (by simp [preL];omega) (by simp [preL];omega)
  have wv : bit w (B+D-1+1)=0 := Prefix.bit_zero eh (by simp [preL,O];omega)
  have hh := h.drop10 (i:=B+D-1) (by omega) (by omega)
  rw [fall,fall,fall,fall,wu,wv,fw (B+D-1+1) (by omega) (by omega),
    fw (w.length-(B+D-1)+1) (by omega) (by omega)] at hh
  have := bit_bool w (w.length-(B+D-1)+1)
  rcases bit_bool w (w.length-(B+D-1)) with e|e <;> rw [e] at hh <;>
    simp only [Int.one_mul,Int.zero_mul,Int.sub_self,Int.mul_zero] at hh <;> omega

theorem first_b (h : Frame w f A B C D)
    (ew : w = preL C (B-1) ++ (O (D-C) ++ Z (A-B)) ++ Q.reverse)
    (ef : f = preL C (B-1) ++ T ++ Q.reverse)
    (hq : Q=Z 1 ++ O C ++ Z (B-1)) (ht : T=Z (A-B) ++ O (D-C)) : D=C+1 := by
  obtain ⟨hB,hA,hC,hD⟩ := h.par
  have hl := h.len
  by_cases hb : D=C+1
  · exact hb
  have hw : w = preL C (B-1) ++ O (D-C) ++ (Z (A-B) ++ Q.reverse) := by
    rw [ew];simp only [List.append_assoc]
  have hf : f = preL C (B-1) ++ Z (A-B) ++ (O (D-C) ++ Q.reverse) := by
    rw [ef,ht];simp only [List.append_assoc]
  have hwk : bit w (B+C+1)=1 :=
    bit_block hw (by simp [preL];omega) (by simp [preL];omega)
  have hfk : bit f (B+C)=0 :=
    bit_block hf (by simp [preL];omega) (by simp [preL];omega)
  have hwr : w.reverse=Q ++ Z (A-B) ++ (O (D-C) ++ (preL C (B-1)).reverse) := by
    rw [ew];simp only [List.reverse_append,List.reverse_reverse,O,Z,List.reverse_replicate,List.append_assoc]
  have hfr : f.reverse=Q ++ O (D-C) ++ (Z (A-B) ++ (preL C (B-1)).reverse) := by
    rw [ef,ht];simp only [List.reverse_append,List.reverse_reverse,O,Z,List.reverse_replicate,List.append_assoc]
  have hu : bit w.reverse (B+C+1)=0 :=
    bit_block hwr (by simp [hq,Z,O];omega) (by simp [hq,Z,O];omega)
  have hv : bit f.reverse (B+C+1)=1 :=
    bit_block hfr (by simp [hq,Z,O];omega) (by simp [hq,Z,O];omega)
  rw [List.append_assoc Q,hq] at hfr
  have hz : bit f.reverse (B+C)=0 :=
    bit_block hfr (by simp [Z,O];omega) (by simp [Z,O];omega)
  have he := h.balance (i:=B+C) (by omega) (by omega)
  simp [fall,back,hwk,hfk,hu,hv,hz] at he

open Runs

theorem match_third (v : Valid α) (hA : 0<A) (hB : 0<B) (hC : 1≤C)
    (e : word α = Prefix.three C (A-1) 1 (B-1) C 1) :
    α = ones C ++ [A,B] ++ ones (C-1) ++ [2] ++ ones 0 := by
  rw [show ones 0=[] from rfl,List.append_nil]
  apply word_injective v
  · simp [Valid,ones,List.mem_replicate];intro i hi;omega
  rw [List.append_assoc _ _ [2],List.append_assoc,word_pre _ (by simp),
    show [A,B] = [A] ++ [B] from rfl,List.append_assoc [A],←List.append_assoc [B],
    word_append (by simp) (by simp),word_bridge _ _ (by simp),word_part,word_part,
    Nat.sub_add_cancel hC,e]
  simp only [Prefix.three,O,Z,bars,gaps,List.append_assoc]
  rfl

theorem family (hp : BParams A B C D) (m : Depth.Mixed α β A B C D w f k)
    (va : Valid α) (vb : Valid β)
    (ew : w = preL C (B-1) ++ (O (D-C) ++ Z (A-B)) ++ Q.reverse)
    (ef : f = preL C (B-1) ++ T ++ Q.reverse)
    (hq : Q=Z 1 ++ O C ++ Z (B-1)) (ht : T=Z (A-B) ++ O (D-C)) :
    BRows α β A B C D := by
  have hd := first_b (Mixed.left_of hp m).toFrame ew ef hq ht
  subst D
  obtain ⟨hB,hA,hC,hD⟩ := hp
  rw [hq,show C+1-C=1 by omega] at ew
  rw [ht,hq,show C+1-C=1 by omega] at ef
  have ez : Z (A-B) ++ Z (B-1)=Z (A-1) := by
    rw [Z,Z,List.replicate_append_replicate,show A-B+(B-1)=A-1 by omega]
  have ez' : Z (B-1) ++ Z (A-B)=Z (A-1) := by
    rw [Z,Z,List.replicate_append_replicate,show B-1+(A-B)=A-1 by omega]
  have e₁ : w=Prefix.three C (B-1) 1 (A-1) C 1 := by
    rw [ew,Prefix.three,←ez]
    simp only [O,Z,preL,List.reverse_append,List.reverse_replicate,List.append_assoc]
  have e₂ : f=Prefix.three C (A-1) 1 (B-1) C 1 := by
    rw [ef,Prefix.three,←ez']
    simp only [O,Z,preL,List.reverse_append,List.reverse_replicate,List.append_assoc]
  rcases m.order with ⟨_,hw,hf⟩|⟨hne,hw,_⟩
  · refine Or.inr (Or.inr (Or.inl ?_))
    rw [show C+1-C-1=0 by omega]
    exact ⟨.inl (match_third va (by omega) (by omega) hC (hf.symm.trans e₂)),
      .inl (match_third vb (by omega) (by omega) hC (hw.symm.trans e₁))⟩
  · apply False.elim
    apply hne
    rw [←hw,e₁,sign,sign]
    congr 1
    simp [Prefix.three,O,Z,reference,List.count_replicate];omega

theorem no_negative (h : Frame w f A B C D) (hp : p w=C) (ha : 2≤A-B)
    (hw : bit w (B+D)=0)
    (hr : ∀ i, i ≤ C → R' w f (B+1) (B+D) i ≤ 0)
    (he : W f (B+1+C) (B+D)=1 ∨ R' w f (B+1) (B+D) C < 0) : False := by
  obtain ⟨hB,hA,hC,hD⟩ := h.par
  have e := net_zero h (by omega)
  rw [net,hp] at e
  have hl (i : Nat) (hi : i ∈ List.range (C+1)) :
      L w f (B+1) (B+D) i = 0 - W f (B+1+i) (B+D) := by
    rw [List.mem_range] at hi
    rw [L,Mixed.diff,W_zero (by omega) (Nat.le_refl _) hw]
  have hL (i : Nat) (hi : i ∈ List.range (C+1)) : L w f (B+1) (B+D) i ≤ 0 := by
    rw [hl i hi]
    have := W_bool f (B+1+i) (B+D);omega
  have hR (i : Nat) (hi : i ∈ List.range (C+1)) : R' w f (B+1) (B+D) i ≤ 0 :=
    hr _ (Nat.le_of_lt_succ (List.mem_range.mp hi))
  have hm : C ∈ List.range (C+1) := List.mem_range.mpr (by omega)
  rcases he with he|he
  · have := tot_neg_hit hL hm (by rw [hl _ hm,he];decide)
    have := tot_nonpos hR;omega
  · have := tot_nonpos hL
    have := tot_neg_hit hR hm he;omega

theorem bit_app (s t : Word) {i : Nat} (hi : i ≤ s.length) :
    bit (s++t) i = bit s i := by
  by_cases hh : i=0
  · simp [bit,hh]
  · simp [bit,List.getElem?_append,show i-1<s.length by omega]

theorem fourth (hp : BParams A B C D) (m : Depth.Mixed α β A B C D w f k)
    (_hk : k=B+C) (ha : 2≤A-B)
    (ew : w=preL C (B-1) ++ (O (D-C) ++ Z 1) ++ Q.reverse)
    (ef : f=preL C (B-1) ++ (Z 1 ++ O (D-C)) ++ Q.reverse)
    (_hq : B+C<Q.length) : False := by
  have h := Mixed.left_of hp m
  obtain ⟨hB,hA,hC,hD⟩ := hp
  have eh : w = preL C (B-1) ++ O (D-C) ++ false::Q.reverse := by
    rw [ew];simp only [List.append_assoc];rfl
  have ei : f = (preL C (B-1) ++ Z 1) ++ O (D-C) ++ Q.reverse := by
    rw [ef];simp only [List.append_assoc]
  have hw : bit w (B+D)=0 := Prefix.bit_zero eh (by simp [preL,O];omega)
  apply no_negative h.toFrame h.p_eq ha hw
  · intro i hi
    rw [R']
    have hwr : w.reverse=Q ++ false::(preL C (B-1) ++ O (D-C)).reverse := by
      rw [ew];simp only [List.reverse_append,List.reverse_reverse,Z,List.reverse_replicate,
        List.append_assoc];rfl
    have hfr : f.reverse=Q ++ (preL C (B-1) ++ (Z 1 ++ O (D-C))).reverse := by
      rw [ef,List.reverse_append,List.reverse_reverse]
    by_cases hh : B+D-i≤Q.length
    · rw [Mixed.diff_zero (by
        intro j hj hj'
        rw [hwr,hfr,bit_app _ _ (by omega),bit_app _ _ (by omega)])]
      exact Int.le_refl _
    have hz := Prefix.bit_zero hwr rfl
    rw [Mixed.diff,W_zero (by omega) (by omega) hz]
    have := W_bool f.reverse (B+1) (B+D-i)
    omega
  · exact Or.inl ((W_seg (by omega)).mpr fun _ hi hj =>
      bit_block ei (by simp [preL,Z];omega) (by simp [preL,Z];omega))

theorem counts (hp : BParams A B C D) (m : Depth.Mixed α β A B C D w f k)
    (hr : (decode w).Perm (decode f))
    (ew : w = preL C (B-1) ++ (O (D-C) ++ Z (A-B)) ++ Q.reverse)
    (ef : f = preL C (B-1) ++ T ++ Q.reverse) :
    T.count true=D-C ∧ T.count false=A-B ∧ ∃ s, T=false::s := by
  have h₁ := hr.length_eq
  have h₂ := m.comparison.fw
  rw [decode_length,decode_length,ew,ef] at h₁
  rw [ew,ef] at h₂
  simp only [List.count_append,List.count_reverse,O,Z,List.count_replicate,
    beq_iff_eq,ite_true,ite_false,Bool.false_eq_true] at h₁
  simp only [List.length_append,List.length_reverse,O,Z,List.length_replicate] at h₂
  have := word_total T
  obtain ⟨hB,hA,hC,hD⟩ := hp
  refine ⟨by omega,by omega,?_⟩
  cases T with
  | nil => simp at h₁;omega
  | cons b s =>
    cases b
    · exact ⟨s,rfl⟩
    · have e : bit f (B+C)=1 := Prefix.bit_one (s:=preL C (B-1)) (t:=s++Q.reverse)
        (by rw [ef,List.append_assoc (preL C (B-1)),List.cons_append])
        (by simp [preL];omega)
      have := m.bit_f
      omega

theorem longer (hp : BParams A B C D)
    (hc : (decode (dual w)).Perm (decode (dual f)))
    (ew : w = preL C (B-1) ++ (O (D-C) ++ Z (A-B)) ++ Q.reverse)
    (ef : f = preL C (B-1) ++ T ++ Q.reverse)
    (hq : Q=Z B ++ O C) (ht : 0 < runLength true T.reverse) (hz : false ∈ T) :
    C<D-C ∧ ∃ s, f.reverse=Z B ++ O (D-C) ++ false::s := by
  obtain ⟨hB,hA,hC,hD⟩ := hp
  have ed : dual w = Prefix.three B C (A-B) (D-C) (B-1) C := by
    rw [ew,hq]
    simp [Prefix.three,preL,dual,O,Z,List.append_assoc]
  have ev : f.reverse=Z B ++ O C ++ T.reverse ++ (preL C (B-1)).reverse := by
    rw [ef,hq];simp only [List.reverse_append,List.reverse_reverse,List.append_assoc]
  have ex := run_spec (w:=T.reverse) (b:=true) (by simpa)
  have ev' : f.reverse=Z B ++ O (C+runLength true T.reverse) ++
      false::(next true T.reverse ++ (preL C (B-1)).reverse) := by
    rw [ev,List.append_assoc (Z B ++ O C)]
    rw [show O (C+runLength true T.reverse)=O C ++ O (runLength true T.reverse) from
        List.replicate_append_replicate.symm,←List.append_assoc (Z B),List.append_assoc (Z B ++ O C)]
    have he := congrArg (· ++ (preL C (B-1)).reverse) ex
    rw [List.append_assoc,List.cons_append] at he
    exact congrArg ((Z B ++ O C) ++ ·) he
  have hs : C+runLength true T.reverse ∈ runs (dual f) := by
    rw [dual,ev']
    simp only [List.map_append,O,Z,List.map_replicate,Bool.not_false,Bool.not_true,List.map_cons]
    rw [runs_split,runs_pre,runs_z (by omega)]
    simp
  rw [←(runs_perm hc).mem_iff,ed,runs_three B hC (by omega) (by omega) (by omega) hC] at hs
  simp at hs
  rw [show C+runLength true T.reverse = D-C by omega] at ev'
  exact ⟨by omega,_,ev'⟩

theorem second_bad (hp : BParams A B C D) (m : Depth.Mixed α β A B C D w f k)
    (hr : (decode w).Perm (decode f)) (hc : (decode (dual w)).Perm (decode (dual f)))
    (ew : w = preL C (B-1) ++ (O (D-C) ++ Z (A-B)) ++ Q.reverse)
    (ef : f = preL C (B-1) ++ T ++ Q.reverse)
    (hq : Q=Z B ++ O C) (ht : 0 < runLength true T.reverse) : False := by
  obtain ⟨hy,hx,s,hs⟩ := counts hp m hr ew ef
  have h := Mixed.left_of hp m
  have hz : false ∈ T := by simp [hs]
  obtain ⟨hb,u,hu⟩ := longer hp hc ew ef hq ht hz
  obtain ⟨hB,hA,hC,hD⟩ := hp
  by_cases ha : A-B=1
  · have h₁ : false ∉ s := by
      rw [hs,List.count_cons_self] at hx
      intro hem;have := List.count_pos_iff.mpr hem;omega
    have h₂ := all_of_none (w:=s) (b:=true) h₁
    have h₃ := word_total s
    rw [hs,List.count_cons_self] at hx
    simp [hs] at hy
    have h₄ : s.length=D-C := by omega
    rw [h₄] at h₂
    exact narrow_bad h.toFrame ew ef ha (by omega) (by rw [hs,h₂];rfl)
  have hw : w=preL C (B-1) ++ O (D-C) ++ Z (A-B) ++ Q.reverse := by
    rw [ew];simp only [List.append_assoc]
  have hv : w.reverse=Z B ++ O C ++ Z (A-B) ++ (O (D-C) ++ (preL C (B-1)).reverse) := by
    rw [ew,hq];simp only [List.reverse_append,O,Z,List.reverse_replicate,List.append_assoc]
  have hw₀ : bit w (B+D)=0 :=
    bit_block hw (by simp [preL,O];omega) (by simp [preL,O];omega)
  have hv₀ : bit w.reverse (B+C+1)=0 :=
    bit_block hv (by simp [Z,O]) (by simp [Z,O];omega)
  have hr' (i : Nat) (hi : i ≤ C) :
      R' w f (B+1) (B+D) i = 0-W f.reverse (B+1) (B+D-i) := by
    rw [R',Mixed.diff,W_zero (by omega) (by omega) hv₀]
  apply no_negative h.toFrame h.p_eq (by omega) hw₀
  · intro i hi
    rw [hr' i hi]
    have := W_bool f.reverse (B+1) (B+D-i)
    omega
  · right
    have hh : W f.reverse (B+1) (B+D-C)=1 :=
      (W_seg (by omega)).mpr fun _ hi hj => bit_block hu (by simp [Z];omega) (by simp [Z];omega)
    rw [hr' _ (Nat.le_refl _),hh]
    decide

theorem finish (hp : BParams A B C D) (m : Depth.Mixed α β A B C D w f k)
    (va : Valid α) (vb : Valid β) (hr : (decode w).Perm (decode f))
    (hc : (decode (dual w)).Perm (decode (dual f))) (_hk : k=B+C)
    (ew : w = preL C (B-1) ++ (O (D-C) ++ Z (A-B)) ++ Q.reverse)
    (ef : f = preL C (B-1) ++ T ++ Q.reverse)
    (hcase : (Q=Z 1 ++ O C ++ Z (B-1) ∧ T=Z (A-B) ++ O (D-C)) ∨
      (Q=Z B ++ O C ∧ 0 < runLength true T.reverse) ∨
      (A-B=1 ∧ 2≤D-C ∧ T=Z 1 ++ O (D-C))) : D=C+1 ∧ BRows α β A B C D := by
  rcases hcase with ⟨hq,ht⟩|⟨hq,ht⟩|⟨ha,hb,ht⟩
  · exact ⟨first_b (Mixed.left_of hp m).toFrame ew ef hq ht, family hp m va vb ew ef hq ht⟩
  · exact (second_bad hp m hr hc ew ef hq ht).elim
  · exact (narrow_bad (Mixed.left_of hp m).toFrame ew ef ha hb ht).elim

end Tom41.At
