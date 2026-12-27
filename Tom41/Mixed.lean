import Tom41.AlignMark

/-! Two non-singleton parts, including their multiplicities. -/
namespace Tom41.Mixed
open Cut Tableaux Tableaux.Diagram Families Duality Endpoints Depth
open Tableaux.HIndep hiding sign

theorem splitChi (w : Word) (F : Row → Int) :
    testChi F (true::w) = testChi F (false::w) - testChi (fun s => F (1::s)) w := by
  simp only [Align.chi_total,cutSubsets,Align.tot_append,Align.tot_map,decode]
  have hs (v : Word) : sign (true::v) = -sign v := by simp [sign,Int.pow_succ]
  simp only [hs,Int.neg_mul,tot_neg]
  rw [Int.add_comm,Int.sub_eq_add_neg]

theorem probe_succ (i j n : Nat) (s : Row) : probe i j (n+1) (1::s) = probe i j n s := by
  have e : (bridge i j (n+1)).Perm (1::bridge i j n) := by
    simpa [bridge,ones,List.replicate_succ] using
      List.Perm.swap 1 i (ones n ++ [j])
  have a : (1::s).Perm (bridge i j (n+1)) ↔ s.Perm (bridge i j n) :=
    ⟨fun p => (p.trans e).cons_inv,fun p => (p.cons 1).trans e.symm⟩
  simp only [probe,a]

noncomputable def W (w : Word) (a b : Nat) : Int :=
  if a ≤ b then I w a (b+1-a) else 0

theorem W_one (w : Word) (a : Nat) : W w a a = bit w a := by
  have h : Segment w a (a+1-a) ↔ bit w a = 1 :=
    ⟨fun e => e a (by omega) (by omega), fun e x hx hy => by rwa [show x = a by omega]⟩
  have e := bit_bool w a
  unfold W I; split
  · split
    · rename_i u;exact (h.mp u).symm
    · rename_i u;exact (e.resolve_right (mt h.mpr u)).symm
  · omega

theorem W_congr {w f : Word} {a b : Nat}
    (h : ∀ i, a ≤ i → i ≤ b → bit w i = bit f i) : W w a b = W f a b := by
  unfold W
  split
  · have e : Segment w a (b+1-a) ↔ Segment f a (b+1-a) := by
      unfold Segment
      constructor <;> intro u i hi hj
      · rw [← h i hi (by omega)];exact u i hi hj
      · rw [h i hi (by omega)];exact u i hi hj
    unfold I; split <;> split <;> grind
  · rfl

theorem W_seg {w : Word} {a b : Nat} (h : a ≤ b) :
    W w a b = 1 ↔ ∀ i, a ≤ i → i ≤ b → bit w i = 1 := by
  unfold W I; split
  · split
    · rename_i he;exact iff_of_true rfl (fun i hi hj => he i hi (by omega))
    · rename_i he;exact iff_of_false (by decide) (fun e => he fun i hi hj => e i hi (by omega))
  · omega

theorem W_bool (w : Word) (a b : Nat) : W w a b = 0 ∨ W w a b = 1 := by
  unfold W I
  split
  · split <;> simp
  · simp

theorem W_zero {w : Word} {a b i : Nat} (ha : a ≤ i) (hb : i ≤ b) (e : bit w i = 0) :
    W w a b = 0 := by
  rcases W_bool w a b with h|h
  · exact h
  · have := (W_seg (by omega)).mp h i ha hb;omega

theorem bit_cons (w : Word) (c : Bool) {i : Nat} (hi : 0 < i) :
    bit (c::w) (i+1) = bit w i := by
  cases i with
  | zero => omega
  | succ j => simp [bit]

theorem bit_end (w : Word) (c : Bool) {i : Nat} (hi : i ≤ w.length) :
    bit (w++[c]) i = bit w i := by
  by_cases h : i = 0
  · simp [bit,h]
  · simp [bit,List.getElem?_append,show i-1 < w.length by omega]

theorem W_cons (w : Word) (c : Bool) {a b : Nat} (ha : 0<a) :
    W (c::w) (a+1) (b+1) = W w a b := by
  by_cases h : a ≤ b
  · have t : W (c::w) (a+1) (b+1) = 1 ↔ W w a b = 1 := by
      rw [W_seg (by omega),W_seg h]
      constructor
      · intro e i hi hj;rw [← bit_cons w c (by omega : 0<i)]; exact e _ (by omega) (by omega)
      · intro e i hi hj;cases i with
        | zero => omega
        | succ i => rw [bit_cons _ _ (by omega)];exact e _ (by omega) (by omega)
    have := W_bool (c::w) (a+1) (b+1)
    have := W_bool w a b
    omega
  · simp [W,h]

noncomputable def intervals (w : Word) (a b t : Nat) : Int :=
  W w (a+t) b + W w.reverse a (b-t)

theorem W_end (w : Word) (c : Bool) {a b : Nat} (h : b ≤ w.length) :
    W (w++[c]) a b = W w a b :=
  W_congr fun _ _ hi => bit_end w c (by omega)

theorem eval_zero {w : Word} (h : Cut.Ends w false false)
    {i j n : Nat} (hi : 2≤i) (hj : 2≤j) (hl : w.length+1=i+n+j) :
    testChi (probe i j n) w = (-1:Int)^(n+1) * intervals w i (i+n) 0 := by
  rw [testChi_probe h hi hj hl]
  simp [intervals,W,segments,show i+n+1-i=n+1 by omega]

theorem end_tail {c : Bool} {w : Word} (h : last (c::w) = false) : last w = false := by
  unfold last first at *
  rw [List.reverse_cons] at h
  cases e : w.reverse <;> rw [e] at h <;> exact (by first | rfl | exact h)

theorem probe_formula {w : Word} (h : last w = false)
    {i j n : Nat} (hi : 2≤i) (hj : 2≤j) (hl : w.length+1=i+n+j) :
    testChi (probe i j n) w =
      (-1:Int)^(n+1) * total (List.range (p w+1)) (intervals w i (i+n)) := by
  induction n generalizing w with
  | zero =>
    rw [Nat.add_zero] at hl
    simp only [Nat.add_zero] at hl
    rw [Depth.labelled_pair _ (by omega) (by omega),quadratic_eq (by omega) (by omega) hl]
    rw [tot_at List.nodup_range (x:=0) (by simp)]
    · simp [intervals,W_one];omega
    · intro x _ hx
      simp [intervals,W,show ¬i+x≤i by omega,show ¬i≤i-x by omega]
  | succ n ih =>
    cases w with
    | nil => simp at hl;omega
    | cons c w =>
      simp only [List.length_cons] at hl
      cases c with
      | false =>
        rw [eval_zero ⟨rfl,h⟩ hi hj hl]
        simp [p,runLength]
      | true =>
        have hw : w ≠ [] := by rintro rfl; simp at hl;omega
        have he : last (false::w) = false := by
          unfold last first at *
          rw [List.reverse_cons] at *
          cases e : w.reverse <;> simp_all
        rw [splitChi,eval_zero ⟨rfl,he⟩ hi hj hl,show (fun s => probe i j (n+1) (1::s)) =
          probe i j n from funext (probe_succ i j n),ih (end_tail h) (by omega)]
        have e0 : intervals (false::w) i (i+(n+1)) 0 =
            intervals (true::w) i (i+(n+1)) 0 := by
          simp only [intervals,Nat.add_zero,Nat.sub_zero,List.reverse_cons,
            W_end _ _ (by simp;omega : i+(n+1) ≤ w.reverse.length)]
          rw [show i = i-1+1 by omega, Nat.add_right_comm (i-1) 1 (n+1),
            W_cons _ _ (by omega), W_cons _ _ (by omega)]
        have es (t : Nat) : intervals (true::w) i (i+(n+1)) (1+t) =
            intervals w i (i+n) t := by
          simp only [intervals,List.reverse_cons]
          rw [show i+(1+t)=i+t+1 by omega, show i+(n+1)=i+n+1 by omega,
            W_cons _ _ (by omega), show i+n+1-(1+t)=i+n-t by omega,
            W_end _ _ (by simp;omega)]
        rw [show p (true::w) = p w+1 by simp [p,runLength],
          show p w+1+1 = 1+(p w+1) by omega,@List.range_add 1 (p w+1),Align.tot_append,Align.tot_map]
        simp only [e0,es,List.range_one,tot_cons,tot_nil,Int.add_zero]
        rw [Int.mul_add,Int.pow_succ (-1:Int) (n+1),Int.mul_neg,Int.mul_one,Int.neg_mul]
        simp only [Int.neg_mul,Int.sub_eq_add_neg]

structure Frame (w f : Word) (A B C D : Nat) : Prop where
  par : BParams A B C D
  cmp : Compare w f (reference A B D C) (reference A B C D)
  ew : Cut.Ends w true false
  ef : Cut.Ends f true false
  ep : p w = p f
  pos : 0 < p w

variable {w f : Word} {A B C D a b : Nat}
theorem tot_sub {X : Type} (l : List X) (f g : X → Int) :
    total l (fun t => f t - g t) = total l f - total l g := by
  simp only [Int.sub_eq_add_neg,tot_add,tot_neg]

noncomputable def diff (w f : Word) (a b : Nat) := W w a b - W f a b
noncomputable def L (w f : Word) (a b t : Nat) := diff w f (a+t) b
noncomputable def R' (w f : Word) (a b t : Nat) := diff w.reverse f.reverse a (b-t)
noncomputable def net (w f : Word) (a b : Nat) :=
  total (List.range (p w+1)) (L w f a b) + total (List.range (p w+1)) (R' w f a b)

namespace Frame
variable (h : Frame w f A B C D)
include h

theorem len : w.length+1 = A+B+C+D := by
  obtain ⟨hb,ha,_,_⟩ := h.par
  have e := ref_length (A:=A) (by omega) hb D C
  rw [h.cmp.uw] at e
  omega

theorem eval (ha : 2 ≤ a) (hab : a ≤ b) (hb : b < w.length) :
    net w f a b =
    diff (reference A B D C) (reference A B C D) a b +
    diff (reference B A C D) (reference B A D C) a b := by
  obtain ⟨hB,hA,hC,hD⟩ := h.par
  let j := w.length+1-b
  let n := b-a
  have hj : 2≤j := by unfold j;omega
  have hl : w.length+1 = a+n+j := by unfold n j;omega
  have e := h.cmp.eq _ (probe_perm a j n)
  rw [probe_formula h.ew.2 ha hj hl,probe_formula h.ef.2 ha hj (by rwa [h.cmp.fw]),
    eval_zero (ref_ends (by omega) hB D C) ha hj (by rwa [h.cmp.uw]),
    eval_zero (ref_ends (by omega) hB C D) ha hj (by rwa [h.cmp.vw]),
    ← Int.mul_sub,← Int.mul_sub,show a+n=b by unfold n;omega,←h.ep] at e
  have e' := Int.eq_of_mul_eq_mul_left (by apply Int.pow_ne_zero;decide : (-1:Int)^(n+1) ≠ 0) e
  have hs (z : Word) : total (List.range (p w+1)) (intervals z a b) =
      total (List.range (p w+1)) (fun t => W z (a+t) b) +
      total (List.range (p w+1)) (fun t => W z.reverse a (b-t)) := tot_add _ _ _
  rw [hs,hs] at e'
  simp only [intervals,Nat.add_zero,Nat.sub_zero,ref_reverse] at e'
  unfold net L R' diff
  rw [tot_sub,tot_sub]
  omega

end Frame

theorem ref_left {i : Nat} (hp : BParams A B C D) (hi : i < B+C) :
    bit (reference A B D C) i = bit (reference A B C D) i := by
  obtain ⟨hB,hA,hC,hD⟩ := hp
  have u := Align.ref_bit hB A D C i
  have v := Align.ref_bit hB A C D i
  have := bit_bool (reference A B D C) i
  have := bit_bool (reference A B C D) i
  omega

theorem ref_right {i : Nat} (hp : BParams A B C D) (hi : i ≤ B+C) :
    bit (reference B A C D) i = bit (reference B A D C) i := by
  obtain ⟨hB,hA,hC,hD⟩ := hp
  have ha : 2 ≤ A := by omega
  have u := Align.ref_bit ha B D C i
  have v := Align.ref_bit ha B C D i
  have := bit_bool (reference B A D C) i
  have := bit_bool (reference B A C D) i
  omega

theorem W_pair (w : Word) (a : Nat) :
    W w a (a+1) = bit w a * bit w (a+1) := by
  rcases bit_bool w a with e|e
  · rw [W_zero (Nat.le_refl _) (by omega) e,e,Int.zero_mul]
  rcases bit_bool w (a+1) with f|f
  · rw [W_zero (by omega) (Nat.le_refl _) f,f,Int.mul_zero]
  rw [e,f,Int.one_mul,W_seg (by omega)]
  intro i hi hj
  rcases show i=a ∨ i=a+1 by omega with rfl|rfl <;> assumption

theorem ref_pair {i : Nat} (hB : 2≤B) (hC : 1≤C) (hD : 1≤D) (A : Nat) :
    diff (reference A B D C) (reference A B C D) i (i+1) =
      bit (reference A B D C) i - bit (reference A B C D) i +
      (bit (reference A B D C) (i+1) - bit (reference A B C D) (i+1)) := by
  have u := Align.ref_bit hB A D C i
  have v := Align.ref_bit hB A C D i
  have u' := Align.ref_bit hB A D C (i+1)
  have v' := Align.ref_bit hB A C D (i+1)
  rw [diff,W_pair,W_pair]
  rcases bit_bool (reference A B D C) i with e|e <;>
    rcases bit_bool (reference A B C D) i with g|g <;>
    rcases bit_bool (reference A B D C) (i+1) with k|k <;>
    rcases bit_bool (reference A B C D) (i+1) with l|l <;>
    simp only [e,g,k,l] <;> omega

theorem tot_two {u : Nat} (hu : 0<u) {F : Nat → Int}
    (h : ∀ i, 2 ≤ i → F i = 0) :
    total (List.range (u+1)) F = F 0 + F 1 := by
  rw [show u+1=2+(u-1) by omega,@List.range_add 2 (u-1),Align.tot_append,Align.tot_map,
    tot_zero (xs:=List.range (u-1)) (by intro i _;exact h _ (by omega))]
  simp [show List.range 2 = [0,1] from rfl]

def fall (w : Word) (i : Nat) := bit w i * (1-bit w (i+1))
def back (w : Word) (i : Nat) := bit w.reverse (i+1) * (1-bit w.reverse i)

namespace Frame
variable (h : Frame w f A B C D)
include h
theorem early (ha : 2 ≤ a) (hab : a ≤ b) (hb : b < B+C) :
    net w f a b = 0 := by
  obtain ⟨hB,hA,hC,hD⟩ := h.par
  have := h.len
  rw [h.eval ha hab (by omega),diff,diff,
      W_congr (w:=reference A B D C) (f:=reference A B C D)
        (fun _ _ hi => ref_left h.par (by omega)),
      W_congr (w:=reference B A C D) (f:=reference B A D C)
        (fun _ _ hi => ref_right h.par (by omega))]
  omega

theorem final_eq (ha : 2 ≤ a) (hab : a ≤ B+C) :
    net w f a (B+C) = if B ≤ a then 1 else 0 := by
  obtain ⟨hB,hA,hC,hD⟩ := h.par
  have := h.len
  have hf := (bit_bool (reference A B C D) (B+C)).resolve_right
    (mt (Align.ref_bit hB A C D _).mp (by omega))
  rw [h.eval ha hab (by omega),diff,diff,
      W_congr (w:=reference B A C D) (f:=reference B A D C)
        (fun _ _ hi => ref_right h.par (by omega)), W_zero hab (Nat.le_refl _) hf]
  split
  · suffices W (reference A B D C) a (B+C) = 1 by omega
    exact (W_seg hab).mpr (fun i hi hj => (Align.ref_bit hB A D C i).mpr (by omega))
  · have e := (bit_bool (reference A B D C) a).resolve_right
      (mt (Align.ref_bit hB A D C _).mp (by omega))
    rw [W_zero (Nat.le_refl _) hab e];omega

theorem balance {i : Nat} (hi : 2 ≤ i) (hi' : i+1 < w.length) :
    fall w i + back w i = fall f i + back f i := by
  obtain ⟨hB,hA,hC,hD⟩ := h.par
  have e := h.eval hi (Nat.le_succ i) hi'
  rw [net, tot_two h.pos (F:=L w f i (i+1)) (by
        intro t ht; simp [L,diff,W,show ¬i+t≤i+1 by omega]),
      tot_two h.pos (F:=R' w f i (i+1)) (by
        intro t ht; simp [R',diff,W,show ¬i≤i+1-t by omega]),
      ref_pair hB hC (by omega),ref_pair (by omega) (by omega) hC] at e
  simp only [L,R',diff,Nat.add_zero,Nat.sub_zero,Nat.add_sub_cancel,W_pair,W_one] at e
  have p₁ := h.cmp.paired (show 0<i by omega) (by omega)
  have p₂ := h.cmp.paired (show 0<i+1 by omega) (by omega)
  simp only [ref_reverse] at p₁ p₂
  simp only [fall,back,Int.mul_sub,Int.mul_one]
  rw [Int.mul_comm (bit w.reverse (i+1)),Int.mul_comm (bit f.reverse (i+1))]
  omega

theorem same2 :
    bit w 2 = bit f 2 ∧ bit w.reverse 2 = bit f.reverse 2 := by
  have e (z : Word) (hz : Cut.Ends z true false) : bit z 2 = if 2 ≤ p z then 1 else 0 := by
    cases z with
    | nil => cases hz.1
    | cons c z =>
      have : c = true := hz.1
      subst c
      cases z with
      | nil => rfl
      | cons b t => cases b <;> simp [bit,p,runLength]
  have he := (h.cmp.first_change h.par).1 2 (by decide)
    (by obtain ⟨_,_,_,_⟩ := h.par;omega)
  have hs : bit w 2 = bit f 2 := by rw [e _ h.ew,e _ h.ef,h.ep]
  unfold SamePair at he;omega

omit h in
theorem back_eq {i : Nat} (hi : 0<i) (hi' : i < w.length) :
    back w i = fall w (w.length-i) := by
  rw [back,fall,bit_reverse _ _ hi (by omega),bit_reverse _ _ (by omega) (by omega),
    show w.length+1-(i+1)=w.length-i by omega,show w.length+1-i=w.length-i+1 by omega]

theorem drop10 {i : Nat} (hi : 0<i) (hi' : i < w.length) :
    fall w i - fall f i + fall w (w.length-i) - fall f (w.length-i) = 0 := by
  obtain ⟨hB,hA,hC,hD⟩ := h.par
  have := h.len
  have aux (j : Nat) (h₁ : 0<j) (h₂ : j+1<w.length) :
      fall w j + fall w (w.length-j) = fall f j + fall f (w.length-j) := by
    have hbf : back f j = fall f (w.length-j) := by
      rw [back,fall,bit_reverse _ _ h₁ (by rw [h.cmp.fw];omega),
          bit_reverse _ _ (by omega) (by rw [h.cmp.fw];omega),h.cmp.fw,
          show w.length+1-(j+1)=w.length-j by omega,show w.length+1-j=w.length-j+1 by omega]
    rw [←hbf,←back_eq h₁ (by omega)]
    by_cases h₃ : 2≤j
    · exact h.balance h₃ h₂
    have h₄ := h.same2
    have h₅ := (h.cmp.first_change h.par).1 1 (by decide) (by omega)
    have hf : bit w 1 = bit f 1 := (initial_bits (by decide) h.pos).trans
      (initial_bits (by decide) (by rw [←h.ep];exact h.pos)).symm
    have hr : bit w.reverse 1 = bit f.reverse 1 := by unfold SamePair at h₅;omega
    simp only [fall,back,show j=1 by omega, hf,hr,show 1+1=2 from rfl,h₄.1,h₄.2]
  by_cases hh : i+1<w.length
  · have := aux i hi hh;omega
  · have e := aux (w.length-i) (by omega) (by omega)
    rw [show w.length-(w.length-i)=i by omega] at e;omega
end Frame
end Tom41.Mixed
