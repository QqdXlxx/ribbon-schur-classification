import Tom41.Align

/-!
# Detecting a long part of a coarsening

Each retained occurrence of the part m has a unique total weight i
before it. Grouping by i gives the boundary identity without a
polynomial ring, including multiplicities when the marked part repeats.
-/
namespace Tom41.Align
open Cut Tableaux Endpoints
open Tableaux.HIndep hiding sign

def Slot (s : Row) (m i : Nat) : Prop :=
  ∃ a b, s = a ++ m :: b ∧ a.sum = i

open Classical in
noncomputable def occ (s : Row) (m i : Nat) : Int := if Slot s m i then 1 else 0

theorem slot_cons (a m i : Nat) (s : Row) :
    Slot (a::s) m i ↔ (a=m ∧ i=0) ∨ (a≤i ∧ Slot s m (i-a)) := by
  constructor
  · rintro ⟨_|⟨u,v⟩,b,e,h⟩
    · simp at e h
      exact .inl ⟨e.1,h.symm⟩
    · simp at e h
      exact .inr ⟨by omega,v,b,e.2,by omega⟩
  · rintro (⟨rfl,rfl⟩|⟨ha,p,b,rfl,h⟩)
    · exact ⟨[],s,rfl,rfl⟩
    · exact ⟨a::p,b,rfl,by simp; omega⟩

theorem occ_cons {a : Nat} (ha : 0<a) (m i : Nat) (s : Row) :
    occ (a::s) m i = (if i=0 then if a=m then 1 else 0 else 0) +
      (if a ≤ i then occ s m (i-a) else 0) := by
  unfold occ
  rw [slot_cons]
  grind


theorem tot_append {X : Type} (s t : List X) (F : X → Int) :
    total (s++t) F = total s F + total t F := by simp [total]

theorem tot_map {X Y : Type} (s : List X) (f : X → Y) (F : Y → Int) :
    total (s.map f) F = total s (fun i => F (f i)) := by simp [total,Function.comp_def]

theorem occ_count {s : Row} (hs : ∀ a ∈ s, 0<a) {m k : Nat}
    (hk : s.sum ≤ k+m) : total (List.range (k+1)) (occ s m) = s.count m := by
  induction s generalizing k with
  | nil =>
    simp only [List.count_nil,Int.natCast_zero]
    exact tot_zero (by intro i _; simp [occ,Slot])
  | cons a s ih =>
    have ha := hs a (by simp)
    rw [show occ (a::s) m = _ from funext (fun i => occ_cons ha m i s),tot_add,
      tot_single]
    have hc : total (List.range (k+1)) (fun i => if a≤i then occ s m (i-a) else 0) =
        s.count m := by
      have ht : ∀ b ∈ s, 0<b := fun b hb => hs b (by simp [hb])
      simp only [List.sum_cons] at hk
      by_cases h : a ≤ k
      · rw [show k+1 = a + (k-a+1) by omega, List.range_add,tot_append,tot_map,
          tot_zero (xs:=List.range a) (by
            intro i hi
            simp [Nat.not_le_of_lt (List.mem_range.mp hi)]), Int.zero_add]
        simp only [Nat.le_add_right,ite_true,Nat.add_sub_cancel_left]
        exact ih ht (by omega)
      · have hn : m ∉ s := by
          intro he
          obtain ⟨p,q,e⟩ := List.append_of_mem he
          rw [e,List.sum_append,List.sum_cons] at hk
          omega
        rw [List.count_eq_zero_of_not_mem hn,Int.natCast_zero]
        apply tot_zero
        intro i hi
        have := List.mem_range.mp hi
        exact ite_eq_right (by omega)
    rw [hc]
    by_cases h : a=m
    · simp [h,Int.add_comm]
    · simp [h,List.count_cons_of_ne h]

def Sym (F : Row → Int) := ∀ u v : Row, u.Perm v → F u = F v

def deltaTest (m : Nat) (F : Row → Int) (s : Row) : Int :=
  F s * s.count m

theorem sym_delta {F : Row → Int} (h : Sym F) (m : Nat) : Sym (deltaTest m F) := by
  intro u v p
  rw [deltaTest,deltaTest,h _ _ p,p.count_eq m]

noncomputable def piece (v : Word) (F : Row → Int) (m i : Nat) : Int :=
  total (cutSubsets v) (fun u => sign u * F (decode u) * occ (decode u) m i)

theorem chi_total (v : Word) (F : Row → Int) :
    testChi F v = total (cutSubsets v) (fun u => sign u * F (decode u)) := by
  change sign v * total (cutSubsets v) (fun u => ribbonCoeff v u * F (decode u)) = _
  rw [←tot_mul]
  apply tot_congr
  intro u hu
  have he : ribbonCoeff v u = sign v * sign u := by
    simp [ribbonCoeff,chiCoeff,mem_cutSubsets.mp hu,sign]
  rcases sign_cases v with h|h <;> simp [he,h,Int.neg_mul]

theorem boundary (v : Word) (F : Row → Int) {m k : Nat} (he : v.length+1 = k+m) :
    testChi (deltaTest m F) v = total (List.range (k+1)) (piece v F m) := by
  rw [chi_total]
  unfold piece
  rw [tot_swap]
  apply tot_congr
  intro u hu
  have hl := ((mask_iff v u).mp (mem_cutSubsets.mp hu)).1
  rw [tot_mul,occ_count (decode_valid u).2 (by rw [decode_sum];omega)]
  exact (Int.mul_assoc _ _ _).symm


def left (a : Row) : Word := if a = [] then [] else word a ++ [true]

theorem left_length {a : Row} (ha : ∀ b ∈ a, 0 < b) : (left a).length = a.sum := by
  by_cases e : a = []
  · simp [e,left]
  simpa [left,e] using word_size ⟨e,ha⟩

theorem left_count {a : Row} (ha : ∀ b ∈ a, 0 < b) : (left a).count true = a.length := by
  by_cases e : a = []
  · simp [e,left]
  simpa [left,e] using word_cuts ⟨e,ha⟩

theorem word_slot {m : Nat} (a b : Row) :
    word (a ++ m :: b) = left a ++ List.replicate (m-1) false ++ (left b.reverse).reverse := by
  have aux : word (m::b) = List.replicate (m-1) false ++ (left b.reverse).reverse := by
    by_cases h : b = []
    · simp [h,left,word]
    rw [left,ite_eq_right (by simpa),List.reverse_append,word_reverse,List.reverse_reverse]
    cases b <;> simp_all [word]
  by_cases h : a = []
  · simpa [h,left] using aux
  rw [word_append h (by simp),aux]
  simp [left,h]

def Cap (w : Word) (a : Row) := mask (w.take a.sum) (left a) = true

theorem mask_pre {w a b : Word} (hl : w.length = a.length + b.length) :
    mask w (a++b) = (mask (w.take a.length) a && mask (w.drop a.length) b) := by
  conv => lhs; lhs; rw [← List.take_append_drop a.length w]
  rw [mask_append (by simp; omega)]

theorem mask_zeros {v : Word} (n : Nat) (hv : v.length = n) :
    mask v (List.replicate n false) = true := by
  apply (mask_iff _ _).mpr
  refine ⟨by simp [hv],?_⟩
  intro i hi
  simp [List.getElem?_replicate] at hi

theorem slot_mask {w : Word} {a b : Row} {m : Nat} (hm : 0<m)
    (ha : ∀ d ∈ a, 0<d) (hb : ∀ d ∈ b, 0<d)
    (hs : w.length + 1 = a.sum + m + b.sum) :
    mask w (word (a ++ m :: b)) = true ↔ Cap w a ∧ Cap w.reverse b.reverse := by
  have lh := left_length ha
  have rh := left_length (a:=b.reverse) (by simpa)
  rw [List.sum_reverse] at rh
  have hl : w.length = (left a).length +
      (List.replicate (m-1) false ++ (left b.reverse).reverse).length := by
    simp; omega
  have hr : (w.drop (left a).length).reverse.length =
      (left b.reverse).length + (List.replicate (m-1) false).length := by simp; omega
  rw [word_slot,List.append_assoc,mask_pre hl,←mask_reverse (w.drop _) _,
    List.reverse_append,List.reverse_reverse,List.reverse_replicate,mask_pre hr,
    mask_zeros _ (by simp;omega)]
  have hdrop : ((w.drop (left a).length).reverse.take (left b.reverse).length) =
      w.reverse.take b.sum := by
    rw [List.reverse_drop,List.take_take,rh,Nat.min_eq_left (by omega)]
  rw [hdrop]
  simp [Cap,lh]


def depth (w : Word) (i : Nat) := (w.take i).count true

theorem mask_le {s t : Word} (h : mask s t = true) :
    t.count true ≤ s.count true ∧ (t.count true = s.count true → t = s) := by
  induction s generalizing t with
  | nil => cases t <;> simp_all [mask]
  | cons x s ih =>
    cases t with
    | nil => simp [mask] at h
    | cons y t =>
      rw [mask,Bool.and_eq_true] at h
      obtain ⟨hl,he⟩ := ih h.2
      cases x <;> cases y <;> simp at h ⊢ <;> grind

theorem Cap.le {w : Word} {a : Row} (h : Cap w a) (ha : ∀ d ∈ a, 0<d) :
    a.length ≤ depth w a.sum ∧
    (a.length = depth w a.sum → left a = w.take a.sum) := by
  simpa [left_count ha,depth] using mask_le h

theorem Cap.cut {w : Word} {a : Row} (h : Cap w a) (ha : ∀ d ∈ a, 0<d)
    (hi : 0 < a.sum) : bit w a.sum = 1 := by
  have hn : a ≠ [] := by rintro e; simp [e] at hi
  have hs := word_size ⟨hn,ha⟩
  have ht := ((mask_iff _ _).mp h).2 (a.sum-1) (by
    simp [left,hn,show a.sum-1 = (word a).length by omega])
  rw [List.getElem?_take,ite_eq_left (by omega)] at ht
  simp [bit,ht,show a.sum ≠ 0 by omega]

structure Witness (v u : Word) (m i j : Nat) (a b : Row) : Prop where
  eq : decode u = a ++ m :: b
  ha : ∀ d ∈ a, 0<d
  hb : ∀ d ∈ b, 0<d
  sa : a.sum = i
  sb : b.sum = j
  L : Cap v a
  R : Cap v.reverse b.reverse

theorem witness {v u : Word} {m i j : Nat} (hm : 0<m)
    (hs : v.length + 1 = i + m + j) (hu : u ∈ cutSubsets v)
    (he : Slot (decode u) m i) : ∃ a b, Witness v u m i j a b := by
  obtain ⟨a,b,e,ea⟩ := he
  have ha : ∀ d ∈ a, 0<d := fun d hd => (decode_valid u).2 d (by simp [e,hd])
  have hb : ∀ d ∈ b, 0<d := fun d hd => (decode_valid u).2 d (by simp [e,hd])
  have huv := mem_cutSubsets.mp hu
  have hu' := ((mask_iff _ _).mp huv).1
  have su := decode_sum u
  rw [e,List.sum_append,List.sum_cons] at su
  rw [←word_decode u,e,slot_mask hm ha hb (by omega)] at huv
  exact ⟨a,b,e,ha,hb,ea,by omega,huv.1,huv.2⟩

namespace Witness
variable {v u : Word} {m i j : Nat} {a b : Row} (h : Witness v u m i j a b)
include h

theorem cut : (0<i → bit v i = 1) ∧ (0<j → bit v.reverse j = 1) := by
  constructor
  · rw [←h.sa]; exact h.L.cut h.ha
  · rw [←h.sb,←List.sum_reverse]
    exact h.R.cut (by simpa using h.hb)

theorem le : (decode u).length ≤ depth v i + depth v.reverse j + 1 ∧
    ((decode u).length = depth v i + depth v.reverse j + 1 →
    left a = v.take i ∧ left b.reverse = v.reverse.take j) := by
  have hl := h.L.le h.ha
  have hr := h.R.le (by simpa using h.hb)
  rw [List.length_reverse,List.sum_reverse,h.sb] at hr
  rw [h.sa] at hl
  rw [h.eq,List.length_append,List.length_cons]
  exact ⟨by omega,fun e => ⟨hl.2 (by omega),hr.2 (by omega)⟩⟩

theorem mem {v' : Word} (hm : 0<m) (hs : v'.length+1=i+m+j)
    (e₁ : v.take i = v'.take i) (e₂ : v.reverse.take j = v'.reverse.take j) :
    u ∈ cutSubsets v' := by
  have h₁ := h.L
  have h₂ := h.R
  rw [mem_cutSubsets,←word_decode u,h.eq,slot_mask hm h.ha h.hb (by rw [h.sa,h.sb,hs])]
  unfold Cap at *
  rw [h.sa,e₁] at h₁
  rw [List.sum_reverse,h.sb,e₂] at h₂
  rwa [h.sa,List.sum_reverse,h.sb,and_iff_right h₁]
end Witness


theorem tot_agree {X : Type} [DecidableEq X] {xs ys : List X} {F : X → Int}
    (hx : xs.Nodup) (hy : ys.Nodup)
    (hxy : ∀ i ∈ xs, F i ≠ 0 → i ∈ ys) (hyx : ∀ i ∈ ys, F i ≠ 0 → i ∈ xs) :
    total xs F = total ys F := by
  have aux {s t : List X} (ht : t.Nodup) (h : ∀ i ∈ s, F i ≠ 0 → i ∈ t) :
      total s F = total s (fun i => total t (fun j => if i=j then F i else 0)) := by
    apply tot_congr
    intro i hi
    by_cases e : F i = 0
    · rw [e]; exact (tot_zero (fun _ _ => by simp)).symm
    rw [tot_at ht (h _ hi e) (fun j _ hn => ite_eq_right (Ne.symm hn)),ite_eq_left rfl]
  rw [aux hy hxy,aux hx hyx,tot_swap]
  apply tot_congr; intro i _
  apply tot_congr; intro j _
  by_cases h : i=j
  · simp [h]
  simp [h,Ne.symm h]

theorem piece_eq {v w : Word} {m i j : Nat} (F : Row → Int) (hm : 0<m)
    (hs : v.length+1=i+m+j) (ht : w.length+1=i+m+j)
    (e₁ : v.take i = w.take i) (e₂ : v.reverse.take j = w.reverse.take j) :
    piece v F m i = piece w F m i := by
  apply tot_agree (cutSubsets_nodup v) (cutSubsets_nodup w)
  · intro u hu he
    by_cases e : Slot (decode u) m i
    · obtain ⟨a,b,h⟩ := witness hm hs hu e
      exact h.mem hm ht e₁ e₂
    · simp [occ,e] at he
  · intro u hu he
    by_cases e : Slot (decode u) m i
    · obtain ⟨a,b,h⟩ := witness hm ht hu e
      exact h.mem hm hs e₁.symm e₂.symm
    · simp [occ,e] at he

theorem piece_vanish {v : Word} {m i j : Nat} {F : Row → Int}
    (hm : 0<m) (hs : v.length+1=i+m+j)
    (hz : ∀ u a b, Witness v u m i j a b → F (decode u) = 0) :
    piece v F m i = 0 := by
  apply tot_zero
  intro u hu
  by_cases e : Slot (decode u) m i
  · obtain ⟨a,b,h⟩ := witness hm hs hu e
    simp [hz u a b h]
  · simp [occ,e]

theorem piece_none {v : Word} {m i j : Nat} (F : Row → Int)
    (hm : 0<m) (hs : v.length+1=i+m+j)
    (hz : (0<i ∧ bit v i = 0) ∨ (0<j ∧ bit v.reverse j = 0)) : piece v F m i = 0 := by
  apply piece_vanish hm hs
  intro u a b h
  have := h.cut
  omega

structure Top (v : Word) (i : Nat) (a : Row) : Prop where
  pos : ∀ d ∈ a, 0<d
  size : a.sum = i
  eq : left a = v.take i

theorem Top.len {v : Word} {i : Nat} {a : Row} (h : Top v i a) :
    a.length = depth v i := by rw [←left_count h.pos,h.eq];rfl

theorem top_zero (v : Word) : Top v 0 [] := ⟨by simp,rfl,rfl⟩

theorem top_of_cut {v : Word} {i : Nat} (hi : 0<i) (h : bit v i = 1) :
    Top v i (decode (v.take (i-1))) := by
  have e : v[i-1]? = some true := by simpa [bit,Nat.ne_of_gt hi] using h
  obtain ⟨hl,_⟩ := List.getElem?_eq_some_iff.mp e
  refine ⟨(decode_valid _).2,?_,?_⟩
  · rw [decode_sum,List.length_take]; omega
  · rw [left,ite_eq_right (decode_valid _).1,word_decode]
    conv => rhs; rw [←Nat.sub_add_cancel hi]
    rw [List.take_add_one]
    simp [e]

theorem left_injective {a b : Row} (ha : ∀ d ∈ a, 0<d) (hb : ∀ d ∈ b, 0<d)
    (h : left a = left b) : a = b := by
  by_cases e : a=[]
  · have := left_count hb
    rw [←h,left_count ha,e] at this
    simpa [e] using this.symm
  by_cases f : b=[]
  · have := left_count ha
    rw [h,left_count hb,f] at this
    simpa [f] using this.symm
  exact word_injective ⟨e,ha⟩ ⟨f,hb⟩ (by simpa [left,e,f] using h)


def Hom (F : Row → Int) (n : Nat) : Prop := ∀ s : Row, s.length ≠ n → F s = 0

theorem piece_low {v : Word} {m i j n : Nat} {F : Row → Int}
    (hm : 0<m) (hs : v.length+1=i+m+j) (hf : Hom F n)
    (hl : depth v i + depth v.reverse j + 1 < n) : piece v F m i = 0 := by
  apply piece_vanish hm hs
  intro u a b h
  exact hf _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt h.le.1 hl))

theorem piece_top {v : Word} {m i j : Nat} {F : Row → Int} {a b : Row}
    (hm : 0<m) (hs : v.length+1=i+m+j)
    (hl : Top v i a) (hr : Top v.reverse j b)
    (hf : Hom F (depth v i + depth v.reverse j + 1)) :
    piece v F m i = (-1:Int)^(depth v i + depth v.reverse j) * F (a ++ m :: b.reverse) := by
  have hb : ∀ d ∈ b.reverse, 0<d := by simpa using hr.pos
  have hv : Valid (a++m::b.reverse) := by
    refine ⟨by simp,?_⟩
    intro d hd
    rcases List.mem_append.mp hd with h|h
    · exact hl.pos d h
    rcases List.mem_cons.mp h with rfl|h
    · exact hm
    exact hb _ h
  let u := word (a++m::b.reverse)
  have hu : u ∈ cutSubsets v := by
    rw [mem_cutSubsets,slot_mask hm hl.pos hb (by rw [hl.size,List.sum_reverse,hr.size,hs])]
    unfold Cap
    rw [List.reverse_reverse,hl.eq,hr.eq,hl.size,hr.size]
    simp [mask_iff]
  unfold piece
  rw [tot_at (cutSubsets_nodup v) hu]
  · have he : decode u = a++m::b.reverse := decode_word hv
    have hx : u.count true = depth v i + depth v.reverse j := by
      have h := decode_length u
      rw [he,List.length_append,List.length_cons,List.length_reverse,hl.len,hr.len] at h
      omega
    simp [occ,sign,hx,he,show Slot (a++m::b.reverse) m i from ⟨a,b.reverse,rfl,hl.size⟩]
  · intro t ht hn
    by_cases e : Slot (decode t) m i
    · obtain ⟨a',b',h⟩ := witness hm hs ht e
      by_cases he : (decode t).length = depth v i + depth v.reverse j + 1
      · obtain ⟨ea,eb⟩ := h.le.2 he
        have ha' := left_injective h.ha hl.pos (ea.trans hl.eq.symm)
        have hb' := left_injective (a:=b'.reverse) (by simpa using h.hb) hr.pos
          (eb.trans hr.eq.symm)
        apply False.elim
        apply hn
        have br : b' = b.reverse := by simpa using congrArg List.reverse hb'
        rw [←word_decode t,h.eq,ha',br]
      · simp [hf _ he]
    · simp [occ,e]


def exactDegree (n : Nat) (s : Row) : Int := if s.length = n then 1 else 0

theorem exact_sym (n : Nat) : Sym (exactDegree n) := by
  intro u v p; simp [exactDegree,p.length_eq]

theorem exact_hom (n : Nat) : Hom (exactDegree n) n :=
  fun _ h => ite_eq_right h

theorem total_sub {X : Type} (s : List X) (f g : X → Int) :
    total s (fun x => f x - g x) = total s f - total s g := by
  simp only [Int.sub_eq_add_neg,tot_add,tot_neg]

noncomputable def excess (w f u v : Word) (F : Row → Int) (m i : Nat) :=
  (piece w F m i - piece f F m i) - (piece u F m i - piece v F m i)

theorem border {w f u v : Word} (h : Comparison w f u v)
    {m k : Nat} (he : w.length+1=k+m) {F : Row → Int} (hf : Sym F) :
    total (List.range (k+1)) (excess w f u v F m) = 0 := by
  have e := h.eq _ (sym_delta hf m)
  rw [boundary w F he,boundary f F (by rw [h.fw,he] : f.length+1=k+m),
    boundary u F (by rw [h.uw,he] : u.length+1=k+m),
    boundary v F (by rw [h.vw,he] : v.length+1=k+m)] at e
  unfold excess
  rw [total_sub,total_sub,total_sub,e,Int.sub_self]

theorem border_two {w f u v : Word} (h : Comparison w f u v)
    {m k l : Nat} (he : w.length+1=k+m) (hl : l < k)
    {F : Row → Int} (hf : Sym F)
    (hz : ∀ i, i < k → i ≠ l → excess w f u v F m i = 0) :
    excess w f u v F m l + excess w f u v F m k = 0 := by
  have e := border h he hf
  rw [List.range_succ,tot_append,tot_cons,tot_nil,Int.add_zero,
    tot_at List.nodup_range (List.mem_range.mpr hl)
      (fun i hi => hz i (List.mem_range.mp hi))] at e
  exact e

theorem border_three {w f u v : Word} (h : Comparison w f u v)
    {m k l : Nat} (he : w.length+1=k+m) (hl : l < k) (hp : 0 < l)
    {F : Row → Int} (hf : Sym F)
    (hz : ∀ i, i < k → 0 < i → i ≠ l → excess w f u v F m i = 0) :
    excess w f u v F m 0 + excess w f u v F m l + excess w f u v F m k = 0 := by
  have e := border h he hf
  let g := excess w f u v F m
  have eq : total (List.range k) g = g 0 + g l := by
    have eg : total (List.range k) g = total (List.range k)
        (fun i => (if i=0 then g 0 else 0) + (if i=l then g l else 0)) := by
      apply tot_congr
      intro i hi
      by_cases a : i=0
      · simp [a,Nat.ne_of_lt hp]
      by_cases b : i=l
      · simp [b,Nat.ne_of_gt hp]
      simp [a,b,g,hz i (List.mem_range.mp hi) (by omega) b]
    rw [eg,tot_add,tot_single,tot_single,ite_eq_left (by omega),ite_eq_left hl]
  rw [List.range_succ,tot_append,tot_cons,tot_nil,Int.add_zero,eq] at e
  exact e

end Tom41.Align
