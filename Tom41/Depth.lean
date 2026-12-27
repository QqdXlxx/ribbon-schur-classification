import Tom41.Endpoints
import Tom41.Conjugation

/-!
# The first change in a pair of bits

English manuscript B6 and M1. The labelled coefficient of h_x h_y
records the sum of the bits at depth x from the two ends, with no
restrictions on the two end letters. Compare with the second family
of Table 1 to determine the four exceptional depths.
-/
namespace Tom41.Depth

open Cut Tableaux Tableaux.Diagram Families Duality Endpoints
open Tableaux.HIndep (total tot_at tot_add tot_zero tot_congr)

private theorem pair_orders {x y : Nat} {s : Row} (h : s.Perm [x,y]) :
    s = [x,y] ∨ s = [y,x] := by
  cases s with
  | nil => simp at h
  | cons a s =>
    have ha : a ∈ [x,y] := h.mem_iff.mp (by simp)
    simp at ha
    rcases ha with rfl|rfl
    · exact Or.inl (congrArg (a :: ·) h.cons_inv.eq_singleton)
    · exact Or.inr (congrArg (a :: ·) (h.trans (List.Perm.swap a x [])).cons_inv.eq_singleton)

theorem probe_pair {x y : Nat} (hx : 0 < x) (hy : 0 < y) (v : Word) :
    probe x y 0 (decode v) = point v (word [x,y]) + point v (word [y,x]) := by
  have eq (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
      v = word [a,b] ↔ decode v = [a,b] := by
    constructor
    · intro h; rw [h,decode_word (by simp [Valid,ha,hb])]
    · intro h; rw [← h,word_decode]
  simp only [point,eq x y hx hy,eq y x hy hx]
  change (if (decode v).Perm [x,y] then (if x = y then (2:Int) else 1) else 0) = _
  by_cases h : (decode v).Perm [x,y]
  · rw [ite_eq_left h]
    rcases pair_orders h with e|e <;> rw [e] <;>
      by_cases h' : x = y <;> simp [h',Ne.symm]
  · have h₁ : decode v ≠ [x,y] := fun e => h (e ▸ List.Perm.refl _)
    have h₂ : decode v ≠ [y,x] := fun e => h (e ▸ List.Perm.swap _ _ [])
    simp [h,h₁,h₂]

theorem test_point (w u : Word) :
    total (cutSubsets w) (fun v => ribbonCoeff w v * point v u) = ribbonCoeff w u := by
  by_cases h : u ∈ cutSubsets w
  · rw [tot_at (cutSubsets_nodup _) h]
    · simp [point]
    · intro v _ hn; simp [point,hn]
  · have hm : mask w u ≠ true := fun he => h (mem_cutSubsets.mpr he)
    rw [tot_zero]
    · simp [ribbonCoeff,chiCoeff,hm]
    · intro v hv
      have hn : v ≠ u := by rintro rfl; contradiction
      simp [point,hn]

theorem labelled_pair (w : Word) {x y : Nat} (hx : 0 < x) (hy : 0 < y) :
    testChi (probe x y 0) w = quadratic w x y := by
  have e : testRibbon (probe x y 0) w = ribbonCoeff w (word [x,y]) + ribbonCoeff w (word [y,x]) := by
    rw [← test_point,← test_point,← tot_add]
    apply tot_congr
    intro v _
    rw [probe_pair hx hy,Int.mul_add]
  rw [testChi,e,ribbonCoeff,ribbonCoeff,quadratic]
  have s : (-1 : Int)^w.count true = sign w := rfl
  rw [s]
  rcases sign_cases w with h|h <;> simp [h,Int.neg_add]

structure Compare (w f u v : Word) : Prop where
  fw : f.length = w.length
  uw : u.length = w.length
  vw : v.length = w.length
  eq : ∀ g, (∀ s t : Row, s.Perm t → g s = g t) →
    testChi g w - testChi g f = testChi g u - testChi g v

theorem Compare.paired {w f u v : Word} (h : Compare w f u v)
    {x : Nat} (hx : 0 < x) (hy : x ≤ w.length) :
    bit w x + bit w.reverse x - (bit f x + bit f.reverse x) =
      bit u x + bit u.reverse x - (bit v x + bit v.reverse x) := by
  let y := w.length + 1 - x
  have h₁ : 0 < y := by unfold y; omega
  have h₂ : w.length+1 = x+y := by unfold y; omega
  have e := h.eq _ (probe_perm x y 0)
  simp only [labelled_pair _ hx h₁] at e
  rw [quadratic_eq hx h₁ h₂,quadratic_eq hx h₁ (by rwa [h.fw]),
    quadratic_eq hx h₁ (by rwa [h.uw]),quadratic_eq hx h₁ (by rwa [h.vw])] at e
  omega

theorem Compare.bit_difference {w f : Word} {A B C D : Nat}
    (h : Compare w f (reference A B D C) (reference A B C D))
    (hp : BParams A B C D) {x : Nat} (hx : 0 < x) (hy : x ≤ w.length) :
    bit w x + bit w.reverse x - (bit f x + bit f.reverse x) =
      atPos x (B+C) + atPos x (A+D) - atPos x (B+D) - atPos x (A+C) := by
  have hB := hp.1
  have hA : 2 ≤ A := Nat.le_trans hB (Nat.le_of_lt hp.2.1)
  have er := ref_ends hA hB D C
  have es := ref_ends hA hB C D
  have e : Comparison (reference A B D C) (reference A B C D)
      (reference A B D C) (reference A B C D) :=
    ⟨er,es,er,es,h.vw.trans h.uw.symm,rfl,h.vw.trans h.uw.symm,fun _ _ => rfl⟩
  exact (h.paired hx hy).trans (e.bit_difference hp hx (by rwa [h.uw]))


theorem comparison_of_sameDiff {α β γ δ : Row} (ha : Valid α) (hb : Valid β)
    (hg : Valid γ) (hd : Valid δ) (h : SameDiff α β γ δ)
    (hn : α.sum = γ.sum) (hn' : β.sum = γ.sum) (hn'' : δ.sum = γ.sum)
    (hl : γ.length = δ.length) :
    ∃ w f, Ordered α β (word δ) w f ∧ Compare w f (word δ) (word γ) := by
  have hw := same_length ha hb hg hd h hl
  have hs : sign (word α) = sign (word β) := by
    have h₁ := word_cuts ha
    have h₂ := word_cuts hb
    rw [sign,sign,show (word α).count true = (word β).count true by omega]
  have hr : sign (word γ) = sign (word δ) := by
    have h₁ := word_cuts hg
    have h₂ := word_cuts hd
    rw [sign,sign,show (word γ).count true = (word δ).count true by omega]
  have h₁ := word_size ha
  have h₂ := word_size hb
  have h₃ := word_size hg
  have h₄ := word_size hd
  by_cases e : sign (word α) = sign (word δ)
  · refine ⟨word β,word α,Or.inl ⟨e,rfl,rfl⟩,
      by omega,by omega,by omega,?_⟩
    intro g hg'
    have he := diff_test ha hb hg hd h _ hg'
    unfold testChi
    rw [← hs,e,hr,← Int.mul_sub,← Int.mul_sub]
    exact congrArg (sign (word δ) * ·) (by omega)
  · refine ⟨word α,word β,Or.inr ⟨e,rfl,rfl⟩,
      by omega,by omega,by omega,?_⟩
    intro g hg'
    have he := diff_test ha hb hg hd h _ hg'
    have eq : sign (word α) = - sign (word δ) := by
      have := sign_cases (word α)
      have := sign_cases (word δ)
      omega
    unfold testChi
    rw [← hs,eq,hr,← Int.mul_sub,← Int.mul_sub,Int.neg_mul,← Int.mul_neg]
    exact congrArg (sign (word δ) * ·) (by omega)



theorem reference_comparison {α β : Row} {A B C D : Nat}
    (he : TomNear α β (BShape A B C D)) (hp : BParams A B C D)
    (ha : Composition α) (hb : Composition β) :
    ∃ w f, Ordered α β (reference A B D C) w f ∧
      Compare w f (reference A B D C) (reference A B C D) := by
  have hB := hp.1
  have hA : 2 ≤ A := Nat.le_trans hB (Nat.le_of_lt hp.2.1)
  have hC := hp.2.2.1
  have hD : 0 < D := Nat.lt_trans hC hp.2.2.2
  have hg := shape_valid hA hB C D
  have hd := shape_valid hA hB D C
  have ref : TomNear (shape A B C D) (shape A B D C) (BShape A B C D) :=
    Giambelli.six_families hp hg.2 hd.2 (Or.inr (Or.inl ⟨Or.inl rfl,Or.inl rfl⟩))
  have h : SameDiff α β (shape A B C D) (shape A B D C) :=
    fun z => (he z).trans (ref z).symm
  have hn := equal_weights ((near_iff _ _ _).mp he)
  have hr := equal_weights ((near_iff _ _ _).mp ref)
  have hv : 0 < (BShape A B C D).sum := by simp [BShape]; omega
  have va : Valid α := ⟨by intro e; rw [← hn.1,e] at hv; simp at hv,ha⟩
  have vb : Valid β := ⟨by intro e; rw [← hn.2,e] at hv; simp at hv,hb⟩
  have ew := shape_word A B hD hC
  have ef := shape_word A B hC hD
  rw [← ew,← ef]
  apply comparison_of_sameDiff va vb hg hd h
  · exact hn.1.trans hr.1.symm
  · exact hn.2.trans hr.1.symm
  · exact hr.2.trans hr.1.symm
  · simp [shape,ones]
    omega

/-- Before depth K the sums of paired bits agree. At depth K exactly
one of the two bits changes. -/
theorem Compare.first_change {w f : Word} {A B C D : Nat}
    (h : Compare w f (reference A B D C) (reference A B C D))
    (hp : BParams A B C D) :
    (∀ x, 0 < x → x < B+C →
      SamePair (bit w x) (bit w.reverse x) (bit f x) (bit f.reverse x)) ∧
    ((bit w (B+C) = bit f (B+C) + 1 ∧ bit w.reverse (B+C) = bit f.reverse (B+C)) ∨
     (bit w (B+C) = bit f (B+C) ∧ bit w.reverse (B+C) = bit f.reverse (B+C) + 1)) := by
  have hB := hp.1
  have hA := hp.2.1
  have hC := hp.2.2.1
  have hD := hp.2.2.2
  have len := ref_length (A := A) (by omega) hB D C
  rw [h.uw] at len
  have e (x : Nat) (hx : 0 < x) (hy : x ≤ B+C) :
      bit w x + bit w.reverse x - (bit f x + bit f.reverse x) = atPos x (B+C) := by
    rw [h.bit_difference hp hx (by omega)]
    simp [atPos,show x ≠ A+D by omega,show x ≠ B+D by omega,show x ≠ A+C by omega]
  constructor
  · intro x hx hy
    have eq := e x hx (by omega)
    rw [atPos,ite_eq_right (by omega)] at eq
    have h₁ := bit_bool w x
    have h₂ := bit_bool w.reverse x
    have h₃ := bit_bool f x
    have h₄ := bit_bool f.reverse x
    unfold SamePair
    omega
  · have eq := e (B+C) (by omega) (by omega)
    rw [atPos,ite_eq_left rfl] at eq
    have h₁ := bit_bool w (B+C)
    have h₂ := bit_bool w.reverse (B+C)
    have h₃ := bit_bool f (B+C)
    have h₄ := bit_bool f.reverse (B+C)
    omega




/-- B6 in terms of the original tableau hypothesis, without restrictions
on either end of the words. -/
theorem first_change {α β : Row} {A B C D : Nat}
    (he : TomNear α β (BShape A B C D)) (hp : BParams A B C D)
    (ha : Composition α) (hb : Composition β) :
    ∃ w f, Ordered α β (reference A B D C) w f ∧
      Compare w f (reference A B D C) (reference A B C D) ∧
      (∀ x, 0 < x → x < B+C →
        SamePair (bit w x) (bit w.reverse x) (bit f x) (bit f.reverse x)) ∧
      ((bit w (B+C) = bit f (B+C) + 1 ∧ bit w.reverse (B+C) = bit f.reverse (B+C)) ∨
       (bit w (B+C) = bit f (B+C) ∧ bit w.reverse (B+C) = bit f.reverse (B+C) + 1)) := by
  obtain ⟨w,f,ho,h⟩ := reference_comparison he hp ha hb
  exact ⟨w,f,ho,h,h.first_change hp⟩

def runLength (b : Bool) (w : Word) := (w.takeWhile (· == b)).length

def p (w : Word) := runLength true w
def q (w : Word) := runLength false w.reverse

theorem run_empty {b : Bool} {w : Word} (h : first w ≠ b) :
    runLength b w = 0 := by
  cases w with
  | nil => rfl
  | cons a t =>
    change a ≠ b at h
    simp [runLength,h]

theorem run_positive {b : Bool} {w : Word} (hw : w ≠ []) (h : first w = b) :
    0 < runLength b w := by
  cases w with
  | nil => contradiction
  | cons a t =>
    change a = b at h
    simp [runLength,h]

theorem nonempty {w : Word} (h : Cut.Ends w true false) : w ≠ [] := by
  rintro rfl
  exact Bool.false_ne_true h.1

theorem initial_value {w : Word} {x : Nat} {b : Bool} (hx : x < runLength b w) :
    w[x]? = some b := by
  induction w generalizing x with
  | nil => simp [runLength] at hx
  | cons a t ih =>
    by_cases hab : a = b
    · subst a
      change x < runLength b (b :: t) at hx
      have h : runLength b (b :: t) = runLength b t + 1 := by
        simp [runLength]
      rw [h] at hx
      cases x with
      | zero => rfl
      | succ x => exact ih (by omega)
    · simp [runLength,hab] at hx

theorem initial_bits {w : Word} {x : Nat} (hx : 0 < x) (hp : x ≤ p w) :
    bit w x = 1 := by
  unfold p at hp
  simp [bit,show x ≠ 0 by omega,initial_value (b := true) (w := w) (x := x-1) (by omega)]

theorem final_bits {w : Word} {x : Nat} (hx : 0 < x) (hq : x ≤ q w) :
    bit w.reverse x = 0 := by
  unfold q at hq
  simp [bit,show x ≠ 0 by omega,
    initial_value (b := false) (w := w.reverse) (x := x-1) (by omega)]

theorem common_runs {α β : Row} {A B C D : Nat}
    (he : TomNear α β (BShape A B C D)) (hp : BParams A B C D)
    (va : Valid α) (vb : Valid β)
    (ea : Cut.Ends (word α) true false) (eb : Cut.Ends (word β) true false) :
    p (word α) = p (word β) ∧ q (word α) = q (word β) := by
  obtain ⟨hr,hc⟩ := he.end_pairs hp va.2 vb.2
  rw [← (end_rows va).1,← (end_rows va).2,← (end_rows vb).1,← (end_rows vb).2] at hr
  rw [← (end_columns α).1,← (end_columns α).2,← (end_columns β).1,← (end_columns β).2] at hc
  have l₁ := run_empty (b := false) (w := word α) (by rw [ea.1]; decide)
  have l₂ := run_empty (b := false) (w := word β) (by rw [eb.1]; decide)
  have l₃ := run_empty (b := true) (w := (word α).reverse) (by rw [show first _ = false from ea.2]; decide)
  have l₄ := run_empty (b := true) (w := (word β).reverse) (by rw [show first _ = false from eb.2]; decide)
  unfold p q
  simp only [edge,SamePair,runLength] at hr hc l₁ l₂ l₃ l₄ ⊢
  omega

def Change (w f : Word) (k : Nat) : Prop :=
  bit w k ≠ bit f k ∨ bit w.reverse k ≠ bit f.reverse k

theorem least_change {w f : Word} {K : Nat} (hk : 0 < K) (h : Change w f K) :
    ∃ k, 0 < k ∧ k ≤ K ∧ Change w f k ∧ (∀ i, 0 < i → i < k → ¬Change w f i) := by
  induction K using Nat.strongRecOn with
  | ind K ih =>
    by_cases h' : ∃ i, 0 < i ∧ i < K ∧ Change w f i
    · obtain ⟨i,hi,hle,e⟩ := h'
      obtain ⟨k,hk,hki,hk',hlt⟩ := ih i hle hi e
      exact ⟨k,hk,by omega,hk',hlt⟩
    · exact ⟨K,hk,Nat.le_refl _,h,fun i hi hlt e => h' ⟨i,hi,hlt,e⟩⟩



/-- Normalized mixed-end branch of M1, including the least depth k
where either bit differs. The χ order need not be the ribbon order. -/
structure Mixed (α β : Row) (A B C D : Nat) (w f : Word) (k : Nat) : Prop where
  order : Ordered α β (reference A B D C) w f
  comparison : Compare w f (reference A B D C) (reference A B C D)
  leftEnds : Cut.Ends w true false
  rightEnds : Cut.Ends f true false
  p_eq : p w = p f
  q_eq : q w = q f
  p_pos : 0 < p w
  q_pos : 0 < q w
  bit_w : bit w (B+C) = 1
  bit_f : bit f (B+C) = 0
  bit_rev : bit w.reverse (B+C) = bit f.reverse (B+C)
  after_initial : p w < k
  bound : k ≤ B+C
  differs : bit w k ≠ bit f k
  first : ∀ i, 0 < i → i < k → ¬Change w f i
  early : k < B+C → q w < k ∧ bit w.reverse k ≠ bit f.reverse k

def MixedData (α β : Row) (A B C D : Nat) : Prop :=
  ∃ w f k, Mixed α β A B C D w f k

theorem orient_left {α β : Row} {A B C D : Nat}
    (he : TomNear α β (BShape A B C D)) (hp : BParams A B C D)
    (va : Valid α) (vb : Valid β)
    (ea : Cut.Ends (word α) true false) (eb : Cut.Ends (word β) true false)
    (diff : bit (word α) (B+C) ≠ bit (word β) (B+C)) :
    MixedData α β A B C D := by
  obtain ⟨w,f,ho,h,prior,atK⟩ := first_change he hp va.2 vb.2
  obtain ⟨pa,qa⟩ := common_runs he hp va vb ea eb
  have hh : Cut.Ends w true false ∧ Cut.Ends f true false ∧
      p w = p f ∧ q w = q f ∧ bit w (B+C) ≠ bit f (B+C) := by
    rcases ho with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩
    · exact ⟨eb,ea,pa.symm,qa.symm,Ne.symm diff⟩
    · exact ⟨ea,eb,pa,qa,diff⟩
  obtain ⟨ew,ef,pe,qe,hn⟩ := hh
  obtain ⟨hk,hr⟩ := atK.resolve_right (fun e => hn e.1)
  have hw := bit_bool w (B+C)
  have hf := bit_bool f (B+C)
  have hB := hp.1
  obtain ⟨k,hk₀,hk₁,hchange,hfirst⟩ := least_change (w := w) (f := f) (K := B+C)
    (by omega) (Or.inl hn)
  have early : k < B+C → bit w k ≠ bit f k ∧ bit w.reverse k ≠ bit f.reverse k := by
    intro hlt
    have pair := prior k hk₀ hlt
    unfold Change at hchange
    unfold SamePair at pair
    omega
  have hleft : bit w k ≠ bit f k := by
    by_cases h' : k < B+C
    · exact (early h').1
    · rwa [show k = B+C by omega]
  have p_lt : p w < k := by
    apply Classical.byContradiction
    intro e
    exact hleft ((initial_bits hk₀ (by omega : k ≤ p w)).trans
      (initial_bits hk₀ (by omega : k ≤ p f)).symm)
  refine ⟨w,f,k,ho,h,ew,ef,pe,qe,run_positive (nonempty ew) ew.1,
    run_positive (List.reverse_ne_nil_iff.mpr (nonempty ew)) ew.2,
    by omega,by omega,hr,p_lt,hk₁,hleft,hfirst,?_⟩
  intro hlt
  have hright := (early hlt).2
  refine ⟨?_,hright⟩
  apply Classical.byContradiction
  intro e
  exact hright ((final_bits hk₀ (by omega : k ≤ q w)).trans
    (final_bits hk₀ (by omega : k ≤ q f)).symm)

theorem dual_bit {w : Word} {x : Nat} (hx : 0 < x) (hy : x ≤ w.length) :
    bit (dual w) x = 1 - bit w.reverse x := by
  have hl : x-1 < w.reverse.length := by rw [List.length_reverse]; omega
  simp only [bit,dual,show x ≠ 0 by omega,ite_false,List.getElem?_map,
    List.getElem?_eq_getElem hl]
  cases w.reverse[x-1] <;> decide

theorem dual_mixed {w : Word} (h : Cut.Ends w true false) : Cut.Ends (dual w) true false := by
  rw [Cut.Ends,dual_first (nonempty h),dual_last (nonempty h),h.1,h.2]
  exact ⟨rfl,rfl⟩

theorem dual_runs (w : Word) : p (dual w) = q w ∧ q (dual w) = p w := by
  have a := edge_true (dual w)
  have b := edge_true w
  simp [dual,Function.comp_def] at a
  unfold p q runLength dual
  rw [List.map_reverse,List.reverse_reverse]
  simp only [edge,Nat.add_right_cancel_iff] at a b
  exact ⟨a,b.symm⟩



/-- M1. The direct or transposed pair is normalized on the left at K.
The transposed parameters preserve K and exchange the two differences
A−B and D−C. Both initial and final runs also exchange roles. -/
theorem mixed_or_transpose {α β : Row} {A B C D : Nat}
    (he : TomNear α β (BShape A B C D)) (hp : BParams A B C D)
    (va : Valid α) (vb : Valid β)
    (ea : Cut.Ends (word α) true false) (eb : Cut.Ends (word β) true false) :
    MixedData α β A B C D ∨
      MixedData (transpose α) (transpose β) (D+1) (C+1) (B-1) (A-1) := by
  by_cases h : bit (word α) (B+C) ≠ bit (word β) (B+C)
  · exact Or.inl (orient_left he hp va vb ea eb h)
  right
  have hR : bit (word α).reverse (B+C) ≠ bit (word β).reverse (B+C) := by
    obtain ⟨w,f,ho,_,_,hK⟩ := first_change he hp va.2 vb.2
    rcases ho with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩ <;> omega
  have ht := (omegaB hp va vb).mp he
  rw [conjugate_B hp] at ht
  apply orient_left ht hp.dual (transpose_valid _) (transpose_valid _)
  · rw [word_transpose]; exact dual_mixed ea
  · rw [word_transpose]; exact dual_mixed eb
  · have hA := hp.2.1
    have hB := hp.1
    have hD := hp.2.2.2
    have hs : (BShape A B C D).sum = A+B+C+D := by
      simp [BShape,twos,ones,List.sum_replicate_nat]
      omega
    obtain ⟨h₁,h₂⟩ := equal_weights ((near_iff _ _ _).mp he)
    have ha := word_size va
    have hb := word_size vb
    rw [word_transpose,word_transpose,show C+1+(B-1) = B+C by omega,
      dual_bit (by omega) (by omega),dual_bit (by omega) (by omega)]
    omega

theorem dual_parameters {A B C D : Nat} (hp : BParams A B C D) :
    (C+1)+(B-1) = B+C ∧ (D+1)-(C+1) = D-C ∧ (A-1)-(B-1) = A-B := by
  have := hp.1
  omega



/-- The sign normalization in Equation (mx:orient), coefficient by
coefficient in the original positive-tableau semantics. -/
theorem Compare.chi_difference {w f : Word} {A B C D : Nat}
    (h : Compare w f (reference A B D C) (reference A B C D))
    (hp : BParams A B C D) (z : Row) :
    testChi (fun s => hMonomial s z) w - testChi (fun s => hMonomial s z) f =
      (-1 : Int)^(C+D+1) * (tomCoeff straight (BShape A B C D) z : Int) := by
  have hB := hp.1
  have hA : 2 ≤ A := Nat.le_trans hB (Nat.le_of_lt hp.2.1)
  have hC := hp.2.2.1
  have hD : 0 < D := Nat.lt_trans hC hp.2.2.2
  have hg := shape_valid hA hB C D
  have hd := shape_valid hA hB D C
  have ref : TomNear (shape A B C D) (shape A B D C) (BShape A B C D) :=
    Giambelli.six_families hp hg.2 hd.2 (Or.inr (Or.inl ⟨Or.inl rfl,Or.inl rfl⟩))
  have e (s : Row) (hs : Valid s) :
      testChi (fun t => hMonomial t z) (word s) =
        (-1 : Int)^((word s).count true) * (tomCoeff ribbon s z : Int) := by
    rw [tomCoeff_coarsening _ hs]
    rfl
  have len₁ := word_cuts hg
  have len₂ := word_cuts hd
  simp only [shape,ones,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    at len₁ len₂
  have l₁ : (word (shape A B C D)).count true = C+D := by unfold shape ones; omega
  have l₂ : (word (shape A B D C)).count true = C+D := by unfold shape ones; omega
  rw [h.eq _ (fun _ _ p => hMonomial_perm p z),← shape_word A B hD hC,← shape_word A B hC hD,
    e _ hd,e _ hg,l₁,l₂,← ref,Int.pow_succ,← Int.mul_sub,Int.mul_assoc]
  exact congrArg ((-1 : Int)^(C+D) * ·) (by omega)


end Tom41.Depth
