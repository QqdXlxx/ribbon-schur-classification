import Tom41.DifferentEnds
import Tom41.Cubic

/-!
# Reflection orbits for words with zero end letters

English manuscript, §10, C1. A symmetric h-test selects coarsenings with
two nonsingleton parts. Their two possible orders detect a contiguous
interval of cuts or its reflection. Inclusion-exclusion then recovers
maximal runs, including runs fixed by reflection.
-/
namespace Tom41.Endpoints

open Cut Tableaux Tableaux.Diagram Families Duality Tableaux.HIndep

/-- A coefficient test for the monomial h_i h_j h_1^n. The two
nonsingleton parts are labelled even when they are equal. -/
def probe (i j n : Nat) (s : Row) : Int :=
  if s.Perm (bridge i j n) then if i = j then 2 else 1 else 0

theorem probe_perm (i j n : Nat) (s t : Row) (p : s.Perm t) :
    probe i j n s = probe i j n t := by
  have h : s.Perm (bridge i j n) ↔ t.Perm (bridge i j n) :=
    ⟨fun e => p.symm.trans e,fun e => p.trans e⟩
  simp only [probe,h]

private theorem flip_bridge (i j n : Nat) :
    (bridge j i n).Perm (bridge i j n) := by
  simpa [bridge,rev_ones] using List.reverse_perm (bridge i j n)

private theorem fix_head {p q j n : Nat} {t : Row} (hq : 2 ≤ q)
    (e : (p :: (t ++ [q])).Perm (bridge p j n)) :
    p :: (t ++ [q]) = bridge p j n := by
  have e₁ : (t ++ [q]).Perm (ones n ++ [j]) := e.cons_inv
  have h : q ∈ ones n ++ [j] := e₁.mem_iff.mp (by simp)
  simp [ones,List.mem_replicate] at h
  have eq : q = j := by omega
  subst q
  have e₂ : (j :: t).Perm (j :: ones n) :=
    List.perm_append_comm.trans (e₁.trans List.perm_append_comm)
  have e₃ : t = ones n := List.perm_replicate.mp e₂.cons_inv
  rw [e₃]
  rfl

private theorem head_long {w v : Word} (hw : first w = false) (hv : mask w v = true)
    {p q : Nat} {t : Row} (e : decode v = p :: (t ++ [q])) : 2 ≤ p := by
  have hp : 0 < p := (decode_valid v).2 p (by simp [e])
  by_cases h : p = 1
  · subst p
    have he : v[0]? = some true := by
      rw [← word_decode v,e]
      cases t <;> rfl
    have hx := ((mask_iff _ _).mp hv).2 0 he
    simp [first,List.headD_eq_head?_getD,List.head?_eq_getElem?,hx] at hw
  · omega

/-- Only the two endpoint orders can survive. -/
private theorem bridge_orders {w v : Word} {i j n : Nat} (hw : Cut.Ends w false false)
    (hv : mask w v = true) (e : (decode v).Perm (bridge i j n)) :
    decode v = bridge i j n ∨ decode v = bridge j i n := by
  have h : 2 ≤ (decode v).length := by rw [e.length_eq]; simp [bridge]
  cases he : decode v with
  | nil => simp [he] at h
  | cons p s =>
    rcases List.eq_nil_or_concat s with rfl|⟨t,q,hq⟩
    · simp [he] at h
    rw [List.concat_eq_append] at hq
    subst s
    have hp := head_long hw.1 hv he
    have hq := head_long (w := w.reverse) (v := v.reverse) (t := t.reverse) (p := q) (q := p)
      hw.2 (by rwa [mask_reverse]) (by simp [decode_reverse,he])
    rw [he] at e
    have hm : p ∈ bridge i j n := e.mem_iff.mp (by simp)
    simp [bridge,ones,List.mem_replicate] at hm
    rcases show p = i ∨ p = j by omega with rfl|rfl
    · exact Or.inl (fix_head hq e)
    · exact Or.inr (fix_head hq (e.trans (flip_bridge _ _ _)))

def point (v u : Word) : Int := if v = u then 1 else 0

private theorem bridge_ok {i j : Nat} (hi : 0 < i) (hj : 0 < j) (n : Nat) :
    Valid (bridge i j n) := by
  refine ⟨by simp [bridge],?_⟩
  intro x hx
  simp [bridge,ones,List.mem_replicate] at hx
  omega

private theorem test_order {w v : Word} {i j n : Nat} (hw : Cut.Ends w false false)
    (hv : mask w v = true) (hi : 2 ≤ i) (hj : 2 ≤ j) :
    probe i j n (decode v) =
      point v (word (bridge i j n)) + point v (word (bridge j i n)) := by
  have eq (a b : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b) :
      v = word (bridge a b n) ↔ decode v = bridge a b n := by
    constructor
    · intro h; rw [h,decode_word (bridge_ok (by omega) (by omega) _)]
    · intro h; rw [← h,word_decode]
  simp only [point,eq i j hi hj,eq j i hj hi]
  by_cases h : (decode v).Perm (bridge i j n)
  · rw [probe,ite_eq_left h]
    rcases bridge_orders hw hv h with e|e
    · rw [e]
      by_cases h' : i = j
      · simp [h']
      · simp [bridge,h']
    · rw [e]
      by_cases h' : i = j
      · simp [h']
      · simp [bridge,h',Ne.symm h']
  · have h₁ : decode v ≠ bridge i j n := fun e => h (e ▸ List.Perm.refl _)
    have h₂ : decode v ≠ bridge j i n := fun e => h (e ▸ flip_bridge _ _ _)
    simp [probe,h,h₁,h₂]

private theorem total_point (w u : Word) :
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

theorem probe_test {w : Word} {i j : Nat} (n : Nat) (hw : Cut.Ends w false false)
    (hi : 2 ≤ i) (hj : 2 ≤ j) :
    testRibbon (probe i j n) w = ribbonCoeff w (word (bridge i j n)) +
      ribbonCoeff w (word (bridge j i n)) := by
  rw [← total_point,← total_point,← tot_add]
  apply tot_congr
  intro v hv
  rw [test_order hw (mem_cutSubsets.mp hv) hi hj,Int.mul_add]



private theorem word_ones (m : Nat) {xs : Row} (h : xs ≠ []) :
    word (ones m ++ xs) = List.replicate m true ++ word xs := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hne : ones m ++ xs ≠ [] := by simp [h]
    have step : word (1 :: (ones m ++ xs)) = true :: word (ones m ++ xs) := by
      cases e : ones m ++ xs with
      | nil => contradiction
      | cons => rfl
    change word (1 :: (ones m ++ xs)) = true :: (List.replicate m true ++ word xs)
    rw [step,ih]

private theorem word_block (x m : Nat) {xs : Row} (h : xs ≠ []) :
    word ([x] ++ ones m ++ xs) =
      List.replicate (x-1) false ++ List.replicate (m+1) true ++ word xs := by
  rw [List.append_assoc,word_append (by simp) (by simp [h]),word_ones m h]
  simp only [List.replicate_succ,List.append_assoc,List.cons_append]
  rfl

theorem bridge_cuts (i j n x : Nat) :
    (word (bridge i j n))[x]? = some true ↔ i-1 ≤ x ∧ x < i-1+(n+1) := by
  rw [bridge,word_block _ _ (by simp)]
  simp only [word,List.getElem?_append,List.length_append,List.length_replicate,
    List.getElem?_replicate]
  split <;> split <;> simp <;> omega

def Segment (v : Word) (i d : Nat) : Prop :=
  ∀ x, i ≤ x → x < i+d → bit v x = 1

def Run (v : Word) (i d : Nat) : Prop :=
  Segment v i d ∧ bit v (i-1) = 0 ∧ bit v (i+d) = 0

open Classical in
noncomputable def I (v : Word) (i d : Nat) : Int := if Segment v i d then 1 else 0

noncomputable def segments (v : Word) (i d : Nat) := I v i d + I v.reverse i d

open Classical in
noncomputable def R (v : Word) (i d : Nat) : Int := if Run v i d then 1 else 0

noncomputable def orbits (v : Word) (i d : Nat) := R v i d + R v.reverse i d

private theorem bit_pos {x : Nat} (hx : 0 < x) (v : Word) :
    bit v x = 1 ↔ v[x-1]? = some true := by
  simp [bit,show x ≠ 0 by omega]

theorem mask_bridge {v : Word} {i j n : Nat} (hi : 0 < i) (hj : 0 < j)
    (hn : v.length+1 = i+n+j) :
    mask v (word (bridge i j n)) = true ↔ Segment v i (n+1) := by
  rw [mask_iff]
  have hl : v.length = (word (bridge i j n)).length := by
    have e := word_size (bridge_ok hi hj n)
    have hs : (bridge i j n).sum = i+n+j := by
      simp [bridge,ones,List.sum_replicate_nat,Nat.add_assoc]
    rw [hs] at e
    omega
  constructor
  · rintro ⟨_,h⟩ x hx hy
    rw [bit_pos (by omega)]
    exact h _ ((bridge_cuts _ _ _ _).mpr (by omega))
  · intro h
    refine ⟨hl,?_⟩
    intro x hx
    have e := (bridge_cuts _ _ _ _).mp hx
    have := (bit_pos (x := x+1) (by omega) v).mp (h (x+1) (by omega) (by omega))
    exact this

theorem chi_bridge {v : Word} {i j n : Nat} (hi : 0 < i) (hj : 0 < j)
    (hn : v.length+1 = i+n+j) :
    chiCoeff v (word (bridge i j n)) = (-1 : Int)^(n+1) * I v i (n+1) := by
  have count : (word (bridge i j n)).count true = n+1 := by
    have e := word_cuts (bridge_ok hi hj n)
    have hs : (bridge i j n).length = n+2 := by simp [bridge,ones]
    rw [hs] at e
    omega
  rw [chiCoeff,count]
  by_cases h : mask v (word (bridge i j n)) = true
  · simp [h,I,(mask_bridge hi hj hn).mp h]
  · simp [h,I,mt (mask_bridge hi hj hn).mpr h]

def sign (v : Word) : Int := (-1 : Int)^(v.count true)

theorem sign_cases (v : Word) : sign v = 1 ∨ sign v = -1 := by
  unfold sign
  induction v.count true with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ]
    rcases ih with h|h <;> simp [h]

def testChi (g : Row → Int) (v : Word) : Int := sign v * testRibbon g v

/-- The two orders give the reflected intervals, with multiplicity two
when the nonsingletons have the same size. -/
theorem testChi_probe {v : Word} {i j n : Nat} (hv : Cut.Ends v false false)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hn : v.length+1 = i+n+j) :
    testChi (probe i j n) v = (-1 : Int)^(n+1) * segments v i (n+1) := by
  have rev : word (bridge j i n) = (word (bridge i j n)).reverse := by
    rw [← word_reverse]
    simp [bridge,rev_ones]
  have hr : chiCoeff v (word (bridge j i n)) = chiCoeff v.reverse (word (bridge i j n)) := by
    rw [rev,← chiCoeff_reverse v.reverse,List.reverse_reverse]
  have hv' : v.reverse.length + 1 = i+n+j := by simpa using hn
  rw [testChi,probe_test n hv hi hj,ribbonCoeff,ribbonCoeff,hr,chi_bridge (by omega) (by omega) hn,
      chi_bridge (by omega) (by omega) hv',segments]
  have e : (-1:Int)^v.count true = sign v := rfl
  rw [e]
  rcases sign_cases v with h|h <;> rw [h] <;> simp [Int.mul_add]



/-- Four equal-weight words in the order of Equation (or:target). -/
structure Comparison (w f u v : Word) : Prop where
  hw : Cut.Ends w false false
  hf : Cut.Ends f false false
  hu : Cut.Ends u false false
  hv : Cut.Ends v false false
  fw : f.length = w.length
  uw : u.length = w.length
  vw : v.length = w.length
  eq : ∀ g, (∀ s t : Row, s.Perm t → g s = g t) →
    testChi g w - testChi g f = testChi g u - testChi g v

private theorem ends_rev {v : Word} (hv : Cut.Ends v false false) :
    Cut.Ends v.reverse false false := ⟨hv.2,by simpa [last] using hv.1⟩

private theorem first_zero {v : Word} (hv : Cut.Ends v false false) : bit v 1 = 0 := by
  have h := hv.1
  cases v with
  | nil => rfl
  | cons b v =>
    change b = false at h
    rw [h]
    rfl

private theorem boundary_zero {v : Word} {i d : Nat} (hv : Cut.Ends v false false)
    (hd : 0 < d) (hi : 0 < i) (h : i = 1 ∨ i+d = v.length+1) : I v i d = 0 := by
  have no : ¬Segment v i d := by
    intro e
    rcases h with rfl|h
    · have := e 1 (by omega) (by omega)
      rw [first_zero hv] at this
      contradiction
    · have hx := first_zero (ends_rev hv)
      rw [bit_reverse v _ (by omega) (by omega),Nat.add_sub_cancel] at hx
      have := e v.length (by omega) (by omega)
      omega
  simp [I,no]

private theorem segments_zero {v : Word} {i d : Nat} (hv : Cut.Ends v false false)
    (hd : 0 < d) (hi : 0 < i) (h : i = 1 ∨ i+d = v.length+1) : segments v i d = 0 := by
  rw [segments,boundary_zero hv hd hi h,boundary_zero (ends_rev hv) hd hi (by simpa using h)]
  rfl

theorem Comparison.interval {w f u v : Word} (h : Comparison w f u v)
    {i d : Nat} (hd : 0 < d) (hi : 0 < i) (hn : i+d ≤ w.length+1) :
    segments w i d - segments f i d = segments u i d - segments v i d := by
  have hf := h.fw
  have hu := h.uw
  have hv := h.vw
  by_cases he : i = 1 ∨ i+d = w.length+1
  · rw [segments_zero h.hw hd hi he,segments_zero h.hf hd hi (by omega),
      segments_zero h.hu hd hi (by omega),segments_zero h.hv hd hi (by omega)]
  cases d with
  | zero => omega
  | succ n =>
    let j := w.length+1-(i+n)
    have hi' : 2 ≤ i := by omega
    have hj : 2 ≤ j := by unfold j; omega
    have hs : w.length+1 = i+n+j := by unfold j; omega
    have e := h.eq _ (probe_perm i j n)
    rw [testChi_probe h.hw hi' hj hs,testChi_probe h.hf hi' hj (by omega),
      testChi_probe h.hu hi' hj (by omega),testChi_probe h.hv hi' hj (by omega),
      ← Int.mul_sub,← Int.mul_sub] at e
    exact Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero (by decide : (-1 : Int) ≠ 0)) e

private theorem extend_left {v : Word} {i d : Nat} (hi : 0 < i) :
    Segment v (i-1) (d+1) ↔ bit v (i-1) = 1 ∧ Segment v i d := by
  constructor
  · intro h
    exact ⟨h _ (by omega) (by omega),fun x hx hy => h x (by omega) (by omega)⟩
  · rintro ⟨h,h'⟩ x hx hy
    by_cases e : x = i-1
    · rwa [e]
    · exact h' x (by omega) (by omega)

private theorem extend_right {v : Word} {i d : Nat} :
    Segment v i (d+1) ↔ bit v (i+d) = 1 ∧ Segment v i d := by
  constructor
  · intro h
    exact ⟨h _ (by omega) (by omega),fun x hx hy => h x (by omega) (by omega)⟩
  · rintro ⟨h,h'⟩ x hx hy
    by_cases e : x = i+d
    · rwa [e]
    · exact h' x (by omega) (by omega)

theorem maximal (v : Word) {i d : Nat} (hi : 0 < i) :
    R v i d = I v i d - I v (i-1) (d+1) - I v i (d+1) + I v (i-1) (d+2) := by
  have hL := extend_left (v := v) (d := d) hi
  have hR := extend_right (v := v) (i := i) (d := d)
  have hLR := extend_left (v := v) (d := d+1) hi
  by_cases hs : Segment v i d
  · rcases bit_bool v (i-1) with h|h <;> rcases bit_bool v (i+d) with e|e <;>
      simp [R,Run,I,hLR,hL,hR,hs,h,e]
  · simp [R,Run,I,hLR,hL,hR,hs]

theorem orbits_eq (v : Word) {i d : Nat} (hi : 0 < i) :
    orbits v i d = segments v i d - segments v (i-1) (d+1) -
      segments v i (d+1) + segments v (i-1) (d+2) := by
  rw [orbits,maximal v hi,maximal v.reverse hi]
  unfold segments
  omega

/-- Difference of maximal-run counts in each orbit of reflection.
Both sides use twice the count at an interval fixed by reflection. -/
theorem Comparison.orbit {w f u v : Word} (h : Comparison w f u v)
    {i d : Nat} (hd : 0 < d) (hi : 2 ≤ i) (hn : i+d ≤ w.length) :
    orbits w i d - orbits f i d = orbits u i d - orbits v i d := by
  have p : 0 < i := by omega
  have e := h.interval hd p (by omega)
  have e₁ := h.interval (d := d+1) (i := i-1) (by omega) (by omega) (by omega)
  have e₂ := h.interval (d := d+1) (by omega) p (by omega)
  have e₃ := h.interval (d := d+2) (i := i-1) (by omega) (by omega) (by omega)
  rw [orbits_eq w p,orbits_eq f p,orbits_eq u p,orbits_eq v p]
  omega



/-- The first run has length p, the second has length q. -/
def reference (A B p q : Nat) : Word :=
  List.replicate (B-1) false ++ List.replicate p true ++ [false] ++
    List.replicate q true ++ List.replicate (A-1) false

def shape (A B p q : Nat) : Row :=
  [B] ++ ones (p-1) ++ [2] ++ ones (q-1) ++ [A]

theorem ref_reverse (A B p q : Nat) :
    (reference A B p q).reverse = reference B A q p := by
  simp [reference,List.append_assoc]

theorem ref_length {A B : Nat} (hA : 2 ≤ A) (hB : 2 ≤ B) (p q : Nat) :
    (reference A B p q).length + 1 = A+B+p+q := by
  simp [reference]
  omega

theorem ref_ends {A B : Nat} (hA : 2 ≤ A) (hB : 2 ≤ B) (p q : Nat) :
    Cut.Ends (reference A B p q) false false := by
  unfold Cut.Ends last
  rw [ref_reverse]
  unfold reference
  rw [show B-1 = B-2+1 by omega,show A-1 = A-2+1 by omega,List.replicate_succ,List.replicate_succ]
  exact ⟨rfl,rfl⟩

theorem shape_word (A B : Nat) {p q : Nat} (hp : 0 < p) (hq : 0 < q) :
    word (shape A B p q) = reference A B p q := by
  rw [shape, List.append_assoc ([B] ++ ones (p-1) ++ [2]),
    List.append_assoc ([B] ++ ones (p-1)),← List.append_assoc [2],
    word_block _ _ (by simp),word_block _ _ (by simp),
    show p-1+1 = p by omega,show q-1+1 = q by omega]
  simp [reference,word,List.append_assoc]

theorem shape_valid {A B : Nat} (hA : 2 ≤ A) (hB : 2 ≤ B) (p q : Nat) :
    Valid (shape A B p q) := by
  refine ⟨by simp [shape],?_⟩
  intro x hx
  simp [shape,ones,List.mem_replicate] at hx
  omega

private theorem reference_bit {B : Nat} (hB : 2 ≤ B) (A p q x : Nat) :
    bit (reference A B p q) x = 1 ↔
      (B ≤ x ∧ x < B+p) ∨ (B+p < x ∧ x ≤ B+p+q) := by
  by_cases h : 0 < x
  · rw [bit_pos h]
    simp only [reference,List.getElem?_append,List.length_append,List.length_replicate,
      List.getElem?_replicate,List.length_cons,List.length_nil]
    split
    · split
      · split
        · split <;> simp <;> omega
        · rw [show x-1-(B-1+p) = 0 by omega]
          simp; omega
      · simp; omega
    · simp; omega
  · have e : x = 0 := by omega
    simp [bit,e]
    omega

/-- The only maximal runs of cuts in a comparison word. -/
theorem ref_run {B p q i d : Nat} (hB : 2 ≤ B) (hp : 0 < p) (hq : 0 < q)
    (hi : 0 < i) (hd : 0 < d) (A : Nat) :
    Run (reference A B p q) i d ↔ (i = B ∧ d = p) ∨ (i = B+p+1 ∧ d = q) := by
  have e := reference_bit hB A p q
  constructor
  · rintro ⟨hs,hL,hR⟩
    have h₁ := (e i).mp (hs i (by omega) (by omega))
    have h₂ := (e (i+d-1)).mp (hs _ (by omega) (by omega))
    have h₃ := mt (e (i-1)).mpr (show bit _ _ ≠ 1 by rw [hL]; decide)
    have h₄ := mt (e (i+d)).mpr (show bit _ _ ≠ 1 by rw [hR]; decide)
    have hm : ¬(i ≤ B+p ∧ B+p < i+d) := by
      intro h
      have := (e _).mp (hs _ h.1 h.2)
      omega
    omega
  · intro h
    refine ⟨fun x hx hy => (e x).mpr (by omega),?_,?_⟩
    · apply (bit_bool _ _).resolve_right
      exact mt (e _).mp (by omega)
    · apply (bit_bool _ _).resolve_right
      exact mt (e _).mp (by omega)



theorem Comparison.swap {w f u v : Word} (h : Comparison w f u v) :
    Comparison f w v u := by
  refine ⟨h.hf,h.hw,h.hv,h.hu,h.fw.symm,h.vw.trans h.fw.symm,h.uw.trans h.fw.symm,?_⟩
  intro g hg
  have e := h.eq g hg
  omega

def EitherRun (v : Word) (i d : Nat) : Prop := Run v i d ∨ Run v.reverse i d

theorem Comparison.force {w f u v : Word} (h : Comparison w f u v)
    {i d : Nat} (hd : 0 < d) (hi : 2 ≤ i) (hn : i+d ≤ w.length)
    (hu : Run u i d) (hv : ¬ EitherRun v i d) : EitherRun w i d := by
  have e := h.orbit hd hi hn
  apply Classical.byContradiction
  intro hw
  have h₁ : ¬Run w i d := fun t => hw (Or.inl t)
  have h₂ : ¬Run w.reverse i d := fun t => hw (Or.inr t)
  have h₃ : ¬Run v i d := fun t => hv (Or.inl t)
  have h₄ : ¬Run v.reverse i d := fun t => hv (Or.inr t)
  simp only [orbits,R,ite_eq_right h₁,ite_eq_right h₂,ite_eq_right h₃,ite_eq_right h₄,
    ite_eq_left hu] at e
  split at e <;> split at e <;> split at e <;> omega

/-- For unequal p and q and A>B, the selected two orbits of the first
reference word are absent from the second. -/
theorem Comparison.two_runs {w f : Word} {A B p q : Nat}
    (h : Comparison w f (reference A B p q) (reference A B q p))
    (hB : 2 ≤ B) (hA : B < A) (hp : 0 < p) (hq : 0 < q) (hne : p ≠ q) :
    EitherRun w B p ∧ EitherRun w (B+p+1) q := by
  have hA' : 2 ≤ A := by omega
  have hl := ref_length hA' hB p q
  rw [h.uw] at hl
  constructor
  · apply h.force hp hB (by omega)
    · exact (ref_run hB hp hq (by omega) hp A).mpr (Or.inl ⟨rfl,rfl⟩)
    · unfold EitherRun
      rw [ref_reverse,ref_run hB hq hp (by omega) hp A,ref_run hA' hp hq (by omega) hp B]
      omega
  · apply h.force hq (by omega) (by omega)
    · exact (ref_run hB hp hq (by omega) hq A).mpr (Or.inr ⟨rfl,rfl⟩)
    · unfold EitherRun
      rw [ref_reverse,ref_run hB hq hp (by omega) hq A,ref_run hA' hp hq (by omega) hq B]
      omega

/-- Reversing a run maps its start i to N-i-d+1. -/
theorem Run.reflect {w : Word} {i j d : Nat} (h : Run w.reverse i d)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hd : 0 < d) (hs : i+j+d = w.length+2) :
    Run w j d := by
  obtain ⟨seg,l,r⟩ := h
  refine ⟨?_,?_,?_⟩
  · intro x hx hy
    have e := seg (w.length+1-x) (by omega) (by omega)
    rw [bit_reverse w _ (by omega) (by omega),show w.length+1-(w.length+1-x) = x by omega] at e
    exact e
  · rw [bit_reverse w _ (by omega) (by omega),show w.length+1-(i+d) = j-1 by omega] at r
    exact r
  · rw [bit_reverse w _ (by omega) (by omega),show w.length+1-(i-1) = j+d by omega] at l
    exact l

private theorem separated {w : Word} {B p A q : Nat}
    (h : Run w B p) (h' : Run w A q) (hA : B < A) : B+p+1 ≤ A := by
  apply Classical.byContradiction
  intro hn
  have e := h.1 (A-1) (by omega) (by omega)
  have l := h'.2.1
  omega

def Placed (v : Word) (A B p q : Nat) : Prop :=
  Run v B p ∧ (Run v (B+p+1) q ∨ (B+p+2 ≤ A ∧ Run v A q))

def Oriented (w : Word) (A B p q : Nat) : Prop :=
  ∃ v, (v = w ∨ v = w.reverse) ∧ Placed v A B p q

theorem place {w : Word} {A B p q : Nat} (hA : B < A) (hB : 2 ≤ B) (hq : 0 < q)
    (hl : w.length+1 = A+B+p+q) (h₁ : Run w B p) (h₂ : EitherRun w (B+p+1) q) :
    Placed w A B p q := by
  refine ⟨h₁,?_⟩
  rcases h₂ with h|h
  · exact Or.inl h
  have r : Run w A q := h.reflect (by omega) (by omega) hq (by omega)
  have e := separated h₁ r hA
  by_cases h : B+p+1 = A
  · exact Or.inl (h.symm ▸ r)
  · exact Or.inr ⟨by omega,r⟩

/-- Locate the two runs in one word, orienting its first run at B.
A nonstandard second run is separated from the first by at least two zeros. -/
theorem Comparison.place_runs {w f : Word} {A B p q : Nat}
    (h : Comparison w f (reference A B p q) (reference A B q p))
    (hB : 2 ≤ B) (hA : B < A) (hp : 0 < p) (hq : 0 < q) (hne : p ≠ q) :
    Oriented w A B p q := by
  have hl := ref_length (A := A) (by omega) hB p q
  rw [h.uw] at hl
  obtain ⟨h₁,h₂⟩ := h.two_runs hB hA hp hq hne
  rcases h₁ with h₁|h₁
  · exact ⟨w,Or.inl rfl,place hA hB hq hl h₁ h₂⟩
  · refine ⟨w.reverse,Or.inr rfl,place hA hB hq (by simpa using hl) h₁ ?_⟩
    unfold EitherRun at *
    rw [List.reverse_reverse,or_comm]
    exact h₂

theorem Comparison.placements {w f : Word} {A B C D : Nat}
    (h : Comparison w f (reference A B D C) (reference A B C D))
    (hp : BParams A B C D) : Oriented w A B D C ∧ Oriented f A B C D := by
  obtain ⟨hB,hA,hC,hD⟩ := hp
  exact ⟨h.place_runs hB hA (by omega) hC (by omega),
    h.swap.place_runs hB hA hC (by omega) (by omega)⟩



/-- Fix the sign of χ by choosing the order of the two words. The
reference word with the longer first run is the negative ribbon in
Family 2 of Table 1. -/
def Ordered (α β : Row) (u w f : Word) : Prop :=
  (sign (word α) = sign u ∧ w = word β ∧ f = word α) ∨
  (sign (word α) ≠ sign u ∧ w = word α ∧ f = word β)

theorem comparison_of_sameDiff {α β γ δ : Row} (ha : Valid α) (hb : Valid β)
    (hg : Valid γ) (hd : Valid δ) (h : SameDiff α β γ δ)
    (hα : Cut.Ends (word α) false false) (hβ : Cut.Ends (word β) false false)
    (hγ : Cut.Ends (word γ) false false) (hδ : Cut.Ends (word δ) false false)
    (hn : α.sum = γ.sum) (hn' : β.sum = γ.sum) (hn'' : δ.sum = γ.sum)
    (hl : γ.length = δ.length) :
    ∃ w f, Ordered α β (word δ) w f ∧ Comparison w f (word δ) (word γ) := by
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
      hβ,hα,hδ,hγ,by omega,by omega,by omega,?_⟩
    intro g hg'
    have he := diff_test ha hb hg hd h _ hg'
    unfold testChi
    rw [← hs,e,hr,← Int.mul_sub,← Int.mul_sub]
    exact congrArg (sign (word δ) * ·) (by omega)
  · refine ⟨word α,word β,Or.inr ⟨e,rfl,rfl⟩,
      hα,hβ,hδ,hγ,by omega,by omega,by omega,?_⟩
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
    (ha : Composition α) (hb : Composition β)
    (hα : Cut.Ends (word α) false false) (hβ : Cut.Ends (word β) false false) :
    ∃ w f, Ordered α β (reference A B D C) w f ∧
      Comparison w f (reference A B D C) (reference A B C D) := by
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
  apply comparison_of_sameDiff va vb hg hd h hα hβ
  · rw [ef]; exact ref_ends hA hB _ _
  · rw [ew]; exact ref_ends hA hB _ _
  · exact hn.1.trans hr.1.symm
  · exact hn.2.trans hr.1.symm
  · exact hr.2.trans hr.1.symm
  · simp [shape,ones]
    omega

/-- English manuscript §10, C1. From near-equality with four zero
end letters, recover the two choices of maximal runs in each word up
to independent reversal, with the χ order and comparison identity. -/
theorem reflection_orbits {α β : Row} {A B C D : Nat}
    (he : TomNear α β (BShape A B C D)) (hp : BParams A B C D)
    (ha : Composition α) (hb : Composition β)
    (hα : Cut.Ends (word α) false false) (hβ : Cut.Ends (word β) false false) :
    ∃ w f, Ordered α β (reference A B D C) w f ∧
      Comparison w f (reference A B D C) (reference A B C D) ∧
      Oriented w A B D C ∧ Oriented f A B C D := by
  obtain ⟨w,f,ho,h⟩ := reference_comparison he hp ha hb hα hβ
  exact ⟨w,f,ho,h,h.placements hp⟩



private theorem singleton (v : Word) (x : Nat) : I v x 1 = bit v x := by
  have he : Segment v x 1 ↔ bit v x = 1 := by
    constructor
    · intro h; exact h x (by omega) (by omega)
    · intro h y hl hr
      rwa [show y = x by omega]
  rcases bit_bool v x with h|h <;> simp [I,he,h]

def atPos (x i : Nat) : Int := if x = i then 1 else 0

private theorem ref_diff {B p q : Nat} (hb : 2 ≤ B) (hp : 0 < p) (hq : 0 < q) (A x : Nat) :
    bit (reference A B p q) x - bit (reference A B q p) x =
      atPos x (B+q) - atPos x (B+p) := by
  have e₁ := reference_bit hb A p q x
  have e₂ := reference_bit hb A q p x
  have h₁ := bit_bool (reference A B p q) x
  have h₂ := bit_bool (reference A B q p) x
  unfold atPos
  split <;> split <;> omega

/-- The exceptional positions in §10, Equation (or:bits). The formula
also covers the coincidence B+D=A+C, with coefficient minus two. -/
theorem Comparison.bit_difference {w f : Word} {A B C D : Nat}
    (h : Comparison w f (reference A B D C) (reference A B C D))
    (hp : BParams A B C D) {x : Nat} (hx : 0 < x) (hy : x ≤ w.length) :
    bit w x + bit w.reverse x - (bit f x + bit f.reverse x) =
      atPos x (B+C) + atPos x (A+D) - atPos x (B+D) - atPos x (A+C) := by
  obtain ⟨hB,hA,hC,hD⟩ := hp
  have h₁ := h.interval (d := 1) (by decide) hx (by omega)
  simp only [segments,singleton,ref_reverse] at h₁
  have h₂ := ref_diff hB (p := D) (by omega) hC A x
  have h₃ := ref_diff (B := A) (by omega) hC (q := D) (by omega) B x
  omega

/-- Before depth K the sums of paired bits agree. At depth K exactly
one of the two bits changes. -/
theorem Comparison.first_change {w f : Word} {A B C D : Nat}
    (h : Comparison w f (reference A B D C) (reference A B C D))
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


end Tom41.Endpoints
