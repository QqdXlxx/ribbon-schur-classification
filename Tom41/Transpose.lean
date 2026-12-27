import Tom41.Classification
import Tom41.Cut

/-!
# Transposing the two five-row tables

The combinatorics of Tom §2.2 and Corollary 3.2 is separated from the Schur
function identity for ω. The cut word of a transposed ribbon is the reversed
complement. At c = 1 a literal repetition of length c − 2 is not defined.
Computing the words first gives a well-defined specialization in each row.

The final reduction needs Theorem 3.1, preservation of the relation under
transposition and the impossibility of a self-difference. The last fact is
needed because the transpose of a one-row ribbon is all ones and falls
outside the hypotheses of Tom's Theorem 3.1.
-/

namespace Tom41

open Cut

namespace Runs
def bars (n : Nat) : Word := List.replicate n true
def gaps (n : Nat) : Word := List.replicate n false

theorem dual_bars (n : Nat) : dual (bars n) = gaps n := by
  simp [dual, bars, gaps]

theorem dual_gaps (n : Nat) : dual (gaps n) = bars n := by
  simp [dual, bars, gaps]

theorem word_pre (m : Nat) {xs : List Nat} (h : xs ≠ []) :
    word (ones m ++ xs) = bars m ++ word xs := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hne : ones m ++ xs ≠ [] := by simp [h]
    have step : word (1 :: (ones m ++ xs)) = true :: word (ones m ++ xs) := by
      cases e : ones m ++ xs with
      | nil => contradiction
      | cons => rfl
    change word (1 :: (ones m ++ xs)) = true :: (bars m ++ word xs)
    rw [step, ih]

theorem word_post {xs : List Nat} (h : xs ≠ []) (m : Nat) :
    word (xs ++ ones m) = word xs ++ bars m := by
  have hh := word_pre m (List.reverse_ne_nil_iff.mpr h)
  have hr := congrArg List.reverse hh
  rw [← word_reverse, List.reverse_append, List.reverse_reverse,
    List.reverse_append, word_reverse, List.reverse_reverse] at hr
  simpa only [ones, bars, List.reverse_replicate] using hr

theorem word_part (x : Nat) : word [x] = gaps (x-1) := rfl

theorem word_bridge (x m : Nat) {xs : List Nat} (h : xs ≠ []) :
    word ([x] ++ ones m ++ xs) = gaps (x-1) ++ bars (m+1) ++ word xs := by
  rw [List.append_assoc, word_append (by simp) (by simp [h]), word_part, word_pre m h]
  simp only [bars, List.replicate_succ, List.append_assoc, List.cons_append]

theorem word_pair (x y : Nat) :
    word [x,y] = gaps (x-1) ++ bars 1 ++ gaps (y-1) :=
  word_bridge x 0 (xs := [y]) (by simp)

end Runs
open Runs

private theorem word_sandwich (l x r : Nat) :
    word (ones l ++ [x] ++ ones r) = bars l ++ gaps (x-1) ++ bars r := by
  rw [word_post (by simp), word_pre l (by simp), word_part]

/-- Row (3.1), including the case in which an end is a singleton. -/
theorem transpose31 (x y m : Nat) :
    transpose ([x] ++ ones m ++ [y]) =
      ones (y-1) ++ [m+2] ++ ones (x-1) := by
  apply word_injective (transpose_valid _)
  · simp [Valid, ones, List.mem_replicate] <;> intro i hi <;> omega
  rw [word_transpose, word_bridge x m (by simp), word_part,
    word_sandwich, dual_append, dual_append, dual_gaps, dual_gaps, dual_bars]
  simp [List.append_assoc]

/-- Row (3.2). -/
theorem transpose32 (x y m : Nat) (hy : 2 ≤ y) :
    transpose ([x,y] ++ ones m) =
      [m+1] ++ ones (y-2) ++ [2] ++ ones (x-1) := by
  apply word_injective (transpose_valid _)
  · simp [Valid, ones, List.mem_replicate] <;> intro i hi <;> omega
  rw [word_transpose, word_post (by simp), word_pair, word_post (by simp),
    word_bridge _ _ (by simp), word_part, dual_append, dual_append, dual_append,
    dual_bars, dual_bars, dual_gaps, dual_gaps, show y-2+1 = y-1 by omega]
  simp [List.append_assoc]

/-- Row (3.3) away from the degenerate end of the second ribbon. -/
theorem transpose33 (x y m : Nat) (hx : 2 ≤ x) :
    transpose (ones (m+1) ++ [x,y]) =
      ones (y-1) ++ [2] ++ ones (x-2) ++ [m+2] := by
  apply word_injective (transpose_valid _)
  · simp [Valid, ones, List.mem_replicate] <;> intro i hi <;> omega
  rw [word_transpose, word_pre _ (by simp), word_pair,
    List.append_assoc (ones _) _ _, List.append_assoc (ones _) _ _,
    word_pre _ (by simp), word_bridge _ _ (by simp),
    word_part, dual_append, dual_append, dual_append,
    dual_bars, dual_bars, dual_gaps, dual_gaps, show x-2+1 = x-1 by omega]
  simp [List.append_assoc]

/-- Row (3.4). -/
theorem transpose34 (x y m : Nat) (hx : 2 ≤ x) :
    transpose ([1,x] ++ ones m ++ [y]) =
      ones (y-1) ++ [m+2] ++ ones (x-2) ++ [2] := by
  have hs : [1,x] ++ ones m ++ [y] = ones 1 ++ ([x] ++ ones m ++ [y]) := rfl
  apply word_injective (transpose_valid _)
  · simp [Valid, ones, List.mem_replicate] <;> intro i hi <;> omega
  rw [word_transpose, hs, word_pre 1 (by simp), word_bridge x m (by simp), word_part,
    List.append_assoc (ones _) _ _, List.append_assoc (ones _) _ _,
    word_pre _ (by simp), word_bridge _ _ (by simp),
    word_part, dual_append, dual_append, dual_append,
    dual_bars, dual_bars, dual_gaps, dual_gaps, show x-2+1 = x-1 by omega]
  simp [List.append_assoc]

/-- Row (3.5). -/
theorem transpose35 (x y z m : Nat) (hy : 2 ≤ y) :
    transpose ([x] ++ ones m ++ [y,z]) =
      ones (z-1) ++ [2] ++ ones (y-2) ++ [m+2] ++ ones (x-1) := by
  apply word_injective (transpose_valid _)
  · simp [Valid, ones, List.mem_replicate] <;> intro i hi <;> omega
  rw [word_transpose, word_bridge x m (by simp), word_pair, word_post (by simp),
    List.append_assoc (ones _) _ _, List.append_assoc (ones _) _ _,
    word_pre _ (by simp), word_bridge _ _ (by simp),
    word_part, dual_append, dual_append, dual_append, dual_append,
    dual_bars, dual_bars, dual_gaps, dual_gaps, dual_gaps, show y-2+1 = y-1 by omega]
  simp [List.append_assoc]


/-- Boundary of (3.3): a singleton joins the preceding block of ones. -/
theorem transpose33_boundary (y m : Nat) :
    transpose (ones (m+1) ++ [1,y]) = ones (y-1) ++ [m+3] := by
  have e : ones (m+1) ++ [1,y] = [1] ++ ones (m+1) ++ [y] := by
    change ones (m+1) ++ ([1] ++ [y]) = _
    rw [← List.append_assoc, show ones (m+1) ++ [1] = ones (m+2) from
      List.replicate_succ'.symm, show ones (m+2) = [1] ++ ones (m+1) from
      List.replicate_succ]
  rw [e, transpose31]
  simp [ones]

/-- Boundary of (3.4). -/
theorem transpose34_boundary (y m : Nat) :
    transpose ([1,1] ++ ones m ++ [y]) = ones (y-1) ++ [m+3] := by
  have e : [1,1] ++ ones m ++ [y] = [1] ++ ones (m+1) ++ [y] := by
    simp [ones, List.replicate_succ]
  rw [e, transpose31]
  simp [ones]

/-- Boundary of (3.5). -/
theorem transpose35_boundary (z m : Nat) :
    transpose ([2] ++ ones m ++ [1,z]) = ones (z-1) ++ [m+3,1] := by
  have e : [2] ++ ones m ++ [1,z] = [2] ++ ones (m+1) ++ [z] := by
    rw [show ones (m+1) = ones m ++ [1] from List.replicate_succ']
    simp [List.append_assoc]
  rw [e, transpose31]
  simp [ones]

theorem Matches.mapTranspose {α β x y : List Nat} (h : Matches α β x y) :
    Matches (transpose α) (transpose β) (transpose x) (transpose y) := by
  constructor
  · rcases h.1 with h | h
    · exact Or.inl (congrArg transpose h)
    · exact Or.inr ((congrArg transpose h).trans (transpose_reverse _))
  · rcases h.2 with h | h
    · exact Or.inl (congrArg transpose h)
    · exact Or.inr ((congrArg transpose h).trans (transpose_reverse _))

theorem matches_transposed_iff {α β x y : List Nat} (hα : Valid α) (hβ : Valid β)
    (hx : Valid x) (hy : Valid y) :
    Matches (transpose α) (transpose β) x y ↔ Matches α β (transpose x) (transpose y) := by
  constructor
  · intro h
    simpa only [transpose_transpose hα, transpose_transpose hβ] using h.mapTranspose
  · intro h
    simpa only [transpose_transpose hx, transpose_transpose hy] using h.mapTranspose

/-- Direct word calculation for c ≥ 2. All five printed rows are defined. -/
theorem rows31_transposed_regular {α β : List Nat} (hα : Valid α) (hβ : Valid β)
    {a c d : Nat} (ha : 2 ≤ a) (hc : 2 ≤ c) :
    Rows31 (transpose α) (transpose β) (c+d+1) (c+1) (a-2) ↔ Rows32 α β a c d := by
  unfold Rows31 Rows32
  simp (disch := (unfold Valid; refine ⟨by simp, ?_⟩; intro i hi; simp [ones, List.mem_replicate] at hi; omega))
    only [matches_transposed_iff hα hβ]
  simp (disch := omega) only
    [transpose31, transpose32, transpose33, transpose34, transpose35]
  simp only [hc, true_and, Nat.add_sub_cancel, show a-2+2 = a by omega,
    show a-2+1 = a-1 by omega, show c+d+1-(c+1)+1-1 = d by omega,
    show c+1-2 = c-1 by omega, show c+d+1-2 = c+d-1 by omega,
    show c+d+1+1-2 = c+d by omega]

/-- Direct word calculation for c = 1. The first two rows remain literal. -/
theorem rows31_transposed_boundary {α β : List Nat} (hα : Valid α) (hβ : Valid β)
    {a d : Nat} (ha : 2 ≤ a) :
    Rows31 (transpose α) (transpose β) (1+d+1) (1+1) (a-2) ↔
      Rows32 α β a 1 d ∨ BoundaryRows32 α β a d := by
  unfold Rows31 Rows32 BoundaryRows32
  simp (disch := (unfold Valid; refine ⟨by simp, ?_⟩; intro i hi; simp [ones, List.mem_replicate] at hi; omega))
    only [matches_transposed_iff hα hβ]
  simp (disch := omega) only [transpose31, transpose32, transpose33, transpose34, transpose35,
    show 1+1 = 2 by decide, show 2-1 = 1 by decide, transpose33_boundary, transpose34_boundary,
    transpose35_boundary]
  simp [show a-2+2 = a by omega, show a-2+1 = a-1 by omega, show a-2+3 = a+1 by omega,
    show d+1+1-2 = d by omega,
    Nat.add_comm 1 d, ones, or_assoc]

/-- Conjugate partition, computed as in Tom §2.2 by counting the rows
covering each column. Column indices start at zero here. -/
def conjugate (ν : List Nat) : List Nat :=
  (List.range (ν.headD 0)).map fun j => (ν.filter fun x => j < x).length

/-- Conjugation interchanges the two shape parametrizations. -/
theorem conjugate_shape32 {a c d : Nat} (ha : 2 ≤ a) :
    conjugate ([a] ++ twos c ++ ones d) = [c+d+1,c+1] ++ ones (a-2) := by
  let f := fun j : Nat => (([a] ++ twos c ++ ones d).filter fun x => j < x).length
  change (List.range a).map f = _
  have h₀ : f 0 = c+d+1 := by
    simp [f, twos, ones, show 0 < a by omega]
    <;> omega
  have h₁ : f 1 = c+1 := by
    simp [f, twos, ones, show 1 < a by omega]
  have htail : (List.range' 2 (a-2)).map f = ones (a-2) := by
    have h : (List.range' 2 (a-2)).map f =
        (List.range' 2 (a-2)).map (fun _ => 1) := by
      apply List.map_congr_left
      intro j hj
      obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp hj
      have lt : 2 + 1*i < a := by omega
      have n₁ : ¬ 2 + 1*i < 1 := by omega
      have n₂ : ¬ 2 + 1*i < 2 := by omega
      simp only [f, twos, ones, List.filter_append, List.filter_replicate, List.filter_cons,
        List.filter_nil, decide_eq_true_eq, lt, n₁, n₂, ite_true, ite_false]
      rfl
    rw [h, List.map_const', List.length_range']
    rfl
  have hr : List.range a = 0 :: 1 :: List.range' 2 (a-2) := by
    calc
      List.range a = List.range' 0 (a-2+2) := by
        rw [Nat.sub_add_cancel ha, List.range_eq_range']
      _ = _ := by rw [List.range'_succ, List.range'_succ]
  rw [hr, List.map_cons, List.map_cons, h₀, h₁, htail]
  rfl

theorem Legal.left_valid {α β ν : List Nat} (h : Legal α β ν) : Valid α := by
  refine ⟨?_, h.left⟩
  intro he
  apply h.nontrivial
  rw [he]
  rfl

theorem Legal.right_valid {α β ν : List Nat} (h : Legal α β ν) : Valid β := by
  refine ⟨?_, h.right⟩
  have hn := List.length_pos_iff.mpr h.left_valid.1
  rw [h.len_eq] at hn
  exact List.length_pos_iff.mp hn

theorem Legal.two_rows {α β ν : List Nat} (h : Legal α β ν) (hne : α ≠ β) :
    2 ≤ α.length := by
  have hl := h.len_eq
  have hs := h.left_size.trans h.right_size.symm
  match α, β with
  | [], _ => exact False.elim (h.left_valid.1 rfl)
  | [_], [] | [_], _ :: _ :: _ => simp at hl
  | [a], [b] => simp at hs; exact False.elim (hne (by rw [hs]))
  | _ :: _ :: _, _ => simp

private theorem Matches.two_rows {α β x y : List Nat} (h : Matches α β x y)
    (hl : 2 ≤ x.length) : 2 ≤ α.length := by
  rcases h.1 with rfl | rfl
  · exact hl
  · simpa using hl

theorem Rows32.two_rows {α β : List Nat} {a c d : Nat}
    (h : Rows32 α β a c d) (hc : 1 ≤ c) : 2 ≤ α.length := by
  rcases h with h | h | ⟨h₂, h | h | h⟩
  all_goals apply h.two_rows; simp [ones] <;> omega

theorem BoundaryRows32.two_rows {α β : List Nat} {a d : Nat}
    (h : BoundaryRows32 α β a d) : 2 ≤ α.length := by
  rcases h with h | h | h
  all_goals apply h.two_rows; simp [ones] <;> omega

theorem Legal.transpose32 {α β : List Nat} {a c d : Nat}
    (h : Legal α β ([a] ++ twos c ++ ones d)) (ha : 2 ≤ a) (hc : 1 ≤ c)
    (hr : 2 ≤ α.length) :
    Legal (transpose α) (transpose β) ([c+d+1,c+1] ++ ones (a-2)) := by
  have hlen := transpose_length h.left_valid
  have hlen' := transpose_length h.right_valid
  have hl := h.len_eq
  have hs := h.left_size.trans h.right_size.symm
  have hs' : ([a] ++ twos c ++ ones d).sum = ([c+d+1,c+1] ++ ones (a-2)).sum := by
    simp [twos, ones, List.sum_replicate_nat]
    omega
  refine ⟨(transpose_valid _).2, (transpose_valid _).2, ?_, by omega,
    (transpose_sum h.left_valid).trans (h.left_size.trans hs'),
    (transpose_sum h.right_valid).trans (h.right_size.trans hs'), ?_⟩
  · constructor
    · intro n hn
      simp [ones, List.mem_replicate] at hn
      omega
    · simp [ones, List.pairwise_cons, List.pairwise_replicate, List.mem_replicate]
      <;> (repeat' first | constructor | intro) <;> omega
  · intro he
    have he' := congrArg List.sum he
    rw [transpose_sum h.left_valid, List.sum_replicate_nat, Nat.mul_one] at he'
    omega

theorem cases31_shape {α β : List Nat} {x y z : Nat} (hy : 2 ≤ y) (hx : y ≤ x) :
    Cases31 α β ([x,y] ++ ones z) ↔ Rows31 α β x y z := by
  constructor
  · rintro ⟨a,b,d,_,_,h,hr⟩
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨rfl,rfl,h⟩ := h
    have he : z = d := by simpa [ones] using congrArg List.length h
    rwa [he]
  · intro h
    exact ⟨x,y,z,hy,hx,rfl,h⟩

/-- This is the symmetric-function input, not a combinatorial assumption
about which triples occur in either table. -/
def OmegaInvariant (E : List Nat → List Nat → List Nat → Prop) : Prop :=
  ∀ α β ν, Legal α β ν → (E α β ν ↔ E (transpose α) (transpose β) (conjugate ν))

theorem classify_transposed {E : List Nat → List Nat → List Nat → Prop}
    (h31 : Theorem31 E) (hω : OmegaInvariant E)
    {α β : List Nat} {a c d : Nat} (h : Legal α β ([a] ++ twos c ++ ones d))
    (ha : 2 ≤ a) (hc : 1 ≤ c) (hr : 2 ≤ α.length) :
    E α β ([a] ++ twos c ++ ones d) ↔
      Rows32 α β a c d ∨ (c = 1 ∧ BoundaryRows32 α β a d) := by
  have ht := h.transpose32 ha hc hr
  have h₃ : third ([c+d+1,c+1] ++ ones (a-2)) ≤ 1 := by
    cases (a-2) <;> simp [third, ones, List.replicate_succ]
  rw [hω _ _ _ h, conjugate_shape32 ha, h31 _ _ _ ht h₃,
    cases31_shape (by omega) (by omega)]
  by_cases h₁ : c = 1
  · subst c
    simpa only [true_and, eq_self] using
      (rows31_transposed_boundary (d := d) h.left_valid h.right_valid ha)
  · simpa only [h₁, false_and, or_false] using
      (rows31_transposed_regular (c := c) (d := d) h.left_valid h.right_valid ha (by omega))

theorem Cases31.second_ge {α β ν : List Nat} (h : Cases31 α β ν) : 2 ≤ second ν := by
  obtain ⟨a,b,d,hb,_,rfl,_⟩ := h
  exact hb

/-- When ν₂ = 2, the sequence after ν₁ is a nonempty block of twos,
followed by a possibly empty block of ones. -/
theorem shape32 {ν : List Nat} (hp : Partition ν) (h₂ : second ν = 2) :
    ∃ a c d, 2 ≤ a ∧ 1 ≤ c ∧ ν = [a] ++ twos c ++ ones d := by
  match ν with
  | [] | [_] => simp [second] at h₂
  | a :: b :: xs =>
    change b = 2 at h₂
    subst b
    obtain ⟨hpos, hsort⟩ := hp
    obtain ⟨hhead, hsort⟩ := List.pairwise_cons.mp hsort
    obtain ⟨htail, hsort⟩ := List.pairwise_cons.mp hsort
    obtain ⟨c,d,he⟩ := twos_ones_of_le_two
      (fun i hi => hpos i (by simp [hi])) hsort htail
    refine ⟨a,c+1,d,hhead 2 (by simp),by omega,?_⟩
    rw [he]
    simp [twos, List.replicate_succ]

/-- Tom Corollary 3.2, with the three boundary expressions of (3.8)–(3.10)
interpreted by transposing (3.3)–(3.5). No Schur calculation occurs here. -/
theorem corollary32_of_theorem31 {E : List Nat → List Nat → List Nat → Prop}
    (h31 : Theorem31 E) (hω : OmegaInvariant E) (hne : ∀ α ν, ¬ E α α ν) :
    Corollary32Extended E := by
  intro α β ν h h₂
  constructor
  · intro he
    have hr : 2 ≤ α.length := h.two_rows (by
      intro hab
      subst β
      exact hne _ _ he)
    have he₂ : second ν = 2 := by
      apply Classical.byContradiction
      intro hn
      have h₃ : third ν ≤ 1 := by
        match ν with
        | [] | [_] | [_,_] => simp [third]
        | a :: b :: x :: xs =>
          have hx := (List.pairwise_cons.mp (List.pairwise_cons.mp h.shape.2).2).1 x (by simp)
          change b ≤ 2 at h₂
          change b ≠ 2 at hn
          change x ≤ 1
          omega
      have := ((h31 _ _ _ h h₃).mp he).second_ge
      omega
    obtain ⟨a,c,d,ha,hc,rfl⟩ := shape32 h.shape he₂
    rcases (classify_transposed h31 hω h ha hc hr).mp he with t | ⟨rfl,t⟩
    · exact Or.inl ⟨a,c,d,ha,hc,rfl,t⟩
    · exact Or.inr ⟨a,d,ha,rfl,t⟩
  · rintro (⟨a,c,d,ha,hc,rfl,t⟩ | ⟨a,d,ha,rfl,t⟩)
    · exact (classify_transposed h31 hω h ha hc (t.two_rows hc)).mpr (Or.inl t)
    · exact (classify_transposed (c := 1) (a := a) (d := d) h31 hω h ha
        (by decide) t.two_rows).mpr (Or.inr ⟨rfl,t⟩)

/-- The repaired and literal versions coincide off the overlap with
Theorem 3.1. In this region there is no negative exponent. -/
theorem corollary32_regular {E : List Nat → List Nat → List Nat → Prop}
    (h32 : Corollary32Extended E) {α β ν : List Nat} (h : Legal α β ν)
    (h₂ : second ν ≤ 2) (h₃ : 2 ≤ third ν) : E α β ν ↔ Cases32 α β ν := by
  rw [h32 _ _ _ h h₂]
  constructor
  · rintro (t | t)
    · exact t
    · have := t.cases31.third_le
      omega
  · exact Or.inl

/-- In the overlap, the three additional pairs disappear upon taking the
union with the original first table, so the target remains unchanged. -/
theorem tomCases_iff_extended (α β ν : List Nat) :
    TomCases α β ν ↔ Cases31 α β ν ∨ Cases32Extended α β ν ∨ CasesB α β ν := by
  constructor
  · rintro (t | t | t)
    · exact Or.inl t
    · exact Or.inr (Or.inl (Or.inl t))
    · exact Or.inr (Or.inr t)
  · rintro (t | (t | t) | t)
    · exact Or.inl t
    · exact Or.inr (Or.inl t)
    · exact Or.inl t.cases31
    · exact Or.inr (Or.inr t)

/-- Conjecture 4.1 reduced to three classification/degree results and two
general properties of the relation. -/
theorem combine_using_transposition (E : List Nat → List Nat → List Nat → Prop)
    (h31 : Theorem31 E) (hω : OmegaInvariant E) (hne : ∀ α ν, ¬ E α α ν)
    (hA : TheoremA E) (hB : TheoremB E) : Conjecture41 E :=
  combine E h31 (corollary32_of_theorem31 h31 hω hne) hA hB

/-- A small witness for the specialization issue. This is a statement about
membership in the displayed tables, independent of the Schur identity.
With α = 22, β = 13 and ν = 22, row (3.1) applies. No row of Corollary
3.2 with nonnegative exponents fits, but the c = 1 boundary does. -/
theorem literal_boundary_gap :
    Legal [2,2] [1,3] [2,2] ∧ Cases31 [2,2] [1,3] [2,2] ∧
    BoundaryCases32 [2,2] [1,3] [2,2] ∧ ¬ Cases32 [2,2] [1,3] [2,2] := by
  refine ⟨?_, ⟨2,2,0,by decide,by decide,rfl,Or.inl ⟨Or.inl rfl,Or.inl rfl⟩⟩,
    ⟨2,0,by decide,rfl,Or.inl ⟨Or.inl rfl,Or.inl rfl⟩⟩, ?_⟩
  · refine ⟨?_, ?_, ⟨?_, ?_⟩, rfl, rfl, rfl, by decide⟩
    all_goals simp [Composition, List.pairwise_cons] <;> intro n hn <;> omega
  · rintro ⟨a,c,d,_,hc,h,ht⟩
    have len := congrArg List.length h
    simp [ones, twos] at len
    have ec : c = 1 := by omega
    have ed : d = 0 := by omega
    subst c d
    simp [twos, ones] at h
    subst a
    simp [Rows32, Matches, ones] at ht

end Tom41
