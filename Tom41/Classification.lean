import Std

/-!
# Tom's tables and the reduction to the four constituent results

Sources: F. Tom, arXiv:1810.00533v2, §§2.1, 3 and 4, and
`paper/paper.tex`, §1, Theorems A, B and Table 1.

The relation `E α β ν` is a parameter throughout the reduction. The final
two implications are *conditional* on proofs of the indicated results for
that relation. Nothing here postulates a fact about Schur functions.
-/

namespace Tom41

/-- Parts are read from top to bottom. -/
def Composition (α : List Nat) : Prop := ∀ n ∈ α, 0 < n

def Partition (ν : List Nat) : Prop := Composition ν ∧ ν.Pairwise (· ≥ ·)

/-- The standing hypotheses on α, β, ν in Tom §2.1. -/
structure Legal (α β ν : List Nat) : Prop where
  left : Composition α
  right : Composition β
  shape : Partition ν
  len_eq : α.length = β.length
  left_size : α.sum = ν.sum
  right_size : β.sum = ν.sum
  nontrivial : α ≠ List.replicate α.length 1

/-- Tom indexes parts from 1. Missing parts are zero. -/
def second (ν : List Nat) : Nat := ν[1]?.getD 0
def third (ν : List Nat) : Nat := ν[2]?.getD 0

def ones (n : Nat) : List Nat := List.replicate n 1
def twos (n : Nat) : List Nat := List.replicate n 2

/-- Two independent choices of reversal. Interchanging α and β is excluded. -/
def Matches (α β x y : List Nat) : Prop :=
  (α = x ∨ α = x.reverse) ∧ (β = y ∨ β = y.reverse)

/-- The five ordered pairs (3.1) through (3.5), in the printed order. -/
def Rows31 (α β : List Nat) (a b d : Nat) : Prop :=
  Matches α β ([b] ++ ones d ++ [a]) ([b-1] ++ ones d ++ [a+1]) ∨
  Matches α β ([a,b] ++ ones d) ([b-1,a+1] ++ ones d) ∨
  Matches α β (ones (d+1) ++ [a,b-1]) (ones (d+1) ++ [b-1,a]) ∨
  Matches α β ([1,a] ++ ones d ++ [b-1]) ([1,b-1] ++ ones d ++ [a]) ∨
  Matches α β ([b-1] ++ ones d ++ [b,a-b+1]) ([b] ++ ones d ++ [b-1,a-b+1])

def Cases31 (α β ν : List Nat) : Prop :=
  ∃ a b d : Nat, 2 ≤ b ∧ b ≤ a ∧ ν = [a,b] ++ ones d ∧ Rows31 α β a b d

/-- The five ordered pairs (3.6) through (3.10). The last three rows
contain 1^(c-2), so they are defined only when c ≥ 2. -/
def Rows32 (α β : List Nat) (a c d : Nat) : Prop :=
  Matches α β (ones (c+d) ++ [a] ++ ones c) (ones (c+d+1) ++ [a] ++ ones (c-1)) ∨
  Matches α β ([a-1] ++ ones (c-1) ++ [2] ++ ones (c+d))
    ([a-1] ++ ones (c+d) ++ [2] ++ ones (c-1)) ∨
  (2 ≤ c ∧ (
    Matches α β (ones (c-1) ++ [2] ++ ones (c+d-1) ++ [a])
      (ones (c+d) ++ [2] ++ ones (c-2) ++ [a]) ∨
    Matches α β (ones (c-1) ++ [a] ++ ones (c+d-1) ++ [2])
      (ones (c+d) ++ [a] ++ ones (c-2) ++ [2]) ∨
    Matches α β (ones d ++ [2] ++ ones (c-1) ++ [a] ++ ones (c-1))
      (ones d ++ [2] ++ ones (c-2) ++ [a] ++ ones c)))

def Cases32 (α β ν : List Nat) : Prop :=
  ∃ a c d : Nat, 2 ≤ a ∧ 1 ≤ c ∧ ν = [a] ++ twos c ++ ones d ∧ Rows32 α β a c d

/-- At c = 1 the last three printed rows would contain a negative repetition.
These are their *separately specified* values under transposition. The proof
in Transpose.lean derives them from rows (3.3)–(3.5) via cut words. -/
def BoundaryRows32 (α β : List Nat) (a d : Nat) : Prop :=
  Matches α β ([2] ++ ones d ++ [a]) (ones (d+1) ++ [a+1]) ∨
  Matches α β ([a] ++ ones d ++ [2]) (ones (d+1) ++ [a+1]) ∨
  Matches α β (ones d ++ [2,a]) (ones d ++ [a+1,1])

def BoundaryCases32 (α β ν : List Nat) : Prop :=
  ∃ a d : Nat, 2 ≤ a ∧ ν = [a,2] ++ ones d ∧ BoundaryRows32 α β a d

def Cases32Extended (α β ν : List Nat) : Prop :=
  Cases32 α β ν ∨ BoundaryCases32 α β ν

theorem Matches.reverse_left {α β x y : List Nat} (h : Matches α β x y) :
    Matches α β x.reverse y := by
  exact ⟨by rw [List.reverse_reverse]; exact h.1.symm, h.2⟩

theorem Matches.reverse_right {α β x y : List Nat} (h : Matches α β x y) :
    Matches α β x y.reverse := by
  exact ⟨h.1, by rw [List.reverse_reverse]; exact h.2.symm⟩

/-- The extension does not enlarge Conjecture 4.1. Its first two rows are
(3.1) up to reversal. Its last row is (3.2) with both ribbons reversed. -/
theorem BoundaryCases32.cases31 {α β ν : List Nat} (h : BoundaryCases32 α β ν) :
    Cases31 α β ν := by
  obtain ⟨a,d,ha,rfl,h⟩ := h
  refine ⟨a,2,d,by decide,ha,rfl,?_⟩
  rcases h with h | h | h
  · left
    simpa [ones, List.replicate_succ] using h
  · left
    simpa [ones, List.replicate_succ] using h.reverse_left
  · right; left
    simpa [ones] using h.reverse_left.reverse_right

/-- The six further rows of Conjecture 4.1 in Tom's coordinates.
The shapes a42 and 3322 1^d are encoded by the constraints in rows 5 and 6. -/
def TomRows (α β : List Nat) (a b c d : Nat) : Prop :=
  Matches α β (ones (c+d+1) ++ [a,b-1] ++ ones c)
    (ones (c+d+1) ++ [b-1,a] ++ ones c) ∨
  Matches α β ([b-1] ++ ones (c-1) ++ [2] ++ ones (c+d) ++ [a])
    ([b-1] ++ ones (c+d) ++ [2] ++ ones (c-1) ++ [a]) ∨
  Matches α β (ones c ++ [a,b-1] ++ ones (c-1) ++ [2] ++ ones d)
    (ones c ++ [b-1,a] ++ ones (c-1) ++ [2] ++ ones d) ∨
  Matches α β ([a-b+1,b-1] ++ ones (c-1) ++ [2] ++ ones (c+d) ++ [b-1])
    ([a-b+1,b-1] ++ ones (c+d) ++ [2] ++ ones (c-1) ++ [b-1]) ∨
  (b = 4 ∧ c = 1 ∧ d = 0 ∧ Matches α β [2,a,1,2,1] [2,1,2,a,1]) ∨
  (a = 3 ∧ b = 3 ∧ c = 2 ∧ Matches α β ([2,3] ++ ones (d+2) ++ [2,1])
    ([2] ++ ones (d+2) ++ [2,3,1]))

/-- The six rows on the remaining range ν₃ = 2, ν₂ ≥ 3. -/
def CasesB (α β ν : List Nat) : Prop :=
  ∃ a b c d : Nat, 3 ≤ b ∧ b ≤ a ∧ 1 ≤ c ∧
    ν = [a,b] ++ twos c ++ ones d ∧ TomRows α β a b c d

/-- Inclusive disjunction. In particular, the two five-row tables may overlap. -/
def TomCases (α β ν : List Nat) : Prop :=
  Cases31 α β ν ∨ Cases32 α β ν ∨ CasesB α β ν

/-- Shape in the English paper. The conditions on A,B,C,D are in BParams. -/
def BShape (A B C D : Nat) : List Nat :=
  [A,B+1] ++ twos C ++ ones (D-C-1)

def BParams (A B C D : Nat) : Prop := 2 ≤ B ∧ B < A ∧ 1 ≤ C ∧ C < D

/-- An independent transcription of the six rows of Table 1. -/
def BRows (α β : List Nat) (A B C D : Nat) : Prop :=
  let d := D-C-1
  Matches α β (ones D ++ [A,B] ++ ones C) (ones D ++ [B,A] ++ ones C) ∨
  Matches α β ([B] ++ ones (C-1) ++ [2] ++ ones (D-1) ++ [A])
    ([B] ++ ones (D-1) ++ [2] ++ ones (C-1) ++ [A]) ∨
  Matches α β (ones C ++ [A,B] ++ ones (C-1) ++ [2] ++ ones d)
    (ones C ++ [B,A] ++ ones (C-1) ++ [2] ++ ones d) ∨
  Matches α β ([A-B,B] ++ ones (C-1) ++ [2] ++ ones (D-1) ++ [B])
    ([A-B,B] ++ ones (D-1) ++ [2] ++ ones (C-1) ++ [B]) ∨
  (B = 3 ∧ C = 1 ∧ D = 2 ∧ Matches α β [2,A,1,2,1] [2,1,2,A,1]) ∨
  (A = 3 ∧ B = 2 ∧ C = 2 ∧ Matches α β ([2,3] ++ ones (d+2) ++ [2,1])
    ([2] ++ ones (d+2) ++ [2,3,1]))

def EnglishCasesB (α β ν : List Nat) : Prop :=
  ∃ A B C D, BParams A B C D ∧ ν = BShape A B C D ∧ BRows α β A B C D

/-- The parameter conversion preserves every disjunct, including the
exceptional conditions. Strict inequalities justify all subtractions. -/
theorem tomRows_iff_bRows (α β : List Nat) (A B C D : Nat)
    (h : BParams A B C D) :
    TomRows α β A (B+1) C (D-C-1) ↔ BRows α β A B C D := by
  obtain ⟨_, hBA, _, hCD⟩ := h
  have e₁ : C + (D-C-1) + 1 = D := by omega
  have e₂ : C + (D-C-1) = D-1 := by omega
  have e₃ : A-(B+1)+1 = A-B := by omega
  have e₄ : (B+1 = 4 ∧ C = 1 ∧ D-C-1 = 0) ↔ (B = 3 ∧ C = 1 ∧ D = 2) := by omega
  have e₅ : B+1 = 3 ↔ B = 2 := by omega
  unfold TomRows BRows
  rw [e₁, e₂, e₃]
  simp only [Nat.add_sub_cancel, e₅, ← and_assoc, e₄]

/-- Tom's last table and the English table specify exactly the same triples. -/
theorem casesB_iff_english (α β ν : List Nat) :
    CasesB α β ν ↔ EnglishCasesB α β ν := by
  constructor
  · rintro ⟨a, b, c, d, hb, hba, hc, hv, hr⟩
    have hp : BParams a (b-1) c (c+d+1) := by unfold BParams; omega
    refine ⟨a, b-1, c, c+d+1, hp, ?_, ?_⟩
    · unfold BShape
      rwa [show b-1+1 = b by omega, show c+d+1-c-1 = d by omega]
    · apply (tomRows_iff_bRows _ _ _ _ _ _ hp).mp
      rwa [show b-1+1 = b by omega, show c+d+1-c-1 = d by omega]
  · rintro ⟨A, B, C, D, hp, hv, hr⟩
    have ht := (tomRows_iff_bRows _ _ _ _ _ _ hp).mpr hr
    obtain ⟨hB,hA,hC,_⟩ := hp
    exact ⟨A, B+1, C, D-C-1, by omega, by omega, hC, hv, ht⟩


/-- A weakly decreasing tail of positive parts at most two consists of
a block of twos and a block of ones, either of which may be empty. -/
theorem twos_ones_of_le_two {xs : List Nat}
    (hp : Composition xs) (hs : xs.Pairwise (· ≥ ·)) (hb : ∀ x ∈ xs, x ≤ 2) :
    ∃ c d, xs = twos c ++ ones d := by
  induction xs with
  | nil => exact ⟨0, 0, rfl⟩
  | cons x xs ih =>
    obtain ⟨hall, htail⟩ := List.pairwise_cons.mp hs
    have hx := hp x (by simp)
    have h₂ := hb x (by simp)
    by_cases he : x = 1
    · refine ⟨0, (x :: xs).length, List.eq_replicate_of_mem ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with h | h
      · exact h.trans he
      · have := hall y h
        have := hp y hy
        omega
    · obtain ⟨c, d, h⟩ := ih (fun y hy => hp y (List.mem_cons_of_mem x hy)) htail
        (fun y hy => hb y (List.mem_cons_of_mem x hy))
      refine ⟨c+1, d, ?_⟩
      rw [show x = 2 by omega, h]
      simp only [twos, List.replicate_succ, List.cons_append]

/-- Exhaustiveness of the coordinate choice in Theorem B follows solely
from the partition inequalities. No classification assumption is used. -/
theorem residual_shape {ν : List Nat} (hp : Partition ν)
    (h₂ : 3 ≤ second ν) (h₃ : third ν = 2) :
    ∃ A B C D, BParams A B C D ∧ ν = BShape A B C D := by
  match ν with
  | [] | [_] | [_,_] => simp [third] at h₃
  | a :: b :: x :: xs =>
    change 3 ≤ b at h₂
    change x = 2 at h₃
    subst x
    obtain ⟨hpos, hsort⟩ := hp
    obtain ⟨ha, hsort⟩ := List.pairwise_cons.mp hsort
    have hab := ha b (by simp)
    obtain ⟨_, hsort⟩ := List.pairwise_cons.mp hsort
    obtain ⟨hle, hsort⟩ := List.pairwise_cons.mp hsort
    obtain ⟨c, d, h⟩ := twos_ones_of_le_two
      (fun n hn => hpos n (by simp [hn])) hsort hle
    refine ⟨a, b-1, c+1, c+1+d+1, by unfold BParams; omega, ?_⟩
    unfold BShape
    rw [show b-1+1 = b by omega, show c+1+d+1-(c+1)-1 = d by omega, h]
    simp only [twos, List.replicate_succ, List.cons_append, List.nil_append]

/-- Within a table, the corresponding size restriction on ν holds. -/
theorem Cases31.third_le {α β ν : List Nat} (h : Cases31 α β ν) : third ν ≤ 1 := by
  obtain ⟨a,b,d,_,_,rfl,_⟩ := h
  cases d <;> simp [third, ones, List.replicate_succ]

theorem Cases32.second_eq {α β ν : List Nat} (h : Cases32 α β ν) : second ν = 2 := by
  obtain ⟨a,c,d,_,hc,rfl,_⟩ := h
  cases c with
  | zero => omega
  | succ c => simp [second, twos, List.replicate_succ]

theorem CasesB.range {α β ν : List Nat} (h : CasesB α β ν) :
    third ν = 2 ∧ 3 ≤ second ν := by
  obtain ⟨a,b,c,d,hb,_,hc,rfl,_⟩ := h
  cases c with
  | zero => omega
  | succ c => simp [second, third, twos, List.replicate_succ, hb]

/-! ## Statements on an arbitrary relation

Theorem A has no common-length assumption. Theorem B requires the two
specified sizes, but no equality of lengths. Only the claims taken from
Tom's article use all of `Legal`.
-/

def Theorem31 (E : List Nat → List Nat → List Nat → Prop) : Prop :=
  ∀ α β ν, Legal α β ν → third ν ≤ 1 → (E α β ν ↔ Cases31 α β ν)

/-- Corollary 3.2 with the transposed boundary made explicit. -/
def Corollary32Extended (E : List Nat → List Nat → List Nat → Prop) : Prop :=
  ∀ α β ν, Legal α β ν → second ν ≤ 2 → (E α β ν ↔ Cases32Extended α β ν)

/-- Shorthand for the version with the boundary explicitly restored. -/
abbrev Corollary32 := Corollary32Extended

def TheoremA (E : List Nat → List Nat → List Nat → Prop) : Prop :=
  ∀ α β ν, Composition α → Composition β → Partition ν → E α β ν → third ν ≤ 2

def TheoremB (E : List Nat → List Nat → List Nat → Prop) : Prop :=
  ∀ A B C D α β, BParams A B C D → Composition α → Composition β →
    α.sum = (BShape A B C D).sum → β.sum = (BShape A B C D).sum →
    (E α β (BShape A B C D) ↔ BRows α β A B C D)

def Conjecture41 (E : List Nat → List Nat → List Nat → Prop) : Prop :=
  ∀ α β ν, Legal α β ν → E α β ν → TomCases α β ν

/-- Conditional reduction of Tom's Conjecture 4.1, in its stated direction. -/
theorem combine (E : List Nat → List Nat → List Nat → Prop)
    (h31 : Theorem31 E) (h32 : Corollary32Extended E)
    (hA : TheoremA E) (hB : TheoremB E) : Conjecture41 E := by
  intro α β ν h he
  have ha := hA α β ν h.left h.right h.shape he
  by_cases h₃ : third ν ≤ 1
  · exact Or.inl ((h31 α β ν h h₃).mp he)
  by_cases h₂ : second ν ≤ 2
  · rcases (h32 α β ν h h₂).mp he with ht | ht
    · exact Or.inr (Or.inl ht)
    · exact Or.inl ht.cases31
  obtain ⟨A,B,C,D,hp,rfl⟩ := residual_shape h.shape (by omega) (by omega)
  have hr := (hB A B C D α β hp h.left h.right h.left_size h.right_size).mp he
  exact Or.inr (Or.inr ((casesB_iff_english _ _ _).mpr ⟨A,B,C,D,hp,rfl,hr⟩))

/-- The reverse implication does not require the upper bound of Theorem A. -/
theorem converse (E : List Nat → List Nat → List Nat → Prop)
    (h31 : Theorem31 E) (h32 : Corollary32Extended E) (hB : TheoremB E)
    (α β ν : List Nat) (h : Legal α β ν) (ht : TomCases α β ν) : E α β ν := by
  rcases ht with t | t | t
  · exact (h31 α β ν h t.third_le).mpr t
  · exact (h32 α β ν h (Nat.le_of_eq t.second_eq)).mpr (Or.inl t)
  · obtain ⟨A,B,C,D,hp,rfl,hr⟩ := (casesB_iff_english _ _ _).mp t
    exact (hB A B C D α β hp h.left h.right h.left_size h.right_size).mpr hr

/-- The corresponding conditional classification, with both directions. -/
theorem classify_iff (E : List Nat → List Nat → List Nat → Prop)
    (h31 : Theorem31 E) (h32 : Corollary32Extended E) (hA : TheoremA E) (hB : TheoremB E)
    (α β ν : List Nat) (h : Legal α β ν) :
    E α β ν ↔ TomCases α β ν :=
  ⟨combine E h31 h32 hA hB α β ν h, converse E h31 h32 hB α β ν h⟩

end Tom41
