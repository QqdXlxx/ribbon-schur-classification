import Std

/-!
# Ribbon cut words

The word for a nonempty composition of size N has N − 1 letters.
A true letter crosses a row boundary. Coordinates in the ribbon are zero-based.
No assertion about equality of Schur functions is needed in this file.
-/

namespace Tom41.Cut

abbrev Word := List Bool

/-- The empty composition is excluded: the empty *word* represents [1]. -/
def Valid (a : List Nat) : Prop := a ≠ [] ∧ ∀ n ∈ a, 0 < n

def word : List Nat → Word
  | [] => []
  | [a] => List.replicate (a-1) false
  | a :: b :: t => List.replicate (a-1) false ++ true :: word (b :: t)

def bump : List Nat → List Nat
  | [] => []
  | n :: t => (n+1) :: t

def decode : Word → List Nat
  | [] => [1]
  | true :: w => 1 :: decode w
  | false :: w => bump (decode w)

theorem decode_valid (w : Word) : Valid (decode w) := by
  induction w with
  | nil => simp [decode, Valid]
  | cons b w ih =>
    cases b
    · cases e : decode w with
      | nil => exact False.elim (ih.1 e)
      | cons n t =>
        rw [e] at ih
        simp [decode, e, bump, Valid] at *
        exact ih.2
    · simp [decode, Valid] at *
      exact ih.2

theorem decode_zeros {w : Word} {a : Nat} {r : List Nat}
    (e : decode w = a :: r) (n : Nat) :
    decode (List.replicate n false ++ w) = (a+n) :: r := by
  induction n with
  | zero => simpa using e
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, decode, ih, bump, Nat.add_succ]

@[simp] theorem decode_word {a : List Nat} (ha : Valid a) : decode (word a) = a := by
  induction a with
  | nil => exact False.elim (ha.1 rfl)
  | cons n r ih =>
    have hn := ha.2 n (by simp)
    cases r with
    | nil =>
      have h := decode_zeros (w := []) (a := 1) (r := []) rfl (n-1)
      rw [List.append_nil, show 1 + (n-1) = n by omega] at h
      exact h
    | cons b t =>
      have hrest : Valid (b :: t) :=
        ⟨by simp, fun x hx => ha.2 x (List.mem_cons_of_mem n hx)⟩
      have h := decode_zeros
        (w := true :: word (b :: t)) (a := 1) (r := b :: t)
        (by rw [decode, ih hrest]) (n-1)
      rw [show 1 + (n-1) = n by omega] at h
      exact h

theorem word_bump {a : List Nat} (ha : Valid a) : word (bump a) = false :: word a := by
  cases a with
  | nil => exact False.elim (ha.1 rfl)
  | cons n r =>
    have hn := ha.2 n (by simp)
    cases n with
    | zero => omega
    | succ n => cases r <;> simp [bump, word, List.replicate_succ]

@[simp] theorem word_decode (w : Word) : word (decode w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · rw [decode, word_bump (decode_valid w), ih]
    · rw [decode]
      cases e : decode w with
      | nil => exact False.elim ((decode_valid w).1 e)
      | cons n t =>
        rw [e] at ih
        simp only [word, Nat.sub_self, List.replicate_zero, List.nil_append]
        rw [ih]

theorem word_injective {a b : List Nat} (ha : Valid a) (hb : Valid b)
    (e : word a = word b) : a = b := by
  rw [← decode_word ha, e, decode_word hb]

theorem decode_sum (w : Word) : (decode w).sum = w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · cases e : decode w with
      | nil => exact False.elim ((decode_valid w).1 e)
      | cons n t =>
        simp [decode, e, bump] at *
        omega
    · simp [decode, ih, Nat.add_comm]

theorem word_size {a : List Nat} (ha : Valid a) : (word a).length + 1 = a.sum := by
  rw [← decode_sum, decode_word ha]

theorem decode_length (w : Word) : (decode w).length = w.count true + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · cases e : decode w with
      | nil => exact False.elim ((decode_valid w).1 e)
      | cons n t =>
        simp [decode, e, bump] at *
        omega
    · simp [decode, ih]

theorem word_cuts {a : List Nat} (ha : Valid a) : (word a).count true + 1 = a.length := by
  rw [← decode_length, decode_word ha]

theorem word_append {a b : List Nat} (ha : a ≠ []) (hb : b ≠ []) :
    word (a ++ b) = word a ++ true :: word b := by
  induction a with
  | nil => contradiction
  | cons n t ih =>
    cases t with
    | nil =>
      cases b with
      | nil => contradiction
      | cons m r => rfl
    | cons m t =>
      simp only [List.cons_append, word, List.append_assoc]
      have h := ih (by simp)
      rw [List.cons_append] at h
      rw [h]

theorem word_reverse (a : List Nat) : word a.reverse = (word a).reverse := by
  induction a with
  | nil => rfl
  | cons n t ih =>
    cases t with
    | nil => simp [word]
    | cons m t =>
      rw [List.reverse_cons, word_append (by simp) (by simp), ih]
      simp [word]

theorem valid_reverse {a : List Nat} (ha : Valid a) : Valid a.reverse := by
  simpa [Valid] using ha

theorem decode_reverse (w : Word) : decode w.reverse = (decode w).reverse := by
  rw [← decode_word (valid_reverse (decode_valid w)), word_reverse, word_decode]


/-- The proper partial sums specification, with the option index starting at zero. -/
theorem true_iff_partial_sum {a : List Nat} (ha : Valid a) (i : Nat) :
    (word a)[i]? = some true ↔
      ∃ l r : List Nat, a = l ++ r ∧ l ≠ [] ∧ r ≠ [] ∧ l.sum = i + 1 := by
  constructor
  · intro h
    obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp h
    let p := (word a).take i
    let q := (word a).drop (i+1)
    have hp : p.length = i := List.length_take_of_le (Nat.le_of_lt hi)
    have hw : word a = p ++ true :: q := by
      have hs := List.take_append_drop i (word a)
      rw [List.drop_eq_getElem_cons hi, he] at hs
      exact hs.symm
    have vp := decode_valid p
    have vq := decode_valid q
    refine ⟨decode p, decode q, ?_, vp.1, vq.1, by rw [decode_sum, hp]⟩
    apply word_injective ha
    · exact ⟨by simp [vp.1], fun n hn =>
        (List.mem_append.mp hn).elim (vp.2 n) (vq.2 n)⟩
    · rw [word_append vp.1 vq.1, word_decode, word_decode, hw]
  · rintro ⟨l, r, rfl, hl, hr, hsum⟩
    have hvl : Valid l := ⟨hl, fun n hn => ha.2 n (List.mem_append_left r hn)⟩
    have he : (word l).length = i := Nat.add_right_cancel ((word_size hvl).trans hsum)
    rw [word_append hl hr, List.getElem?_append_right (Nat.le_of_eq he), he, Nat.sub_self]
    rfl

/-- In zero-based coordinates, the vertical steps before a box give its row.
The horizontal steps after it give its column, counted from the left. -/
def Cell (w : Word) (i j : Nat) : Prop :=
  ∃ p q : Word, w = p ++ q ∧ p.count true = i ∧ q.count false = j

def dual (w : Word) : Word := w.reverse.map (!·)

@[simp] theorem dual_append (p q : Word) : dual (p ++ q) = dual q ++ dual p := by
  simp [dual]

@[simp] theorem dual_dual (w : Word) : dual (dual w) = w := by
  simp [dual, List.map_reverse, Function.comp_def]

@[simp] theorem dual_length (w : Word) : (dual w).length = w.length := by
  simp [dual]

theorem count_dual (w : Word) (b : Bool) : (dual w).count b = w.count (!b) := by
  simp only [dual, List.map_reverse, List.count_reverse]
  induction w with
  | nil => rfl
  | cons c w ih => cases b <;> cases c <;> simp_all

theorem Cell.swap {w : Word} {i j : Nat} (h : Cell w i j) : Cell (dual w) j i := by
  obtain ⟨p, q, rfl, rfl, rfl⟩ := h
  exact ⟨dual q, dual p, dual_append _ _, count_dual _ _, count_dual _ _⟩

theorem dual_cell (w : Word) (i j : Nat) : Cell (dual w) j i ↔ Cell w i j :=
  ⟨fun h => by simpa using h.swap, Cell.swap⟩

def transpose (a : List Nat) : List Nat := decode (dual (word a))

@[simp] theorem word_transpose (a : List Nat) : word (transpose a) = dual (word a) :=
  word_decode _

theorem transpose_valid (a : List Nat) : Valid (transpose a) := decode_valid _

@[simp] theorem transpose_transpose {a : List Nat} (ha : Valid a) :
    transpose (transpose a) = a := by
  simp only [transpose, word_decode, dual_dual, decode_word ha]

theorem transpose_sum {a : List Nat} (ha : Valid a) : (transpose a).sum = a.sum := by
  rw [transpose, decode_sum, dual_length, word_size ha]

theorem word_total (w : Word) : w.count true + w.count false = w.length := by
  induction w with
  | nil => rfl
  | cons c w ih => cases c <;> simp <;> omega

theorem transpose_length {a : List Nat} (ha : Valid a) :
    (transpose a).length + a.length = a.sum + 1 := by
  rw [transpose, decode_length, count_dual]
  have h := word_total (word a)
  have k := word_size ha
  have u := word_cuts ha
  simp
  omega

theorem transpose_reverse (a : List Nat) : transpose a.reverse = (transpose a).reverse := by
  unfold transpose
  rw [word_reverse, ← decode_reverse]
  simp [dual, List.map_reverse]


/-- Row i begins at the sum of (part − 1) over all lower rows.
Rows are numbered from the top, columns from the left. -/
def RowCell : List Nat → Nat → Nat → Prop
  | [], _, _ => False
  | a :: r, 0, j => r.sum - r.length ≤ j ∧ j < (r.sum - r.length) + a
  | _ :: r, i+1, j => RowCell r i j

theorem cell_nil (i j : Nat) : Cell [] i j ↔ i = 0 ∧ j = 0 := by
  simp [Cell, eq_comm, and_assoc]

theorem cell_false (w : Word) (i j : Nat) :
    Cell (false :: w) i j ↔ (i = 0 ∧ j = w.count false + 1) ∨ Cell w i j := by
  constructor
  · rintro ⟨p, q, he, rfl, rfl⟩
    cases p with
    | nil => left; simp at he; simp [← he]
    | cons b p =>
      simp at he
      obtain ⟨rfl, rfl⟩ := he
      exact Or.inr ⟨p, q, rfl, by simp, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨p, q, rfl, rfl, rfl⟩)
    · exact ⟨[], false :: w, rfl, rfl, by simp⟩
    · exact ⟨false :: p, q, rfl, by simp, rfl⟩

theorem cell_true (w : Word) (i j : Nat) :
    Cell (true :: w) i j ↔ (i = 0 ∧ j = w.count false) ∨
      ∃ k, i = k+1 ∧ Cell w k j := by
  constructor
  · rintro ⟨p, q, he, rfl, rfl⟩
    cases p with
    | nil => left; simp at he; simp [← he]
    | cons b p =>
      simp at he
      obtain ⟨rfl, rfl⟩ := he
      exact Or.inr ⟨p.count true, by simp, p, q, rfl, rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨k, rfl, p, q, rfl, rfl, rfl⟩)
    · exact ⟨[], true :: w, rfl, rfl, by simp⟩
    · exact ⟨true :: p, q, rfl, by simp, rfl⟩

theorem cell_run (n : Nat) (w : Word) (i j : Nat) :
    Cell (List.replicate n false ++ w) i j ↔
      (i = 0 ∧ w.count false < j ∧ j ≤ w.count false + n) ∨ Cell w i j := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, cell_false, ih]
    simp only [List.count_append, List.count_replicate]
    by_cases h : Cell w i j <;> simp [h] <;> omega

theorem word_noncuts {a : List Nat} (ha : Valid a) :
    (word a).count false = a.sum - a.length := by
  have := word_total (word a)
  have := word_size ha
  have := word_cuts ha
  omega

theorem cell_iff_row {a : List Nat} (ha : Valid a) (i j : Nat) :
    Cell (word a) i j ↔ RowCell a i j := by
  induction a generalizing i with
  | nil => exact False.elim (ha.1 rfl)
  | cons n r ih =>
    have hn := ha.2 n (by simp)
    cases r with
    | nil =>
      rw [word, ← List.append_nil (List.replicate _ _), cell_run, cell_nil]
      cases i <;> simp [RowCell] <;> omega
    | cons b t =>
      have hv : Valid (b :: t) :=
        ⟨by simp, fun x hx => ha.2 x (List.mem_cons_of_mem n hx)⟩
      rw [word, cell_run, cell_true, List.count_cons_of_ne (by decide : true ≠ false),
          word_noncuts hv]
      cases i with
      | zero => simp [RowCell]; omega
      | succ i => simpa [RowCell] using ih hv i

/-- Transposition genuinely exchanges coordinate axes on the ribbon of row lengths a. -/
theorem transpose_row {a : List Nat} (ha : Valid a) (i j : Nat) :
    RowCell (transpose a) j i ↔ RowCell a i j := by
  rw [← cell_iff_row (transpose_valid a), ← cell_iff_row ha, word_transpose, dual_cell]


/-- Absolute column of the leftmost box, expressed using the lower rows. -/
def offset (tailRows : List Nat) := tailRows.sum - tailRows.length

theorem row_skip (p a : List Nat) (i j : Nat) :
    RowCell (p ++ a) (p.length + i) j ↔ RowCell a i j := by
  induction p with
  | nil => simp
  | cons n p ih =>
    rw [List.cons_append, List.length_cons, Nat.succ_add, RowCell, ih]

theorem offset_cons {b : Nat} {r : List Nat} (h : Valid (b :: r)) :
    offset (b :: r) = offset r + (b - 1) := by
  have hb := h.2 b (by simp)
  cases r with
  | nil => simp [offset]
  | cons c t =>
    have hv : Valid (c :: t) :=
      ⟨by simp, fun x hx => h.2 x (List.mem_cons_of_mem b hx)⟩
    have hm := word_size hv
    have ht := word_cuts hv
    have hs := word_total (word (c :: t))
    simp only [offset, List.sum_cons, List.length_cons] at *
    omega

/-- The upper-row local index j lands at lower-row index b−1+j.
Both indices lie inside their rows exactly for j = 0. -/
theorem adjacent_index {b : Nat} {r : List Nat} (h : Valid (b :: r)) (j : Nat) :
    offset (b :: r) + j = offset r + (b - 1 + j) ∧
    (b - 1 + j < b ↔ j = 0) := by
  have hb := h.2 b (by simp)
  rw [offset_cons h]
  omega

/-- Two successive rows share just the leftmost box-column of the upper
row, equivalently the rightmost box-column of the lower row. -/
theorem adjacent_overlap (p r : List Nat) (a b : Nat) (h : Valid (p ++ a :: b :: r)) (j : Nat) :
    Cell (word (p ++ a :: b :: r)) p.length j ∧
    Cell (word (p ++ a :: b :: r)) (p.length+1) j ↔
      j = offset (b :: r) := by
  have hv : Valid (b :: r) :=
    ⟨by simp, fun x hx => h.2 x (List.mem_append_right p (List.mem_cons_of_mem a hx))⟩
  have ha := h.2 a (by simp)
  have hb := hv.2 b (by simp)
  have h0 := row_skip p (a :: b :: r) 0 j
  rw [Nat.add_zero] at h0
  rw [cell_iff_row h, cell_iff_row h, h0, row_skip p _ 1]
  change (offset (b :: r) ≤ j ∧ j < offset (b :: r) + a) ∧
    (offset r ≤ j ∧ j < offset r + b) ↔ j = offset (b :: r)
  rw [offset_cons hv]
  omega


/-- Length of the first row for false and of the rightmost column for true. -/
def edge (b : Bool) (w : Word) : Nat := (w.takeWhile (· == b)).length + 1

theorem edge_pos (b : Bool) (w : Word) : 0 < edge b w := by simp [edge]

theorem edge_false (w : Word) : edge false w = (decode w).headD 0 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · cases e : decode w with
      | nil => exact False.elim ((decode_valid w).1 e)
      | cons n t =>
        simp [edge, decode, e, bump] at *
        omega
    · simp [edge, decode]

theorem edge_true (w : Word) : edge true w = edge false (w.map (!·)) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [edge] at *
    exact ih

theorem end_rows {a : List Nat} (ha : Valid a) :
    edge false (word a) = a.headD 0 ∧
    edge false (word a).reverse = a.reverse.headD 0 := by
  rw [edge_false, edge_false, decode_reverse, decode_word ha]
  exact ⟨rfl, rfl⟩

theorem end_columns (a : List Nat) :
    edge true (word a).reverse = (transpose a).headD 0 ∧
    edge true (word a) = (transpose a).reverse.headD 0 := by
  rw [edge_true, edge_true, edge_false, edge_false, transpose, dual, ← decode_reverse]
  simp [List.map_reverse]

def SamePair {α : Type} (a b c d : α) : Prop := (a = c ∧ b = d) ∨ (a = d ∧ b = c)

theorem SamePair.map {α β : Type} {a b c d : α} (f : α → β)
    (h : SamePair a b c d) : SamePair (f a) (f b) (f c) (f d) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [SamePair]

/-! ## Local proof for the last step of Lemma 7.3

Instead of reading coefficients after multiplying by (1-X)^2, specialize the
geometric products at 4. The size bounds recover the sum of the lengths.
In the remaining sum of two powers of four, the larger exponent is unique.
This argument starts **after** the two specializations of the prefix identity.
-/

/-- Geometric sum [n] evaluated at 4. -/
def geom4 : Nat → Nat
  | 0 => 0
  | n+1 => 1 + 4 * geom4 n

theorem geom4_eq (n : Nat) : 3 * geom4 n + 1 = 4^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [geom4, Nat.pow_succ]; omega

theorem geom4_product (m n : Nat) :
    4^(m+n) + 1 = 9 * (geom4 m * geom4 n) + (4^m + 4^n) := by
  rw [Nat.pow_add, ← geom4_eq m, ← geom4_eq n, Nat.add_mul, Nat.mul_add, Nat.mul_one,
      Nat.one_mul]
  have rearrange : 3 * geom4 m * (3 * geom4 n) = 9 * (geom4 m * geom4 n) := by
    rw [show (9 : Nat) = 3 * 3 by rfl]
    ac_rfl
  rw [rearrange]
  omega

theorem geom4_bounds {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    4^(m+n) < 2 * (9 * (geom4 m * geom4 n)) ∧
    9 * (geom4 m * geom4 n) < 4^(m+n) := by
  have h1 := Nat.pow_le_pow_right (by decide : 0 < 4)
    (show m+1 ≤ m+n by omega)
  have h2 := Nat.pow_le_pow_right (by decide : 0 < 4)
    (show n+1 ≤ m+n by omega)
  rw [Nat.pow_succ] at h1 h2
  have h3 := geom4_product m n
  have h4 := Nat.pow_pos (n := m) (by decide : 0 < 4)
  have h5 := Nat.pow_pos (n := n) (by decide : 0 < 4)
  omega

theorem geom4_pair_sorted {m n p q : Nat}
    (hm : 0 < m) (hp : 0 < p) (hmn : m ≤ n) (hpq : p ≤ q)
    (h : geom4 m * geom4 n = geom4 p * geom4 q) : m = p ∧ n = q := by
  have b1 := geom4_bounds hm (show 0 < n by omega)
  have b2 := geom4_bounds hp (show 0 < q by omega)
  have totals : m + n = p + q := by
    apply Nat.le_antisymm
    · apply Classical.byContradiction
      intro he
      have hl := Nat.pow_le_pow_right (by decide : 0 < 4)
        (show p+q+1 ≤ m+n by omega)
      rw [Nat.pow_succ] at hl
      omega
    · apply Classical.byContradiction
      intro he
      have hl := Nat.pow_le_pow_right (by decide : 0 < 4)
        (show m+n+1 ≤ p+q by omega)
      rw [Nat.pow_succ] at hl
      omega
  have v1 := geom4_product m n
  have v2 := geom4_product p q
  rw [totals, h] at v1
  have heq : 4^m + 4^n = 4^p + 4^q := Nat.add_left_cancel (v1.symm.trans v2)
  clear v1 v2 b1 b2 h
  have vm := Nat.pow_le_pow_right (by decide : 0 < 4) hmn
  have vp := Nat.pow_le_pow_right (by decide : 0 < 4) hpq
  have vn := Nat.pow_pos (n := n) (by decide : 0 < 4)
  have vq := Nat.pow_pos (n := q) (by decide : 0 < 4)
  have vm0 := Nat.pow_pos (n := m) (by decide : 0 < 4)
  have vp0 := Nat.pow_pos (n := p) (by decide : 0 < 4)
  have largest : n = q := by
    apply Nat.le_antisymm
    · apply Classical.byContradiction
      intro he
      have hl := Nat.pow_le_pow_right (by decide : 0 < 4) (show q+1 ≤ n by omega)
      rw [Nat.pow_succ] at hl
      omega
    · apply Classical.byContradiction
      intro he
      have hl := Nat.pow_le_pow_right (by decide : 0 < 4) (show n+1 ≤ q by omega)
      rw [Nat.pow_succ] at hl
      omega
  omega

theorem geom4_pair {m n p q : Nat}
    (hm : 0 < m) (hn : 0 < n) (hp : 0 < p) (hq : 0 < q)
    (h : geom4 m * geom4 n = geom4 p * geom4 q) : SamePair m n p q := by
  rcases Nat.le_total m n with hmn | hnm <;> rcases Nat.le_total p q with hpq | hqp
  · exact Or.inl (geom4_pair_sorted hm hp hmn hpq h)
  · rw [Nat.mul_comm (geom4 p)] at h
    exact Or.inr (geom4_pair_sorted hm hq hmn hqp h)
  · rw [Nat.mul_comm (geom4 m)] at h
    exact Or.inr (geom4_pair_sorted hn hp hnm hpq h).symm
  · rw [Nat.mul_comm (geom4 m), Nat.mul_comm (geom4 p)] at h
    exact Or.inl (geom4_pair_sorted hn hq hnm hqp h).symm


/-- Prefix polynomial of §7 evaluated on the two letters, including the empty prefix. -/
def prefixEval (x y : Nat) : Word → Nat
  | [] => 1
  | b :: w => 1 + (if b then y else x) * prefixEval x y w

def axis (b : Bool) (w : Word) : Nat :=
  if b then prefixEval 0 4 w else prefixEval 4 0 w

theorem axis_eq (b : Bool) (w : Word) : axis b w = geom4 (edge b w) := by
  induction w with
  | nil => cases b <;> rfl
  | cons c w ih =>
    cases b <;> cases c <;>
      simp [axis, edge, prefixEval, geom4] at *
    all_goals rw [ih]

def AxisAgreement (w f : Word) : Prop :=
  ∀ b, axis b w * axis b w.reverse = axis b f * axis b f.reverse

theorem edge_pair {w f : Word} (h : AxisAgreement w f) (b : Bool) :
    SamePair (edge b w) (edge b w.reverse) (edge b f) (edge b f.reverse) := by
  apply geom4_pair (edge_pos ..) (edge_pos ..) (edge_pos ..) (edge_pos ..)
  simpa only [axis_eq] using h b

theorem end_pairs_of_axes {a b : List Nat} (ha : Valid a) (hb : Valid b)
    (h : AxisAgreement (word a) (word b)) :
    SamePair (a.headD 0) (a.reverse.headD 0) (b.headD 0) (b.reverse.headD 0) ∧
    SamePair ((transpose a).reverse.headD 0) ((transpose a).headD 0)
      ((transpose b).reverse.headD 0) ((transpose b).headD 0) := by
  constructor
  · simpa only [(end_rows ha).1, (end_rows ha).2, (end_rows hb).1, (end_rows hb).2]
      using edge_pair h false
  · simpa only [(end_columns a).1, (end_columns a).2, (end_columns b).1, (end_columns b).2]
      using edge_pair h true

def first (w : Word) := w.headD false
def last (w : Word) := first w.reverse

theorem first_of_edge {w : Word} (hw : w ≠ []) :
    first w = decide (edge false w = 1) := by
  cases w with
  | nil => contradiction
  | cons b w => cases b <;> simp [first, edge]

theorem same_letters {w f : Word} (hw : w ≠ []) (hf : f ≠ [])
    (h : SamePair (edge false w) (edge false w.reverse) (edge false f) (edge false f.reverse)) :
    SamePair (first w) (last w) (first f) (last f) := by
  unfold last
  rw [first_of_edge hw, first_of_edge hf, first_of_edge (w := w.reverse) (by simpa),
      first_of_edge (w := f.reverse) (by simpa)]
  exact h.map (fun a => decide (a = 1))

theorem dual_first {w : Word} (hw : w ≠ []) : first (dual w) = !(last w) := by
  unfold last dual
  have hr : w.reverse ≠ [] := by simpa
  cases e : w.reverse with
  | nil => contradiction
  | cons b r => rfl

theorem dual_last {w : Word} (hw : w ≠ []) : last (dual w) = !(first w) := by
  unfold last dual
  rw [List.map_reverse, List.reverse_reverse]
  cases w with
  | nil => contradiction
  | cons b r => rfl


def Ends (w : Word) (b c : Bool) : Prop := first w = b ∧ last w = c

theorem orient {w : Word} (h : first w ≠ last w) :
    ∃ w' : Word, (w' = w ∨ w' = w.reverse) ∧ Ends w' true false := by
  cases e : first w <;> cases l : last w
  · exact False.elim (h (e.trans l.symm))
  · exact ⟨w.reverse, Or.inr rfl, l, by simpa [last] using e⟩
  · exact ⟨w, Or.inl rfl, e, l⟩
  · exact False.elim (h (e.trans l.symm))

/-- The case split at the end of Theorem B. Only the prescribed
orientation changes are made. No interchange of the two words occurs. -/
theorem endpoint_reduction {w f : Word} (hw : w ≠ []) (hf : f ≠ [])
    (h : SamePair (first w) (last w) (first f) (last f)) :
    (∃ w' f' : Word, (w' = w ∨ w' = w.reverse) ∧ (f' = f ∨ f' = f.reverse) ∧
      Ends w' true false ∧ Ends f' true false) ∨
    (Ends w false false ∧ Ends f false false) ∨
    (Ends (dual w) false false ∧ Ends (dual f) false false) := by
  by_cases he : first w = last w
  · have h1 : first f = first w ∧ last f = first w := by
      rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> exact ⟨by grind, by grind⟩
    cases e : first w
    · right; left; simp [Ends, h1, ← he, e]
    · right; right; simp [Ends, dual_first hw, dual_last hw, dual_first hf, dual_last hf,
          h1, ← he, e]
  · have hne : first f ≠ last f := by
      rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> grind
    obtain ⟨w', rw', ew'⟩ := orient he
    obtain ⟨f', rf', ef'⟩ := orient hne
    exact Or.inl ⟨w', f', rw', rf', ew', ef'⟩


/-- [n] evaluated at a general integer t, as in §7. -/
def geometric (t : Int) : Nat → Int
  | 0 => 0
  | n+1 => 1 + t * geometric t n

/-- The prefix-product identity in §7 (label newP), evaluated at arbitrary
natural arguments and compared over the integers. This is a hypothesis,
not a theorem asserting that every Schur near-equality gives the identity. -/
def PrefixIdentity (w f : Word) (B C a b I J : Nat) : Prop :=
  ∀ x y : Nat,
    (↑(prefixEval x y w * prefixEval x y w.reverse) : Int) -
      ↑(prefixEval x y f * prefixEval x y f.reverse) =
    ((y : Int) - x) * (x : Int)^(B-1) * (y : Int)^C *
      geometric x a * geometric y b * (1 - (x : Int)^(a+2*I) * (y : Int)^(b+2*J))

theorem PrefixIdentity.axes {w f : Word} {B C a b I J : Nat}
    (h : PrefixIdentity w f B C a b I J) (hB : 2 ≤ B) (hC : 1 ≤ C) :
    AxisAgreement w f := by
  intro letter
  cases letter
  · have e := h 4 0
    have hz : (0 : Int)^C = 0 := by
      cases C with
      | zero => omega
      | succ c => rw [Int.pow_succ, Int.mul_zero]
    simp only [Int.natCast_zero, hz, Int.mul_zero, Int.zero_mul] at e
    change prefixEval 4 0 w * prefixEval 4 0 w.reverse =
      prefixEval 4 0 f * prefixEval 4 0 f.reverse
    omega
  · have e := h 0 4
    have hz : (0 : Int)^(B-1) = 0 := by
      cases he : B-1 with
      | zero => omega
      | succ c => rw [Int.pow_succ, Int.mul_zero]
    simp only [Int.natCast_zero, hz, Int.mul_zero, Int.zero_mul] at e
    change prefixEval 0 4 w * prefixEval 0 4 w.reverse =
      prefixEval 0 4 f * prefixEval 0 4 f.reverse
    omega

theorem PrefixIdentity.end_pairs {α β : List Nat} {B C a b I J : Nat}
    (h : PrefixIdentity (word α) (word β) B C a b I J)
    (hB : 2 ≤ B) (hC : 1 ≤ C) (hα : Valid α) (hβ : Valid β) :
    SamePair (α.headD 0) (α.reverse.headD 0) (β.headD 0) (β.reverse.headD 0) ∧
    SamePair ((transpose α).reverse.headD 0) ((transpose α).headD 0)
      ((transpose β).reverse.headD 0) ((transpose β).headD 0) :=
  end_pairs_of_axes hα hβ (h.axes hB hC)

theorem PrefixIdentity.cases {w f : Word} {B C a b I J : Nat}
    (h : PrefixIdentity w f B C a b I J) (hB : 2 ≤ B) (hC : 1 ≤ C)
    (hw : w ≠ []) (hf : f ≠ []) :
    (∃ w' f' : Word, (w' = w ∨ w' = w.reverse) ∧ (f' = f ∨ f' = f.reverse) ∧
      Ends w' true false ∧ Ends f' true false) ∨
    (Ends w false false ∧ Ends f false false) ∨
    (Ends (dual w) false false ∧ Ends (dual f) false false) :=
  endpoint_reduction hw hf (same_letters hw hf (edge_pair (h.axes hB hC) false))


/-! ## Ordered monomial coefficients of §2

For the free associative algebra a monomial has a unique cut word.
The following computations concern the signed Boolean-lattice expression
for that monomial. Connecting its abelianization to the tableau generating
series is a separate mathematical step.
-/

/-- Removing the join between two positive parts merges just those parts. -/
theorem word_merge (p q : List Nat) (m n : Nat) (hm : 0 < m) (hn : 0 < n) :
    word (p ++ (m+n) :: q) = word (p ++ [m]) ++ false :: word (n :: q) := by
  have main (r : List Nat) : word ((m+n) :: r) = word [m] ++ false :: word (n :: r) := by
    have h : List.replicate (m+n-1) false =
        List.replicate (m-1) false ++ false :: List.replicate (n-1) false := by
      rw [← List.replicate_succ, List.replicate_append_replicate]
      congr 1
      omega
    cases r with
    | nil => exact h
    | cons k r => simp only [word, h, List.append_assoc, List.cons_append]
  by_cases hp : p = []
  · subst p; exact main q
  · rw [word_append hp (by simp), word_append hp (by simp), main q]
    simp [List.append_assoc]

/-- A mask v retains any subset of the cuts of w, with the same weight. -/
def mask : Word → Word → Bool
  | [], [] => true
  | x :: w, y :: v => (!y || x) && mask w v
  | _, _ => false

theorem mask_iff (w v : Word) : mask w v = true ↔
    w.length = v.length ∧ ∀ i : Nat, v[i]? = some true → w[i]? = some true := by
  induction w generalizing v with
  | nil => cases v <;> simp [mask]
  | cons x w ih =>
    cases v with
    | nil => simp [mask]
    | cons y v =>
      rw [mask, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨h, hl, ht⟩
        refine ⟨by simp [hl], ?_⟩
        intro i
        cases i with
        | zero => cases x <;> cases y <;> simp_all
        | succ i => simpa using ht i
      · rintro ⟨hl, ht⟩
        have h0 := ht 0
        exact ⟨by cases x <;> cases y <;> simp_all,
          by simpa using hl, fun i => by simpa using ht (i+1)⟩

/-- Coarsenings preserve precisely some of the proper partial sums. -/
theorem mask_iff_partial_sums {a b : List Nat} (ha : Valid a) (hb : Valid b) :
    mask (word a) (word b) = true ↔ a.sum = b.sum ∧
      ∀ i, (∃ l r : List Nat, b = l ++ r ∧ l ≠ [] ∧ r ≠ [] ∧ l.sum = i + 1) →
           (∃ l r : List Nat, a = l ++ r ∧ l ≠ [] ∧ r ≠ [] ∧ l.sum = i + 1) := by
  simp only [mask_iff, true_iff_partial_sum ha, true_iff_partial_sum hb,
    ← word_size ha, ← word_size hb, Nat.add_right_cancel_iff]

theorem mask_append {w v : Word} (hl : w.length = v.length) (w' v' : Word) :
    mask (w ++ w') (v ++ v') = (mask w v && mask w' v') := by
  induction w generalizing v with
  | nil => cases v <;> simp_all [mask]
  | cons x w ih =>
    cases v with
    | nil => simp at hl
    | cons y v =>
      simp only [List.cons_append, mask, ih (by simpa using hl : w.length = v.length),
        Bool.and_assoc]

theorem mask_reverse (w v : Word) : mask w.reverse v.reverse = mask w v := by
  induction w generalizing v with
  | nil => cases v <;> simp [mask]
  | cons x w ih =>
    cases v with
    | nil => simp [mask]
    | cons y v =>
      by_cases h : w.length = v.length
      · rw [List.reverse_cons, List.reverse_cons, mask_append (by simpa)]
        simp [ih, mask, Bool.and_comm]
      · have hz : mask w v = false := by simp [← Bool.not_eq_true, mask_iff, h]
        have hz' : mask (x :: w).reverse (y :: v).reverse = false := by
          simp [← Bool.not_eq_true, mask_iff, h]
        rw [hz', mask, hz, Bool.and_false]


/-- Coefficient of the ordered monomial indexed by v in the signed expansion χ_w. -/
def chiCoeff (w v : Word) : Int := if mask w v then (-1 : Int)^(v.count true) else 0

theorem chiCoeff_reverse (w v : Word) : chiCoeff w.reverse v.reverse = chiCoeff w v := by
  simp [chiCoeff, mask_reverse]

theorem chiCoeff_append {w v : Word} (hl : w.length = v.length) (w' v' : Word) :
    chiCoeff (w ++ w') (v ++ v') = chiCoeff w v * chiCoeff w' v' := by
  unfold chiCoeff
  rw [mask_append hl, List.count_append, Int.pow_add]
  cases mask w v <;> cases mask w' v' <;> simp

theorem chiCoeff_cons (x y : Bool) (w v : Word) :
    chiCoeff (x :: w) (y :: v) =
      if y then (if x then -chiCoeff w v else 0) else chiCoeff w v := by
  cases x <;> cases y <;> cases h : mask w v <;> simp [chiCoeff, mask, h, Int.pow_succ]

/-- Concatenation of the ordered monomials is exactly insertion of a cut
after the homogeneous weight of the first block. -/
def productCoeff (p q v : Word) : Int :=
  if v[p.length]? = some true then
    chiCoeff p (v.take p.length) * chiCoeff q (v.drop (p.length + 1))
  else 0

/-- Signed version of the ordered product in §2, coefficient by coefficient.
This handles arbitrary candidate monomials, even those of incorrect weight. -/
theorem chiCoeff_product (p q v : Word) :
    chiCoeff (p ++ false :: q) v - chiCoeff (p ++ true :: q) v = productCoeff p q v := by
  by_cases h : p.length < v.length
  · let l := v.take p.length
    let r := v.drop (p.length+1)
    have hl : p.length = l.length := (List.length_take_of_le (Nat.le_of_lt h)).symm
    have he : v = l ++ v[p.length] :: r := by
      have e := List.take_append_drop p.length v
      rw [List.drop_eq_getElem_cons h] at e
      exact e.symm
    have eq (c : Bool) :
        chiCoeff (p ++ c :: q) v = chiCoeff p l * chiCoeff (c :: q) (v[p.length] :: r) :=
      (congrArg (chiCoeff (p ++ c :: q)) he).trans (chiCoeff_append hl _ _)
    rw [eq false, eq true, productCoeff, List.getElem?_eq_getElem h,
        chiCoeff_cons, chiCoeff_cons]
    cases v[p.length] <;> simp [l, r, Int.mul_neg]
  · have hz (c : Bool) : mask (p ++ c :: q) v = false := by
      simp [← Bool.not_eq_true, mask_iff]
      omega
    have hv : v[p.length]? = none := List.getElem?_eq_none (by omega)
    simp [chiCoeff, hz, productCoeff, hv]

/-- With the row sign restored the product is the sum of the two ribbons. -/
def ribbonCoeff (w v : Word) : Int := (-1 : Int)^(w.count true) * chiCoeff w v

theorem ribbonCoeff_product (p q v : Word) :
    (-1 : Int)^(p.count true + q.count true) * productCoeff p q v =
      ribbonCoeff (p ++ true :: q) v + ribbonCoeff (p ++ false :: q) v := by
  rw [← chiCoeff_product, ribbonCoeff, ribbonCoeff, List.count_append, List.count_append,
    List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true)]
  rw [← Nat.add_assoc, Int.pow_succ, Int.mul_sub, Int.mul_neg_one, Int.neg_mul]
  omega

theorem ribbonCoeff_reverse (w v : Word) :
    ribbonCoeff w.reverse v.reverse = ribbonCoeff w v := by
  simp [ribbonCoeff, chiCoeff_reverse]


end Tom41.Cut
