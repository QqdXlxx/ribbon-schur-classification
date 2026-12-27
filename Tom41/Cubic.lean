import Tom41.Cut

namespace Tom41.Cut

/-! ## Labelled low-degree terms in §3

Bit x has mathematical position x, so bit 0 is zero. Repeated part sizes
are kept separately when summing over labels.
-/

def bit (w : Word) (x : Nat) : Int :=
  if x = 0 then 0 else if w[x-1]? = some true then 1 else 0

theorem bit_bool (w : Word) (x : Nat) : bit w x = 0 ∨ bit w x = 1 := by
  unfold bit
  split <;> simp <;> grind

theorem bit_reverse (w : Word) (x : Nat) (hx : 0 < x) (hy : x ≤ w.length) :
    bit w.reverse x = bit w (w.length + 1 - x) := by
  have he : w.length - 1 - (x-1) = w.length + 1 - x - 1 := by omega
  simp [bit, List.getElem?_reverse (by omega : x-1 < w.length), he,
    show x ≠ 0 by omega, show w.length + 1 - x ≠ 0 by omega]

theorem chiCoeff_linear {w : Word} {x : Nat} (hsize : w.length + 1 = x) :
    chiCoeff w (word [x]) = 1 := by
  have hm : mask w (List.replicate (x-1) false) = true := by
    rw [mask_iff]
    constructor
    · rw [List.length_replicate]; omega
    · intro i hi
      simp [List.getElem?_replicate] at hi
  simp [word, chiCoeff, hm, List.count_replicate]

theorem chiCoeff_cut {w : Word} {x : Nat} (hx : 0 < x) (hl : x ≤ w.length) (r : Word) :
    chiCoeff w (List.replicate (x-1) false ++ true :: r) =
    -bit w x * chiCoeff (w.drop x) r := by
  have hi : x-1 < w.length := by omega
  have he : w = w.take (x-1) ++ w[x-1] :: w.drop x := by
    have e := List.take_append_drop (x-1) w
    rw [List.drop_eq_getElem_cons hi, show x-1+1 = x by omega] at e
    exact e.symm
  have hs : (w.take (x-1)).length + 1 = x := by
    rw [List.length_take_of_le (Nat.le_of_lt hi)]; omega
  have hc : (w.take (x-1)).length = (List.replicate (x-1) false).length := by
    rw [List.length_replicate]; omega
  have hz : chiCoeff (w.take (x-1)) (List.replicate (x-1) false) = 1 := chiCoeff_linear hs
  conv => lhs; arg 1; rw [he]
  rw [chiCoeff_append hc, hz, Int.one_mul, chiCoeff_cons, bit, List.getElem?_eq_getElem hi]
  cases w[x-1] <;> simp [show x ≠ 0 by omega]

theorem chiCoeff_quadratic {w : Word} {x y : Nat}
    (hx : 0 < x) (hy : 0 < y) (hs : w.length + 1 = x+y) :
    chiCoeff w (word [x,y]) = -bit w x := by
  have hl : x ≤ w.length := by omega
  have he : (w.drop x).length + 1 = y := by rw [List.length_drop]; omega
  rw [word, chiCoeff_cut hx hl, chiCoeff_linear he, Int.mul_one]

theorem chiCoeff_cubic {w : Word} {x y z : Nat}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hs : w.length + 1 = x+y+z) :
    chiCoeff w (word [x,y,z]) = bit w x * bit w.reverse z := by
  have hl : x ≤ w.length := by omega
  have he : (w.drop x).length + 1 = y+z := by rw [List.length_drop]; omega
  have hb : bit (w.drop x) y = bit w (x+y) := by
    simp [bit, List.getElem?_drop, show y ≠ 0 by omega,
      show x + (y-1) = x + y - 1 by omega]
  rw [word, chiCoeff_cut hx hl, chiCoeff_quadratic hy hz he, hb,
    bit_reverse w z hz (by omega), show w.length + 1 - z = x+y by omega, Int.neg_mul_neg]


def quadratic (w : Word) (x y : Nat) : Int :=
  chiCoeff w (word [x,y]) + chiCoeff w (word [y,x])

def triple (w : Word) (x y z : Nat) : Int :=
  chiCoeff w (word [x,y,z]) + chiCoeff w (word [x,z,y]) +
  chiCoeff w (word [y,x,z]) + chiCoeff w (word [y,z,x]) +
  chiCoeff w (word [z,x,y]) + chiCoeff w (word [z,y,x])

def EqualQuadratic (c f : Word) : Prop :=
  ∀ x y, 0 < x → 0 < y → c.length + 1 = x+y → quadratic c x y = quadratic f x y

def diffA (c f : Word) (x : Nat) := bit c x - bit f x
def diffB (c f : Word) (x : Nat) := bit c x - bit f.reverse x

theorem quadratic_eq {w : Word} {x y : Nat} (hx : 0 < x) (hy : 0 < y)
    (hs : w.length + 1 = x+y) : quadratic w x y = -bit w x - bit w.reverse x := by
  rw [quadratic, chiCoeff_quadratic hx hy hs, chiCoeff_quadratic hy hx (by omega),
    bit_reverse w x hx (by omega), show w.length + 1 - x = y by omega]
  omega

theorem EqualQuadratic.sum_bits {c f : Word} (h : EqualQuadratic c f)
    (hs : c.length = f.length) {x : Nat} (hx : 0 < x) (hl : x ≤ c.length) :
    bit c x + bit c.reverse x = bit f x + bit f.reverse x := by
  let y := c.length + 1 - x
  have hy : 0 < y := by omega
  have hh := h x y hx hy (by omega)
  rw [quadratic_eq hx hy (by omega), quadratic_eq hx hy (by omega)] at hh
  omega

theorem EqualQuadratic.swap_bits {c f : Word} (h : EqualQuadratic c f)
    (hs : c.length = f.length) {x : Nat} (hx : 0 < x) (hl : x ≤ c.length) :
    SamePair (bit c x) (bit c.reverse x) (bit f x) (bit f.reverse x) := by
  have e := h.sum_bits hs hx hl
  have := bit_bool c x
  have := bit_bool c.reverse x
  have := bit_bool f x
  have := bit_bool f.reverse x
  unfold SamePair
  omega

theorem EqualQuadratic.disjoint {c f : Word} (h : EqualQuadratic c f)
    (hs : c.length = f.length) {x : Nat} (hx : 0 < x) (hl : x ≤ c.length) :
    diffA c f x * diffB c f x = 0 := by
  rcases h.swap_bits hs hx hl with ⟨e, _⟩ | ⟨e, _⟩ <;> simp [diffA, diffB, e]

theorem EqualQuadratic.odd {c f : Word} (h : EqualQuadratic c f)
    (hs : c.length = f.length) {x : Nat} (hx : 0 < x) (hl : x ≤ c.length) :
    diffA c f (c.length+1-x) = -diffA c f x ∧
    diffB c f (c.length+1-x) = -diffB c f x := by
  have e := h.sum_bits hs hx hl
  have ef := bit_reverse f x hx (by omega)
  have er := bit_reverse f.reverse x hx (by simp; omega)
  rw [List.reverse_reverse, List.length_reverse, ← hs] at er
  rw [← hs] at ef
  unfold diffA diffB
  rw [← bit_reverse c x hx hl, ← ef, ← er]
  omega


theorem triple_eq {w : Word} {x y z : Nat} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hs : w.length + 1 = x+y+z) :
    triple w x y z =
    bit w x * bit w.reverse z + bit w x * bit w.reverse y +
    bit w y * bit w.reverse z + bit w y * bit w.reverse x +
    bit w z * bit w.reverse y + bit w z * bit w.reverse x := by
  rw [triple, chiCoeff_cubic hx hy hz hs, chiCoeff_cubic hx hz hy (by omega),
    chiCoeff_cubic hy hx hz (by omega), chiCoeff_cubic hy hz hx (by omega),
    chiCoeff_cubic hz hx hy (by omega), chiCoeff_cubic hz hy hx (by omega)]

/-- The factorization of the labelled cubic difference in §3, including
triples having repeated parts. -/
theorem EqualQuadratic.triple_factorization {c f : Word} (h : EqualQuadratic c f)
    (hs : c.length = f.length) {x y z : Nat} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hn : c.length + 1 = x+y+z) :
    triple f x y z - triple c x y z =
    (diffA c f x + diffA c f y + diffA c f z) * (diffB c f x + diffB c f y + diffB c f z) := by
  have sx := h.sum_bits hs hx (by omega)
  have sy := h.sum_bits hs hy (by omega)
  have sz := h.sum_bits hs hz (by omega)
  have dx := h.disjoint hs hx (by omega)
  have dy := h.disjoint hs hy (by omega)
  have dz := h.disjoint hs hz (by omega)
  rw [triple_eq hx hy hz (by omega), triple_eq hx hy hz hn]
  unfold diffA diffB at *
  grind


/-! ## The order-three obstruction

For each cell use the five possible states of the two signed bits.
We check only the universal finite sign pattern on nine cells, independent
of weight and arm or leg lengths. The check uses kernel reduction.
This replaces the Hall-rectangle argument of Lemma 3.1. Strict monotonicity
prevents cancellation between terms of opposite sign. The positive
transversals are aei, bfg and cdh in row-major coordinates. The two
nondiagonal positive terms can match only when c and g have the same
index. A repeated index has the same color, so unequal colors certify
differing indices. The conditions in `excludes` use only these facts and
the labelled multiplicities proved below.
-/

namespace RankThree

inductive Shade where
  | empty | posA | negA | posB | negB
  deriving DecidableEq, Repr

open Shade

def Shade.left : Shade → Int
  | posA => 1
  | negA => -1
  | _ => 0

def Shade.right : Shade → Int
  | posB => 1
  | negB => -1
  | _ => 0

def Shade.ofPair (x y : Int) : Shade :=
  if x = 1 then posA else if x = -1 then negA else
  if y = 1 then posB else if y = -1 then negB else empty

theorem shade_rep {x y : Int} (hx : -1 ≤ x ∧ x ≤ 1) (hy : -1 ≤ y ∧ y ≤ 1)
    (h : x*y = 0) :
    (Shade.ofPair x y).left = x ∧ (Shade.ofPair x y).right = y := by
  have hx' : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  have hy' : y = -1 ∨ y = 0 ∨ y = 1 := by omega
  rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;>
    first | decide | contradiction

def score (a b c : Shade) : Int := (a.left + b.left + c.left) * (a.right + b.right + c.right)

def every (p : Shade → Bool) : Bool :=
  p empty && p posA && p negA && p posB && p negB

theorem every_spec {p : Shade → Bool} (h : every p = true) (s : Shade) : p s = true := by
  simp only [every, Bool.and_eq_true] at h
  cases s <;> simp_all

def excludes (a b c d e f g h i : Shade) : Bool :=
  !decide (score c e g < 0) ||
  !decide (score a f h < 0) ||
  !decide (score b d i < 0) ||
  (decide (score a f h ≠ -1) && decide (f ≠ h)) ||
  (decide (score b d i ≠ -1) && decide (b ≠ d)) ||
  (decide (score b f g ≠ 1) && decide (g ≠ b) && decide (g ≠ f) && decide (g ≠ c)) ||
  (decide (score c d h ≠ 1) && decide (c ≠ d) && decide (c ≠ h) && decide (c ≠ g))

/-- Evaluate the diagonal first, then the other even permutations.
Rejection of an even permutation avoids exploring irrelevant entries. -/
def signCheck : Bool :=
  every fun a => every fun e => every fun i =>
    !decide (score a e i = 1) ||
    every fun b => every fun f => every fun g =>
      !decide (0 < score b f g) ||
      every fun c => every fun d => every fun h =>
        !decide (0 < score c d h) || excludes a b c d e f g h i

set_option maxHeartbeats 1600000 in
theorem signCheck_true : signCheck = true := by decide +kernel


theorem sign_obstruction {a b c d e f g h i : Shade}
    (diag : score a e i = 1)
    (p : 0 < score b f g) (q : 0 < score c d h)
    (r : score c e g < 0) (s : score a f h < 0) (t : score b d i < 0)
    (s' : f ≠ h → score a f h = -1)
    (t' : b ≠ d → score b d i = -1)
    (p' : g ≠ b → g ≠ f → g ≠ c → score b f g = 1)
    (q' : c ≠ d → c ≠ h → c ≠ g → score c d h = 1) : False := by
  have h₁ := every_spec (every_spec (every_spec signCheck_true a) e) i
  simp only [diag, decide_true, Bool.not_true, Bool.false_or] at h₁
  have h₂ := every_spec (every_spec (every_spec h₁ b) f) g
  simp only [p, decide_true, Bool.not_true, Bool.false_or] at h₂
  have h₃ := every_spec (every_spec (every_spec h₂ c) d) h
  simp [q, excludes, r, s, t] at h₃
  grind


/-- Number of bijections from the three labels to one fixed monomial.
All six label orders are considered even if some weights coincide. -/
def lab (x y z a b c : Nat) : Int :=
  (if x = a ∧ y = b ∧ z = c then 1 else 0) +
  (if x = a ∧ y = c ∧ z = b then 1 else 0) +
  (if x = b ∧ y = a ∧ z = c then 1 else 0) +
  (if x = b ∧ y = c ∧ z = a then 1 else 0) +
  (if x = c ∧ y = a ∧ z = b then 1 else 0) +
  (if x = c ∧ y = b ∧ z = a then 1 else 0)

theorem lab_self_pos (a b c : Nat) : 0 < lab a b c a b c := by
  simp [lab]
  split <;> omega

theorem lab_pos (x y z a b c : Nat) : 0 ≤ lab x y z a b c := by
  unfold lab
  repeat' first | apply Int.add_nonneg | split | decide

theorem lab_self {a b c : Nat} (h : a ≠ b) (k : b ≠ c) (l : a ≠ c) :
    lab a b c a b c = 1 := by
  simp [lab, h, k, l]

theorem lab_symm (x y z a b c : Nat) : lab x y z a b c = lab a b c x y z := by
  simp only [lab, and_assoc, and_left_comm, and_comm, eq_comm]
  ac_rfl

/-- Row-major index table, written as a b c / d e f / g h i. -/
structure Strict (a b c d e f g h i : Nat) : Prop where
  ab : a < b
  bc : b < c
  de : d < e
  ef : e < f
  gh : g < h
  hi : h < i
  ad : a < d
  dg : d < g
  be : b < e
  eh : e < h
  cf : c < f
  fi : f < i

/-- Labelled coefficient in the 3-by-3 determinant of h_{index}. -/
def det3 (a b c d e f g h i x y z : Nat) : Int :=
  lab x y z a e i + lab x y z b f g + lab x y z c d h -
  lab x y z c e g - lab x y z a f h - lab x y z b d i

theorem det3_diag {a b c d e f g h i : Nat} (hs : Strict a b c d e f g h i) :
    det3 a b c d e f g h i a e i = 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := hs
  rw [det3, lab_self (by omega) (by omega) (by omega)]
  unfold lab
  repeat rw [ite_eq_right (by omega)]
  rfl


/-- Coefficient identities for all five nonidentity permutations. Opposite
permutation signs always give different monomials by strictness. -/
theorem det3_p {a b c d e f g h i : Nat} (hs : Strict a b c d e f g h i) :
    det3 a b c d e f g h i b f g = lab b f g b f g + lab b f g c d h := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := hs
  have z0 : lab b f g a e i = 0 := by
    unfold lab
    repeat rw [ite_eq_right (by omega)]
    rfl
  have z3 : lab b f g c e g = 0 := by
    unfold lab
    repeat rw [ite_eq_right (by omega)]
    rfl
  have z4 : lab b f g a f h = 0 := by
    unfold lab
    repeat rw [ite_eq_right (by omega)]
    rfl
  have z5 : lab b f g b d i = 0 := by
    unfold lab
    repeat rw [ite_eq_right (by omega)]
    rfl
  rw [det3, z0, z3, z4, z5]
  omega

theorem det3_q {a b c d e f g h i : Nat} (hs : Strict a b c d e f g h i) :
    det3 a b c d e f g h i c d h = lab c d h c d h + lab c d h b f g := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := hs
  have z0 : lab c d h a e i = 0 := by
    unfold lab
    repeat rw [ite_eq_right (by omega)]
    rfl
  have z3 : lab c d h c e g = 0 := by
    unfold lab
    repeat rw [ite_eq_right (by omega)]
    rfl
  have z4 : lab c d h a f h = 0 := by
    unfold lab
    repeat rw [ite_eq_right (by omega)]
    rfl
  have z5 : lab c d h b d i = 0 := by
    unfold lab
    repeat rw [ite_eq_right (by omega)]
    rfl
  rw [det3, z0, z3, z4, z5]
  omega

theorem det3_r {a b c d e f g h i : Nat} (hs : Strict a b c d e f g h i) :
    det3 a b c d e f g h i c e g = -lab c e g c e g := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := hs
  have z0 : lab c e g a e i = 0 := by
    unfold lab
    repeat rw [ite_eq_right (by omega)]
    rfl
  have z1 : lab c e g b f g = 0 := by
    unfold lab
    repeat rw [ite_eq_right (by omega)]
    rfl
  have z2 : lab c e g c d h = 0 := by
    unfold lab
    repeat rw [ite_eq_right (by omega)]
    rfl
  have z4 : lab c e g a f h = 0 := by
    unfold lab
    repeat rw [ite_eq_right (by omega)]
    rfl
  have z5 : lab c e g b d i = 0 := by
    unfold lab
    repeat rw [ite_eq_right (by omega)]
    rfl
  rw [det3, z0, z1, z2, z4, z5]
  omega

theorem det3_s {a b c d e f g h i : Nat} (hs : Strict a b c d e f g h i) :
    det3 a b c d e f g h i a f h = -lab a f h a f h := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := hs
  have z0 : lab a f h a e i = 0 := by
    unfold lab
    repeat rw [ite_eq_right (by omega)]
    rfl
  have z1 : lab a f h b f g = 0 := by
    unfold lab
    repeat rw [ite_eq_right (by omega)]
    rfl
  have z2 : lab a f h c d h = 0 := by
    unfold lab
    repeat rw [ite_eq_right (by omega)]
    rfl
  have z3 : lab a f h c e g = 0 := by
    unfold lab
    repeat rw [ite_eq_right (by omega)]
    rfl
  have z5 : lab a f h b d i = 0 := by
    unfold lab
    repeat rw [ite_eq_right (by omega)]
    rfl
  rw [det3, z0, z1, z2, z3, z5]
  omega

theorem det3_t {a b c d e f g h i : Nat} (hs : Strict a b c d e f g h i) :
    det3 a b c d e f g h i b d i = -lab b d i b d i := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := hs
  have z0 : lab b d i a e i = 0 := by
    unfold lab
    repeat rw [ite_eq_right (by omega)]
    rfl
  have z1 : lab b d i b f g = 0 := by
    unfold lab
    repeat rw [ite_eq_right (by omega)]
    rfl
  have z2 : lab b d i c d h = 0 := by
    unfold lab
    repeat rw [ite_eq_right (by omega)]
    rfl
  have z3 : lab b d i c e g = 0 := by
    unfold lab
    repeat rw [ite_eq_right (by omega)]
    rfl
  have z4 : lab b d i a f h = 0 := by
    unfold lab
    repeat rw [ite_eq_right (by omega)]
    rfl
  rw [det3, z0, z1, z2, z3, z4]
  omega

theorem different_corners {a b c d e f g h i : Nat}
    (hs : Strict a b c d e f g h i) (hn : c ≠ g) : lab b f g c d h = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := hs
  unfold lab
  repeat rw [ite_eq_right (by omega)]
  rfl


/-- No coloring by signed A and B bits realizes all six determinant
coefficients. Repeated indices have the same color automatically. -/
theorem incompatible {a b c d e f g h i : Nat}
    (hs : Strict a b c d e f g h i) (color : Nat → Shade)
    (h₁ : score (color a) (color e) (color i) = det3 a b c d e f g h i a e i)
    (h₂ : score (color b) (color f) (color g) = det3 a b c d e f g h i b f g)
    (h₃ : score (color c) (color d) (color h) = det3 a b c d e f g h i c d h)
    (h₄ : score (color c) (color e) (color g) = det3 a b c d e f g h i c e g)
    (h₅ : score (color a) (color f) (color h) = det3 a b c d e f g h i a f h)
    (h₆ : score (color b) (color d) (color i) = det3 a b c d e f g h i b d i) : False := by
  rw [det3_diag hs] at h₁
  rw [det3_p hs] at h₂
  rw [det3_q hs] at h₃
  rw [det3_r hs] at h₄
  rw [det3_s hs] at h₅
  rw [det3_t hs] at h₆
  refine @sign_obstruction (color a) (color b) (color c) (color d) (color e) (color f)
    (color g) (color h) (color i) h₁ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [h₂]
    exact Int.add_pos_of_pos_of_nonneg (lab_self_pos ..) (lab_pos ..)
  · rw [h₃]
    exact Int.add_pos_of_pos_of_nonneg (lab_self_pos ..) (lab_pos ..)
  · rw [h₄]; have := lab_self_pos c e g; omega
  · rw [h₅]; have := lab_self_pos a f h; omega
  · rw [h₆]; have := lab_self_pos b d i; omega
  · intro hfh
    rw [h₅, lab_self (Nat.ne_of_lt (Nat.lt_trans hs.ab (Nat.lt_trans hs.be hs.ef)))
      (fun hh => hfh (congrArg color hh))
      (Nat.ne_of_lt (Nat.lt_trans hs.ad (Nat.lt_trans hs.de hs.eh)))]
  · intro hbd
    rw [h₆, lab_self (fun hh => hbd (congrArg color hh))
      (Nat.ne_of_lt (Nat.lt_trans hs.de (Nat.lt_trans hs.ef hs.fi)))
      (Nat.ne_of_lt (Nat.lt_trans hs.bc (Nat.lt_trans hs.cf hs.fi)))]
  · intro hgb hgf hgc
    have hb : b ≠ g := fun hh => hgb (congrArg color hh.symm)
    have hf : f ≠ g := fun hh => hgf (congrArg color hh.symm)
    have hc : c ≠ g := fun hh => hgc (congrArg color hh.symm)
    rw [h₂, lab_self (Nat.ne_of_lt (Nat.lt_trans hs.be hs.ef)) hf hb,
        different_corners hs hc]
    rfl
  · intro hcd hch hcg
    have hd : c ≠ d := fun hh => hcd (congrArg color hh)
    have hh' : c ≠ h := fun hh => hch (congrArg color hh)
    have hg : c ≠ g := fun hh => hcg (congrArg color hh)
    rw [h₃, lab_self hd (Nat.ne_of_lt (Nat.lt_trans hs.de hs.eh)) hh',
        lab_symm c d h b f g, different_corners hs hg]
    rfl


/-- Absorb the common determinant sign into color A. -/
def colorAt (c f : Word) (σ : Int) (x : Nat) : Shade :=
  Shade.ofPair (σ * diffA c f x) (diffB c f x)

theorem color_spec {c f : Word} (h : EqualQuadratic c f) (hs : c.length = f.length)
    {σ : Int} (hσ : σ = 1 ∨ σ = -1)
    {x : Nat} (hx : 0 < x) (hl : x ≤ c.length) :
    (colorAt c f σ x).left = σ * diffA c f x ∧
    (colorAt c f σ x).right = diffB c f x := by
  have := bit_bool c x
  have := bit_bool f x
  have := bit_bool f.reverse x
  apply shade_rep
  · unfold diffA
    rcases hσ with rfl | rfl <;> omega
  · unfold diffB
    omega
  · rw [Int.mul_assoc, h.disjoint hs hx hl, Int.mul_zero]

theorem score_eq {c f : Word} (h : EqualQuadratic c f) (hs : c.length = f.length)
    {σ : Int} (hσ : σ = 1 ∨ σ = -1)
    {x y z : Nat} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hn : c.length + 1 = x+y+z)
    {d : Int} (hd : triple f x y z - triple c x y z = σ * d) :
    score (colorAt c f σ x) (colorAt c f σ y) (colorAt c f σ z) = d := by
  have ax := color_spec h hs hσ hx (by omega)
  have ay := color_spec h hs hσ hy (by omega)
  have az := color_spec h hs hσ hz (by omega)
  rw [score, ax.1, ay.1, az.1, ax.2, ay.2, az.2, ← Int.mul_add, ← Int.mul_add,
      Int.mul_assoc, ← h.triple_factorization hs hx hy hz hn, hd, ← Int.mul_assoc]
  rcases hσ with rfl | rfl <;> simp

def frobeniusDet (u₁ u₂ u₃ v₁ v₂ v₃ : Nat) : Nat → Nat → Nat → Int :=
  det3 (u₁+v₁+1) (u₁+v₂+1) (u₁+v₃+1)
       (u₂+v₁+1) (u₂+v₂+1) (u₂+v₃+1)
       (u₃+v₁+1) (u₃+v₂+1) (u₃+v₃+1)

/-- The rank-three case of the determinant obstruction in §3 in labelled
coefficients. Assumes only the quadratic comparison, the common weight,
the increasing arm and leg lists and the proposed cubic identity. -/
theorem exclude {c f : Word} (h : EqualQuadratic c f) (hs : c.length = f.length)
    {u₁ u₂ u₃ v₁ v₂ v₃ : Nat}
    (hu₁ : u₁ < u₂) (hu₂ : u₂ < u₃) (hv₁ : v₁ < v₂) (hv₂ : v₂ < v₃)
    (hw : c.length + 1 = (u₁+v₁+1) + (u₂+v₂+1) + (u₃+v₃+1))
    {σ : Int} (hσ : σ = 1 ∨ σ = -1)
    (hid : ∀ x y z : Nat, 0 < x → 0 < y → 0 < z → c.length+1 = x+y+z →
      triple f x y z - triple c x y z = σ * frobeniusDet u₁ u₂ u₃ v₁ v₂ v₃ x y z) :
    False := by
  have hstrict : Strict (u₁+v₁+1) (u₁+v₂+1) (u₁+v₃+1)
      (u₂+v₁+1) (u₂+v₂+1) (u₂+v₃+1)
      (u₃+v₁+1) (u₃+v₂+1) (u₃+v₃+1) := by constructor <;> omega
  apply incompatible hstrict (colorAt c f σ)
  all_goals
    apply score_eq h hs hσ (by omega) (by omega) (by omega) (by omega)
    exact hid _ _ _ (by omega) (by omega) (by omega) (by omega)

end RankThree


/-- Cubic vanishing in degree greater than three. -/
def EqualCubic (c f : Word) : Prop :=
  ∀ x y z : Nat, 0 < x → 0 < y → 0 < z → c.length+1 = x+y+z →
    triple c x y z = triple f x y z

theorem EqualCubic.vanish {c f : Word} (hc : EqualCubic c f)
    (hq : EqualQuadratic c f) (hs : c.length = f.length) {x y z : Nat}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hn : c.length+1 = x+y+z) :
    diffA c f x + diffA c f y + diffA c f z = 0 ∨
    diffB c f x + diffB c f y + diffB c f z = 0 := by
  have h := hq.triple_factorization hs hx hy hz hn
  rw [hc x y z hx hy hz hn, Int.sub_self] at h
  exact Int.mul_eq_zero.mp h.symm

theorem EqualCubic.inherit {c f : Word} (hc : EqualCubic c f)
    (hq : EqualQuadratic c f) (hs : c.length = f.length) {x y : Nat}
    (hx : 0 < x) (hy : 0 < y) (hl : x ≤ c.length) (hr : y ≤ c.length)
    (ha : diffA c f x ≠ 0) (hb : diffB c f y ≠ 0) :
    let k := (x + y) % (c.length + 1)
    0 < k ∧ (diffA c f k = diffA c f x ∨ diffB c f k = diffB c f y) := by
  have zx := (Int.mul_eq_zero.mp (hq.disjoint hs hx hl)).resolve_left ha
  have zy := (Int.mul_eq_zero.mp (hq.disjoint hs hy hr)).resolve_right hb
  have hne : x + y ≠ c.length + 1 := by
    intro eq
    have o := (hq.odd hs hx hl).2
    rw [show c.length+1-x = y by omega, zx] at o
    omega
  by_cases hsmall : x+y < c.length+1
  · rw [Nat.mod_eq_of_lt hsmall]
    let z := c.length + 1 - (x+y)
    have hv := hc.vanish hq hs hx hy (show 0 < z by omega) (by omega)
    have ho := hq.odd hs (show 0 < x+y by omega) (by omega)
    dsimp [z] at hv
    dsimp
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : c.length+1 ≤ x+y),
        Nat.mod_eq_of_lt (by omega : x+y-(c.length+1) < c.length+1)]
    have hv := hc.vanish hq hs (show 0 < c.length+1-x by omega)
      (show 0 < c.length+1-y by omega) (show 0 < x+y-(c.length+1) by omega) (by omega)
    have ox := hq.odd hs hx hl
    have oy := hq.odd hs hy hr
    dsimp
    omega

theorem EqualCubic.mixed_product {c f : Word} (hc : EqualCubic c f)
    (hq : EqualQuadratic c f) (hs : c.length = f.length) {x y : Nat}
    (hx : 0 < x) (hy : 0 < y) (hl : x ≤ c.length) (hr : y ≤ c.length)
    (ha : diffA c f x ≠ 0) (hb : diffB c f y ≠ 0) :
    let k := (x+y) % (c.length+1)
    diffA c f x * diffB c f y =
      diffA c f x * diffB c f k + diffA c f k * diffB c f y := by
  have h := hc.inherit hq hs hx hy hl hr ha hb
  have hm := Nat.mod_lt (x+y) (by omega : 0 < c.length+1)
  have hd := hq.disjoint hs h.1 (by omega)
  dsimp
  rcases h.2 with e | e <;> rw [← e]
  · rw [hd, Int.zero_add]
  · rw [hd, Int.add_zero]

end Tom41.Cut
