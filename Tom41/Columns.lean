import Tom41.Tableaux
import Tom41.Cut
import Tom41.Classification

/-!
# Column strictness in absolute coordinates

Tom §2.2–2.3. The grid is read from top to bottom, and each row from
left to right. At a fixed absolute column every intervening row has a
cell. Hence tests on consecutive rows suffice to compare any two rows.
-/
namespace Tom41.Tableaux.Columns
open Diagram

def Shape : Diagram → Row → Prop
  | straight, s => Partition s
  | ribbon, s => Composition s

/-- Absolute column of the first box of a row, given the rows below it. -/
def start : Diagram → Grid → Nat
  | straight, _ => 0
  | ribbon, t => Cut.offset (t.map List.length)

/-- Entry a at row i and absolute column j. Both indices are zero-based. -/
def Entry (k : Diagram) : Grid → Nat → Nat → Nat → Prop
  | [], _, _, _ => False
  | r :: t, 0, j, a => ∃ x, r[x]? = some a ∧ j = start k t + x
  | _ :: t, i+1, j, a => Entry k t i j a

/-- Strict increase between arbitrary rows in the same absolute column. -/
def Strict (k : Diagram) (t : Grid) : Prop :=
  ∀ i m j a b, i < m → Entry k t i j a → Entry k t m j b → a < b

theorem ribbon_cell (t : Grid) (i j : Nat) :
    (∃ a, Entry ribbon t i j a) ↔ Cut.RowCell (t.map List.length) i j := by
  induction t generalizing i with
  | nil => simp [Entry,Cut.RowCell]
  | cons r t ih =>
    cases i with
    | zero =>
      simp only [Entry,List.map_cons,Cut.RowCell,start,Cut.offset]
      constructor
      · rintro ⟨a,x,hx,h⟩
        have := (List.getElem?_eq_some_iff.mp hx).choose
        omega
      · rintro ⟨h₁,h₂⟩
        let x := j - ((t.map List.length).sum - (t.map List.length).length)
        have hx : x < r.length := by unfold x; omega
        exact ⟨r[x],x,List.getElem?_eq_getElem hx,by unfold x; omega⟩
    | succ i => exact ih i

theorem ribbon_word {t : Grid} {s : Row} (hs : Cut.Valid s) (ht : t.map List.length = s)
    (i j : Nat) : (∃ a, Entry ribbon t i j a) ↔ Cut.Cell (Cut.word s) i j := by
  rw [ribbon_cell,ht,Cut.cell_iff_row hs]

theorem straight_entry (t : Grid) (i j a : Nat) :
    Entry straight t i j a ↔ ∃ r, t[i]? = some r ∧ r[j]? = some a := by
  induction t generalizing i with
  | nil => simp [Entry]
  | cons r t ih =>
    cases i with
    | zero => simp [Entry,start]
    | succ i => simpa [Entry] using ih i

theorem Shape.positive {k : Diagram} {s : Row} (h : Shape k s) : Composition s := by
  cases k with
  | straight => exact h.1
  | ribbon => exact h

theorem Shape.tail {k : Diagram} {r : Row} {t : Grid}
    (h : Shape k ((r::t).map List.length)) : Shape k (t.map List.length) := by
  have hp : Composition (t.map List.length) :=
    fun i hi => h.positive i (List.mem_cons_of_mem _ hi)
  cases k with
  | straight => exact ⟨hp,(List.pairwise_cons.mp h.2).2⟩
  | ribbon => exact hp

theorem start_cons {k : Diagram} {l : Row} {t : Grid}
    (h : Shape k ((l::t).map List.length)) :
    start k (l :: t) = start k t + offset k l := by
  cases k with
  | straight => rfl
  | ribbon =>
    have hv : Cut.Valid (l.length :: t.map List.length) := ⟨by simp,h.positive⟩
    exact Cut.offset_cons hv

/-- Every box in the lower ribbon lies at or to the left of the first
column of the row immediately above it. -/
private theorem right_bound {t : Grid} {i j a : Nat}
    (h : Shape ribbon (t.map List.length)) (e : Entry ribbon t i j a) :
    j ≤ start ribbon t := by
  induction t generalizing i with
  | nil => simp [Entry] at e
  | cons r t ih =>
    rw [start_cons h,offset]
    cases i with
    | zero =>
      obtain ⟨x,hx,hj⟩ := e
      have := (List.getElem?_eq_some_iff.mp hx).choose
      omega
    | succ i => exact Nat.le_trans (ih h.tail e) (Nat.le_add_right _ _)

/-- The top row of a lower subdiagram cannot skip the column shared
by the preceding row and a cell further below. -/
theorem intervening {k : Diagram} {u l : Row} {t : Grid} {i j a b : Nat}
    (h : Shape k ((l::t).map List.length))
    (e : Entry k (u::l::t) 0 j a) (f : Entry k (l::t) i j b) :
    ∃ c, Entry k (l::t) 0 j c := by
  cases k with
  | ribbon =>
    have hj := right_bound h f
    obtain ⟨x,_,he⟩ := e
    have hl := h.positive l.length (by simp)
    have hp : l.length-1 < l.length := by omega
    rw [start_cons h,offset] at he hj
    exact ⟨l[l.length-1],l.length-1,List.getElem?_eq_getElem hp,by omega⟩
  | straight =>
    obtain ⟨r,hr,hj⟩ := (straight_entry _ _ _ _).mp f
    have hm : r.length ∈ (l::t).map List.length :=
      List.mem_map_of_mem (List.mem_of_getElem? hr)
    have hl : r.length ≤ l.length := by
      rcases List.mem_cons.mp hm with eq|hm
      · exact Nat.le_of_eq eq
      · exact (List.pairwise_cons.mp h.2).1 _ hm
    have hp := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hj).choose hl
    exact ⟨l[j],j,List.getElem?_eq_getElem hp,(Nat.zero_add j).symm⟩



theorem adjacent {k : Diagram} {u l : Row} {t : Grid}
    (h : Shape k ((l::t).map List.length)) :
    Above k u l ↔ ∀ j a b, Entry k (u::l::t) 0 j a → Entry k (l::t) 0 j b → a < b := by
  constructor
  · rintro hab j a b ⟨x,hx,ej⟩ ⟨y,hy,ej'⟩
    rw [start_cons h] at ej
    have e : y = offset k l + x := by omega
    rw [e] at hy
    exact hab x a b hx hy
  · intro hab x a b hx hy
    apply hab (start k (l::t) + x) a b ⟨x,hx,rfl⟩
    exact ⟨offset k l + x,hy,by rw [start_cons h,Nat.add_assoc]⟩

theorem strict_iff {k : Diagram} {t : Grid} (h : Shape k (t.map List.length)) :
    ColStrict k t ↔ Strict k t := by
  induction t with
  | nil => simp [ColStrict,Strict,Entry]
  | cons u t ih =>
    have ht := h.tail
    constructor
    · intro hc
      have htail : ColStrict k t := fun i r l hr hl => hc (i+1) r l hr hl
      have hall := (ih ht).mp htail
      intro i m j a b him ha hb
      cases m with
      | zero => omega
      | succ m =>
        cases i with
        | succ i => exact hall i m j a b (by omega) ha hb
        | zero =>
          change Entry k t m j b at hb
          cases t with
          | nil => simp [Entry] at hb
          | cons l t =>
            have hadj := (adjacent (u := u) ht).mp (hc 0 u l rfl rfl)
            cases m with
            | zero => exact hadj j a b ha hb
            | succ m =>
              obtain ⟨c,hc⟩ := intervening ht ha hb
              exact Nat.lt_trans (hadj j a c ha hc) (hall 0 (m+1) j c b (by omega) hc hb)
    · intro hall
      have ht' : Strict k t :=
        fun i m j a b hi ha hb => hall (i+1) (m+1) j a b (Nat.succ_lt_succ hi) ha hb
      intro i r l hr hl
      cases i with
      | succ i => exact (ih ht).mpr ht' i r l hr hl
      | zero =>
        cases t with
        | nil => simp at hl
        | cons v t =>
          simp at hr hl
          subst r l
          exact (adjacent ht).mpr (fun j a b => hall 0 1 j a b (by decide))

theorem ribbon_strict {t : Grid} (h : Composition (t.map List.length)) :
    ColStrict ribbon t ↔ Strict ribbon t :=
  strict_iff h

theorem straight_strict {t : Grid} (h : Partition (t.map List.length)) :
    ColStrict straight t ↔ Strict straight t :=
  strict_iff h

/-- Tom's fibre with column inequalities in arbitrary rows. -/
def Fibre (k : Diagram) (s w : Row) (t : Grid) : Prop :=
  t.map List.length = s ∧ (∀ x ∈ t.flatten, 0 < x) ∧
    RowWeak t ∧ Strict k t ∧ Content t w

theorem tomFibre_iff {k : Diagram} {s : Row} (h : Shape k s) (w : Row) (t : Grid) :
    TomFibre k s w t ↔ Fibre k s w t := by
  constructor
  · rintro ⟨⟨ht,hp,hr,hc⟩,hw⟩
    exact ⟨ht,hp,hr,(strict_iff (ht.symm ▸ h : Shape k (t.map List.length))).mp hc,hw⟩
  · rintro ⟨ht,hp,hr,hc,hw⟩
    exact ⟨⟨ht,hp,hr,(strict_iff (ht.symm ▸ h : Shape k (t.map List.length))).mpr hc⟩,hw⟩

theorem fibre_finite {k : Diagram} {s : Row} (h : Shape k s) (w : Row) :
    ListsExactly (Fibre k s w) ((fillings k s w).map (relabel Nat.succ)) := by
  obtain ⟨hn,hm⟩ := tom_finite k s w
  exact ⟨hn,fun t => (hm t).trans (tomFibre_iff h w t)⟩

theorem card_eq_tomCoeff {k : Diagram} {s : Row} (h : Shape k s) (w : Row) :
    card (Fibre k s w) = tomCoeff k s w := by
  rw [card_eq (fibre_finite h w),List.length_map,tom_eq_coeff]
  rfl

/-- The signed difference of the absolute-column fibres has precisely
the same universal monomial quantifier as the target conjecture. -/
def NearAll (α β ν : Row) : Prop :=
  ∀ w, (card (Fibre ribbon α w) : Int) - card (Fibre ribbon β w) = card (Fibre straight ν w)

theorem near_iff {α β ν : Row} (ha : Composition α) (hb : Composition β) (hs : Partition ν) :
    NearAll α β ν ↔ TomNear α β ν := by
  unfold NearAll TomNear
  simp only [card_eq_tomCoeff (k := ribbon) (s := α) ha,
    card_eq_tomCoeff (k := ribbon) (s := β) hb,card_eq_tomCoeff (k := straight) (s := ν) hs]

theorem conjecture_iff : Conjecture41 NearAll ↔ Conjecture41 TomNear := by
  constructor
  · intro h α β ν hl he
    exact h α β ν hl ((near_iff hl.left hl.right hl.shape).mpr he)
  · intro h α β ν hl he
    exact h α β ν hl ((near_iff hl.left hl.right hl.shape).mp he)


end Tom41.Tableaux.Columns
