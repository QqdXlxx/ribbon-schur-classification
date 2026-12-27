import Std
/-!
# Tom §2.3. Coefficients of series in countably many commuting variables
A word w represents the monomial ∏ (i in w), x_(i+1). All permutations
give the same coefficient. The specification counts positive fillings.
The algorithm arranges the letters of w and checks adjacent rows.
-/
namespace Tom41.Tableaux
abbrev Row := List Nat
abbrev Grid := List Row
inductive Diagram where
  | straight
  | ribbon
  deriving Repr, DecidableEq
open Diagram

/-- Displacement from the row below. See Cut.adjacent_index. -/
def offset : Diagram → Row → Nat
  | straight, _ => 0
  | ribbon, l => l.length - 1

def Above (k : Diagram) (u l : Row) : Prop :=
  ∀ j a b : Nat, u[j]? = some a → l[offset k l + j]? = some b → a < b

def ColStrict (k : Diagram) (t : Grid) : Prop :=
  ∀ i u l, t[i]? = some u → t[i+1]? = some l → Above k u l

def RowWeak (t : Grid) : Prop :=
  ∀ r ∈ t, ∀ i j a b : Nat, i < j → r[i]? = some a → r[j]? = some b → a ≤ b

def SSYT (k : Diagram) (s : Row) (t : Grid) : Prop :=
  t.map List.length = s ∧ (∀ x ∈ t.flatten, 0 < x) ∧ RowWeak t ∧ ColStrict k t

def Content (t : Grid) (w : Row) : Prop :=
  ∀ x, t.flatten.count x = (w.map Nat.succ).count x

def TomFibre (k : Diagram) (s w : Row) (t : Grid) : Prop :=
  SSYT k s t ∧ Content t w

def ListsExactly {α : Type} (P : α → Prop) (ts : List α) : Prop :=
  ts.Nodup ∧ ∀ t, t ∈ ts ↔ P t

/-- All applications here have finite fibres, by tom_finite below. -/
noncomputable def card {α : Type} (P : α → Prop) : Nat := by
  classical
  exact if h : ∃ ts, ListsExactly P ts then h.choose.length else 0

theorem card_eq {α : Type} {P : α → Prop} {ts : List α} (h : ListsExactly P ts) :
    card P = ts.length := by
  have e : ∃ us, ListsExactly P us := ⟨ts,h⟩
  unfold card
  rw [dite_eq_left e]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup e.choose_spec.1 h.1).mpr
  intro x
  rw [e.choose_spec.2, h.2]

noncomputable def tomCoeff (k : Diagram) (s w : Row) := card (TomFibre k s w)

def unique {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: l => if a ∈ l then unique l else a :: unique l

@[simp] theorem mem_unique {α : Type} [DecidableEq α] {a : α} {l : List α} :
    a ∈ unique l ↔ a ∈ l := by
  induction l with
  | nil => simp [unique]
  | cons x xs ih =>
    rw [unique]
    split <;> simp [ih] <;> grind

theorem nodup_unique {α : Type} [DecidableEq α] (l : List α) :
    (unique l).Nodup := by
  induction l with
  | nil => simp [unique]
  | cons x xs ih =>
    rw [unique]
    split <;> simp_all

def arrangements : Nat → Row → List Row
  | 0, _ => [[]]
  | n+1, w => (unique w).flatMap fun x =>
      (arrangements n (w.erase x)).map (x :: ·)

theorem mem_arrangements {n : Nat} {w v : Row} (h : w.length = n) :
    v ∈ arrangements n w ↔ v.Perm w := by
  induction n generalizing w v with
  | zero =>
    have : w = [] := by simpa using h
    subst w
    simp [arrangements]
  | succ n ih =>
    simp only [arrangements, List.mem_flatMap, mem_unique, List.mem_map]
    constructor
    · rintro ⟨x,hx,xs,hxs,rfl⟩
      have hn : (w.erase x).length = n := by simp [List.length_erase_of_mem hx,h]
      exact ((ih hn).mp hxs |>.cons x).trans (List.perm_cons_erase hx).symm
    · intro p
      cases v with
      | nil => have := p.length_eq; simp [h] at this
      | cons x xs =>
        have hx : x ∈ w := p.mem_iff.mp (by simp)
        have hn : (w.erase x).length = n := by simp [List.length_erase_of_mem hx,h]
        exact ⟨x,hx,xs,(ih hn).mpr ((p.trans (List.perm_cons_erase hx)).cons_inv),rfl⟩

def chunk : Row → Row → Grid
  | [], _ => []
  | n :: ns, w => w.take n :: chunk ns (w.drop n)

theorem chunk_flatten (t : Grid) : chunk (t.map List.length) t.flatten = t := by
  induction t with
  | nil => rfl
  | cons x xs ih => simp [chunk, ih]

theorem chunk_spec {s w : Row} (h : w.length = s.sum) :
    (chunk s w).map List.length = s ∧ (chunk s w).flatten = w := by
  induction s generalizing w with
  | nil =>
    have : w = [] := by simpa using h
    simp [this,chunk]
  | cons n ns ih =>
    simp only [List.sum_cons] at h
    obtain ⟨hc,hf⟩ := ih (w := w.drop n) (by simp [h])
    simp [chunk, hc, hf, h]

def grids (s w : Row) : List Grid :=
  if w.length = s.sum then unique ((arrangements w.length w).map (chunk s)) else []

theorem grids_spec (s w : Row) :
    ListsExactly (fun t : Grid => t.map List.length = s ∧ t.flatten.Perm w) (grids s w) := by
  constructor
  · unfold grids
    split
    · exact nodup_unique _
    · simp
  intro t
  simp only [grids]
  split
  next h =>
    simp only [mem_unique, List.mem_map]
    constructor
    · rintro ⟨v,hv,rfl⟩
      have p := (mem_arrangements rfl).mp hv
      obtain ⟨hm,hf⟩ := chunk_spec (s:=s) (p.length_eq.trans h)
      exact ⟨hm, by rw [hf]; exact p⟩
    · rintro ⟨rfl,p⟩
      exact ⟨t.flatten,(mem_arrangements rfl).mpr p,chunk_flatten t⟩
  next h =>
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨rfl,p⟩
    exact h (p.length_eq.symm.trans List.length_flatten)

def ltZip : Row → Row → Bool
  | a::u, b::l => decide (a < b) && ltZip u l
  | _, _ => true

theorem ltZip_iff (u l : Row) :
    ltZip u l = true ↔ ∀ j a b : Nat, u[j]? = some a → l[j]? = some b → a < b := by
  induction u generalizing l with
  | nil => simp [ltZip]
  | cons x u ih =>
    cases l with
    | nil => simp [ltZip]
    | cons y l =>
      simp only [ltZip, Bool.and_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro ⟨h,h'⟩ (_ | j) a b ha hb
        · simp at ha hb; subst a; subst b; exact h
        · exact h' j a b ha hb
      · intro h
        exact ⟨h 0 x y rfl rfl,fun j a b => h (j+1) a b⟩

def cols (k : Diagram) : Grid → Bool
  | u :: l :: rs => ltZip u (l.drop (offset k l)) && cols k (l::rs)
  | _ => true

theorem cols_iff (k : Diagram) (t : Grid) : cols k t = true ↔ ColStrict k t := by
  induction t with
  | nil => simp [cols, ColStrict]
  | cons u t ih =>
    cases t with
    | nil => simp [cols, ColStrict]
    | cons l rs =>
      rw [cols, Bool.and_eq_true, ltZip_iff, ih]
      simp only [List.getElem?_drop]
      change Above k u l ∧ ColStrict k (l :: rs) ↔ _
      constructor
      · rintro ⟨h,h'⟩ (_ | i) v z hv hz
        · simp at hv hz; subst v; subst z; exact h
        · exact h' i v z hv hz
      · intro h
        exact ⟨h 0 u l rfl rfl,fun i v z => h (i+1) v z⟩

def rows (t : Grid) : Bool := t.all fun r => decide (r.Pairwise (· ≤ ·))

theorem rows_iff (t : Grid) : rows t = true ↔ RowWeak t := by
  simp only [rows, List.all_eq_true, decide_eq_true_eq, List.pairwise_iff_getElem]
  constructor
  · intro h r hr i j a b hij ha hb
    obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp hb
    exact h r hr i j hi hj hij
  · intro h r hr i j hi hj hij
    exact h r hr i j _ _ hij (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)

def valid (k : Diagram) (t : Grid) : Bool := rows t && cols k t
def fillings (k : Diagram) (s w : Row) : List Grid := (grids s w).filter (valid k)
def coeff (k : Diagram) (s w : Row) : Nat := (fillings k s w).length

theorem fillings_spec (k : Diagram) (s w : Row) :
    ListsExactly (fun t : Grid =>
      (t.map List.length = s ∧ t.flatten.Perm w) ∧ RowWeak t ∧ ColStrict k t)
      (fillings k s w) := by
  constructor
  · exact List.Pairwise.filter _ (grids_spec s w).1
  intro t
  rw [fillings, List.mem_filter, (grids_spec s w).2 t, valid, Bool.and_eq_true, rows_iff, cols_iff]

/-- Change the alphabet by a strictly increasing embedding on the letters used. -/
def relabel (f : Nat → Nat) (t : Grid) : Grid := t.map (List.map f)

theorem relabel_shape (f : Nat → Nat) (t : Grid) :
    (relabel f t).map List.length = t.map List.length := by
  simp [relabel, List.map_map, Function.comp_def]

theorem relabel_flat (f : Nat → Nat) (t : Grid) :
    (relabel f t).flatten = t.flatten.map f := (List.map_flatten).symm

def IncreasingOn (f : Nat → Nat) (w : Row) :=
  ∀ x ∈ w, ∀ y ∈ w, x < y → f x < f y

theorem relabel_valid {f : Nat → Nat} {k : Diagram} {t : Grid}
    (h : IncreasingOn f t.flatten) (hr : RowWeak t) (hc : ColStrict k t) :
    RowWeak (relabel f t) ∧ ColStrict k (relabel f t) := by
  constructor
  · intro r hm i j a b hij ha hb
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
    simp only [List.getElem?_map, Option.map_eq_some_iff] at ha hb
    obtain ⟨x,hx,rfl⟩ := ha
    obtain ⟨y,hy,rfl⟩ := hb
    have hxy := hr u hu i j x y hij hx hy
    rcases Nat.eq_or_lt_of_le hxy with h' | h'
    · rw [h']; exact Nat.le_refl _
    exact Nat.le_of_lt (h x (List.mem_flatten.mpr ⟨u,hu,List.mem_of_getElem? hx⟩)
      y (List.mem_flatten.mpr ⟨u,hu,List.mem_of_getElem? hy⟩) h')
  · intro i u l hu hl
    simp only [relabel, List.getElem?_map, Option.map_eq_some_iff] at hu hl
    obtain ⟨u',hu',rfl⟩ := hu
    obtain ⟨l',hl',rfl⟩ := hl
    intro j a b ha hb
    have ho : offset k (l'.map f) = offset k l' := by cases k <;> simp [offset]
    rw [ho] at hb
    simp only [List.getElem?_map, Option.map_eq_some_iff] at ha hb
    obtain ⟨x,hx,rfl⟩ := ha
    obtain ⟨y,hy,rfl⟩ := hb
    exact h x (List.mem_flatten.mpr ⟨u',List.mem_of_getElem? hu',List.mem_of_getElem? hx⟩)
      y (List.mem_flatten.mpr ⟨l',List.mem_of_getElem? hl',List.mem_of_getElem? hy⟩)
      (hc i u' l' hu' hl' j x y hx hy)

theorem relabel_cancel {f g : Nat → Nat} {t : Grid}
    (h : ∀ i ∈ t.flatten, g (f i) = i) : relabel g (relabel f t) = t := by
  simp only [relabel,List.map_map]
  conv => rhs; rw [← List.map_id t]
  apply List.map_congr_left
  intro r hr
  change (r.map f).map g = r
  rw [List.map_map]
  conv => rhs; rw [← List.map_id r]
  exact List.map_congr_left fun i hi => h i (List.mem_flatten.mpr ⟨r,hr,hi⟩)

theorem mapped_nodup {α β : Type} {l : List α} {f : α → β} {g : β → α}
    (d : l.Nodup) (hinv : ∀ x ∈ l, g (f x) = x) : (l.map f).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ d
  intro x y hx hy hxy h
  exact hxy ((hinv x hx).symm.trans ((congrArg g h).trans (hinv y hy)))

theorem tom_finite (k : Diagram) (s w : Row) :
    ListsExactly (TomFibre k s w) ((fillings k s w).map (relabel Nat.succ)) := by
  constructor
  · apply mapped_nodup (g:=relabel Nat.pred) (fillings_spec k s w).1
    intro t _
    exact relabel_cancel (fun _ _ => rfl)
  intro t
  rw [List.mem_map]
  constructor
  · rintro ⟨u,hm,rfl⟩
    obtain ⟨⟨hs,hp⟩,hr,hc⟩ := (fillings_spec k s w).2 u |>.mp hm
    obtain ⟨hr',hc'⟩ := relabel_valid (f:=Nat.succ) (fun x _ y _ h => Nat.succ_lt_succ h) hr hc
    refine ⟨⟨(relabel_shape _ _).trans hs,?_,hr',hc'⟩,?_⟩
    · intro x hx
      rw [relabel_flat] at hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact Nat.succ_pos _
    · unfold Content
      rw [relabel_flat]
      exact (hp.map _).count_eq
  · rintro ⟨⟨hs,hpos,hr,hc⟩,hw⟩
    have hi : IncreasingOn Nat.pred t.flatten := by
      intro x hx y hy hxy
      have := hpos x hx
      simp only [Nat.pred_eq_sub_one]
      omega
    obtain ⟨hr',hc'⟩ := relabel_valid hi hr hc
    refine ⟨relabel Nat.pred t, ?_, relabel_cancel (fun i hi => Nat.succ_pred_eq_of_pos (hpos i hi))⟩
    apply ((fillings_spec k s w).2 _).mpr
    refine ⟨⟨(relabel_shape _ _).trans hs,?_⟩,hr',hc'⟩
    rw [relabel_flat]
    have hp := (List.perm_iff_count.mpr hw).map Nat.pred
    simpa [List.map_map,Function.comp_def] using hp

/-- Equality coefficient by coefficient for every finite monomial, including
arbitrarily large letter indices, established through a bijective listing. -/
theorem tom_eq_coeff (k : Diagram) (s w : Row) :
    tomCoeff k s w = coeff k s w := by
  unfold tomCoeff
  rw [card_eq (tom_finite k s w),List.length_map]
  rfl

theorem coeff_perm (k : Diagram) (s : Row) {v w : Row} (h : v.Perm w) :
    coeff k s v = coeff k s w := by
  unfold coeff
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (fillings_spec k s v).1 (fillings_spec k s w).1).mpr
  intro t
  rw [(fillings_spec k s v).2, (fillings_spec k s w).2]
  exact and_congr (and_congr Iff.rfl ⟨fun p => p.trans h,fun p => p.trans h.symm⟩) Iff.rfl

theorem homogeneous (k : Diagram) (s w : Row) (h : w.length ≠ s.sum) :
    coeff k s w = 0 := by simp [coeff,fillings,grids,h]

def Near (α β ν : Row) : Prop :=
  ∀ w, coeff ribbon α w = coeff ribbon β w + coeff straight ν w

/-- The literal signed difference, with Tom's positive tableau coefficients. -/
def TomNear (α β ν : Row) : Prop :=
  ∀ w, (tomCoeff ribbon α w : Int) - tomCoeff ribbon β w = tomCoeff straight ν w

theorem near_iff (α β ν : Row) : TomNear α β ν ↔ Near α β ν := by
  simp only [TomNear,Near,tom_eq_coeff]
  constructor <;> intro h w <;> specialize h w <;> omega

def canonical : Row → Nat → Grid
  | [], _ => []
  | n::s, i => List.replicate n i :: canonical s (i+1)

theorem canonical_shape (s : Row) (i : Nat) :
    (canonical s i).map List.length = s := by
  induction s generalizing i <;> simp_all [canonical]

theorem canonical_rows (s : Row) (i : Nat) : rows (canonical s i) = true := by
  simp only [rows, List.all_eq_true, decide_eq_true_eq]
  induction s generalizing i with
  | nil => simp [canonical]
  | cons n s ih =>
    rw [canonical]
    intro r hr
    rcases List.mem_cons.mp hr with rfl | h
    · rw [List.pairwise_iff_getElem]
      intro x y hx hy _
      simp
    · exact ih _ r h

theorem canonical_cols (k : Diagram) (s : Row) (i : Nat) :
    cols k (canonical s i) = true := by
  induction s generalizing i with
  | nil => rfl
  | cons n s ih =>
    cases s with
    | nil => rfl
    | cons m s =>
      simp only [canonical, cols, Bool.and_eq_true]
      refine ⟨?_,ih (i+1)⟩
      rw [ltZip_iff]
      intro j x y hx hy
      rw [List.getElem?_drop] at hy
      have hx' := List.mem_of_getElem? hx
      have hy' := List.mem_of_getElem? hy
      simp at hx' hy'
      omega

theorem nonzero (k : Diagram) (s : Row) :
    0 < coeff k s (canonical s 0).flatten := by
  have h : canonical s 0 ∈ fillings k s (canonical s 0).flatten :=
    ((fillings_spec k s _).2 _).mpr
      ⟨⟨canonical_shape s 0,List.Perm.refl _⟩,(rows_iff _).mp (canonical_rows s 0),
       (cols_iff _ _).mp (canonical_cols k s 0)⟩
  exact List.length_pos_of_mem h

theorem no_self (α ν : Row) : ¬ Near α α ν := by
  intro h
  have h₀ := nonzero straight ν
  specialize h (canonical ν 0).flatten
  omega

theorem equal_weights {α β ν : Row} (h : Near α β ν) :
    α.sum = ν.sum ∧ β.sum = ν.sum := by
  have sz (s : Row) : (canonical s 0).flatten.length = s.sum := by
    rw [List.length_flatten, canonical_shape]
  have ha : α.sum = ν.sum := by
    apply Classical.byContradiction; intro hne
    have he := h (canonical ν 0).flatten
    rw [homogeneous _ _ _ (by rw [sz]; omega)] at he
    have := nonzero straight ν
    omega
  refine ⟨ha,?_⟩
  apply Classical.byContradiction; intro hne
  have he := h (canonical β 0).flatten
  rw [homogeneous _ _ _ (by rw [sz]; omega)] at he
  have := nonzero ribbon β
  omega

end Tom41.Tableaux
