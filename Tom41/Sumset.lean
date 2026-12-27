import Tom41.Descent

/-!
# Signed sums and the period of the common cuts

The stabilizer argument of §3 is by induction on the total size of the two
positive supports. Given H = Stab(P), remove H from Q. If Q is not contained
in H, a full H-coset survives, so Q and its remainder generate the same
subgroup. This avoids formalizing the quotient.
-/

namespace Tom41.Sumset

/-- Exactly the laws of a finite abelian group used by the proof. -/
class FinAbel (G : Type) [Zero G] [Add G] [Neg G] where
  enum : List G
  nodup : enum.Nodup
  complete : ∀ x : G, x ∈ enum
  comm : ∀ x y : G, x + y = y + x
  assoc : ∀ x y z : G, (x+y)+z = x+(y+z)
  zero : ∀ x : G, x + 0 = x
  inv : ∀ x : G, x + -x = 0

instance finAbel (n : Nat) [NeZero n] : FinAbel (Fin n) where
  enum := List.finRange n
  nodup := List.nodup_finRange n
  complete := List.mem_finRange
  comm := by intros; apply Fin.ext; simp only [Fin.val_add, Nat.add_comm]
  assoc := by
    intros; apply Fin.ext
    simp only [Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  zero := Fin.add_zero
  inv := by
    intro x
    apply Fin.ext
    rw [Fin.val_add, Fin.neg_def]
    change (x.val + (n - x.val) % n) % n = 0
    rw [Nat.add_mod_mod, Nat.add_sub_of_le (Nat.le_of_lt x.isLt), Nat.mod_self]

section General
variable {G : Type} [Zero G] [Add G] [Neg G] [FinAbel G]
open FinAbel

theorem cancel (x y : G) : x+y + -y = x := by rw [assoc, inv, zero]

theorem cancel_eq {x y : G} (t : G) (h : x+t = y+t) : x = y := by
  simpa only [cancel] using congrArg (· + -t) h

theorem minus_neg (x : G) : -(-x) = x := by
  apply cancel_eq (-x)
  rw [comm (-(-x)), inv, inv]

theorem minus_sum (x y : G) : -(x+y) = -x + -y := by
  apply cancel_eq (x+y)
  rw [comm (-(x+y)), inv, assoc, comm x y, ← assoc (-y) y x,
    comm (-y), inv, comm 0, zero, comm (-x), inv]

theorem cancel_front (x y : G) : x+y + -x = y := by rw [comm x y, cancel]

noncomputable def items (P : G → Prop) : List G := by
  classical
  exact (FinAbel.enum : List G).filter (fun x => decide (P x))

theorem items_spec {P : G → Prop} {x : G} : x ∈ items P ↔ P x := by
  classical
  simp [items, complete x]

theorem items_nodup (P : G → Prop) : (items P).Nodup := by
  unfold items
  exact List.Nodup.sublist List.filter_sublist FinAbel.nodup

theorem fewer {P Q : G → Prop} (h : ∀ x, P x → Q x)
    {x : G} (hq : Q x) (hp : ¬P x) : (items P).length < (items Q).length := by
  have hh : (x :: items P).Nodup :=
    List.nodup_cons.mpr ⟨fun hx => hp (items_spec.mp hx), items_nodup _⟩
  apply hh.length_le_of_subset
  intro y hy
  rcases List.mem_cons.mp hy with rfl | he
  · exact items_spec.mpr hq
  · exact items_spec.mpr (h _ (items_spec.mp he))

def Stab (P : G → Prop) (t : G) : Prop := ∀ x, P (x+t) ↔ P x

theorem stabilizes {P : G → Prop} {t : G} (h : ∀ x, P x → P (x+t)) : Stab P t := by
  let L := items P
  let M := L.map (·+t)
  have hm : M.Nodup := by
    unfold M List.Nodup
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (show L.Nodup from items_nodup P)
    exact fun {x y} hne he => hne (cancel_eq t he)
  have hs : M ⊆ L := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact items_spec.mpr (h x (items_spec.mp hx))
  intro x
  refine ⟨fun hx => ?_, h x⟩
  have hmem : x+t ∈ M := by
    apply Classical.byContradiction
    intro hne
    have hnd := List.nodup_cons.mpr ⟨hne, hm⟩
    have hsub : (x+t) :: M ⊆ L := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact items_spec.mpr hx
      · exact hs hy'
    have hh := hnd.length_le_of_subset hsub
    simp [M] at hh; omega
  obtain ⟨y,hy,he⟩ := List.mem_map.mp hmem
  rw [← cancel_eq t he]
  exact items_spec.mp hy

/-- The assumptions for P+Q and P−Q imply the other two inclusions
by negation. -/
structure Mixed (P Q : G → Prop) : Prop where
  p : ∃ x, P x
  q : ∃ y, Q y
  p0 : ¬P 0
  q0 : ¬Q 0
  pp : ∀ x, P x → ¬P (-x)
  qq : ∀ y, Q y → ¬Q (-y)
  pq : ∀ x, P x → ¬Q x
  pnq : ∀ x, P x → ¬Q (-x)
  plus : ∀ x y, P x → Q y → P (x+y) ∨ Q (x+y)
  minus : ∀ x y, P x → Q y → P (x + -y) ∨ Q (y + -x)

variable {P Q : G → Prop}

theorem Mixed.symm (h : Mixed P Q) : Mixed Q P := by
  refine ⟨h.q,h.p,h.q0,h.p0,h.qq,h.pp,?_,?_,?_,?_⟩
  · exact fun x hq hp => h.pq _ hp hq
  · intro y hq hp
    exact h.pnq _ hp (by rwa [minus_neg])
  · intro y x hq hp
    rw [comm y x]; exact (h.plus _ _ hp hq).symm
  · exact fun y x hq hp => (h.minus x y hp hq).symm

theorem Mixed.no_double (h : Mixed P Q) {x y : G} (hx : P x) (hy : P y) : ¬Q (x+y) := by
  intro hs
  have hd := h.minus _ _ hx hs
  rw [cancel_front, minus_sum, ← assoc, inv, comm 0, zero] at hd
  exact hd.elim (h.pp y hy) (h.pq _ hy)

/-- Neighborhood of x among those y whose sum belongs to P. -/
def U (P Q : G → Prop) (x y : G) : Prop := Q y ∧ P (x+y)

theorem Mixed.nested (h : Mixed P Q) {x x' y y' : G} (hx : P x) (hx' : P x')
    (hy : U P Q x y) (hy' : U P Q x' y') :
    U P Q x y' ∨ U P Q x' y := by
  by_cases h1 : P (x+y')
  · exact Or.inl ⟨hy'.1,h1⟩
  by_cases h2 : P (x'+y)
  · exact Or.inr ⟨hy.1,h2⟩
  have hq₁ := (h.plus _ _ hx hy'.1).resolve_left h1
  have hq₂ := (h.plus _ _ hx' hy.1).resolve_left h2
  have h₃ : Q (x+y+y') := by
    have hne := h.symm.no_double hq₁ hy.1
    rw [assoc, comm y' y, ← assoc] at hne
    exact (h.plus _ _ hy.2 hy'.1).resolve_left hne
  have hs := h.plus _ _ hx' h₃
  have ha : x' + (x+y+y') = (x+y)+(x'+y') := by
    rw [← assoc, comm x' (x+y), assoc]
  have hb : x' + (x+y+y') = (x'+y)+(x+y') := by
    rw [comm x y, assoc y x y', ← assoc]
  exact False.elim (hs.elim
    (fun he => h.symm.no_double hq₂ hq₁ (hb ▸ he))
    (fun he => h.no_double hy.2 hy'.2 (ha ▸ he)))

theorem least {R : Nat → Prop} (h : ∃ k, R k) :
    ∃ k, R k ∧ ∀ m, R m → k ≤ m := by
  obtain ⟨k,hk⟩ := h
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hm : ∃ m, m < k ∧ R m
    · obtain ⟨m,hl,hr⟩ := hm
      exact ih m hl hr
    · exact ⟨k,hk,fun m hr => Nat.le_of_not_gt (fun hl => hm ⟨m,hl,hr⟩)⟩

theorem Mixed.nontrivial_stab (h : Mixed P Q) :
    (∃ x, P x ∧ Stab Q x) ∨ (∃ y, Q y ∧ Stab P y) := by
  obtain ⟨a,ha⟩ := h.p
  obtain ⟨k,⟨x,hx,he⟩,hmin⟩ := least
    (R := fun n => ∃ x, P x ∧ (items (U P Q x)).length = n) ⟨_,a,ha,rfl⟩
  by_cases hm : ∃ y, U P Q x y
  · obtain ⟨y,hy⟩ := hm
    refine Or.inr ⟨y, hy.1, stabilizes ?_⟩
    intro z hz
    apply Classical.byContradiction
    intro hne
    have hsub : ∀ t, U P Q z t → U P Q x t := by
      intro t ht
      exact (h.nested hx hz hy ht).resolve_right (fun hw => hne hw.2)
    have hlt := fewer hsub hy (fun hw => hne hw.2)
    exact Nat.not_le_of_lt hlt (he ▸ hmin _ ⟨z,hz,rfl⟩)
  · refine Or.inl ⟨x,hx,stabilizes ?_⟩
    intro y hy
    rw [comm]
    exact (h.plus _ _ hx hy).resolve_left (fun he => hm ⟨y,hy,he⟩)


structure Subgroup (H : G → Prop) : Prop where
  id : H 0
  add : ∀ {x y}, H x → H y → H (x+y)
  neg : ∀ {x}, H x → H (-x)

theorem stab_group (P : G → Prop) : Subgroup (Stab P) := by
  constructor
  · intro x; rw [zero]
  · intro x y hx hy a
    rw [← assoc, hy, hx]
  · intro x hx a
    have h := hx (a + -x)
    rw [assoc, comm (-x), inv, zero] at h
    exact h.symm

def Outside (P Q : G → Prop) (x : G) := Q x ∧ ¬Stab P x

theorem Mixed.rest (h : Mixed P Q) {y : G} (hy : Outside P Q y) :
    Mixed P (Outside P Q) := by
  refine ⟨h.p, ⟨_,hy⟩, h.p0, fun h' => h.q0 h'.1, h.pp, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x hx hn => h.qq _ hx.1 hn.1
  · exact fun x hx hn => h.pq _ hx hn.1
  · exact fun x hx hn => h.pnq _ hx hn.1
  · intro x z hx hz
    refine (h.plus x z hx hz.1).imp_right (fun hq => ⟨hq, ?_⟩)
    intro hs
    have ht := ((stab_group P).neg hs x).mpr hx
    rw [minus_sum, ← assoc, inv, comm 0, zero] at ht
    exact h.symm.pnq z hz.1 ht
  · intro x z hx hz
    refine (h.minus x z hx hz.1).imp_right (fun hq => ⟨hq, ?_⟩)
    intro hs
    have ht := (hs x).mpr hx
    rw [← assoc, comm x z, cancel] at ht
    exact h.pq z ht hz.1

/-- Every y in the remainder brings its entire stabilizer coset with it. -/
theorem Mixed.coset (h : Mixed P Q) {y t : G} (hy : Outside P Q y)
    (ht : Stab P t) : Outside P Q (y+t) := by
  have he : ∃ x, P x ∧ ¬P (x+y) := by
    apply Classical.byContradiction
    intro hn
    apply hy.2
    apply stabilizes
    intro x hx
    exact Classical.byContradiction (fun ht => hn ⟨x,hx,ht⟩)
  obtain ⟨x,hx,hne⟩ := he
  have hq : Q ((x+t)+y) := by
    have hx' := (ht x).mpr hx
    apply (h.plus _ _ hx' hy.1).resolve_left
    rw [assoc, comm t y, ← assoc, ht]
    exact hne
  rw [assoc, comm t y] at hq
  have hm := h.minus _ _ hx hq
  rw [cancel_front, minus_sum x (y+t), ← assoc, inv, comm 0, zero, minus_sum,
      (stab_group P).neg ht] at hm
  have hy' := hm.resolve_left (h.symm.pnq _ hy.1)
  refine ⟨hy', ?_⟩
  intro h'
  have ha := (stab_group P).add h' ((stab_group P).neg ht)
  rw [cancel] at ha
  exact hy.2 ha

theorem Mixed.recover (h : Mixed P Q) {y : G} (hy : Outside P Q y)
    {H : G → Prop} (hg : Subgroup H) (hsub : ∀ x, Outside P Q x → H x) :
    ∀ x, Q x → H x := by
  intro x hx
  by_cases he : Stab P x
  · have ha := hg.add (hsub _ (h.coset hy he)) (hg.neg (hsub _ hy))
    rwa [cancel_front] at ha
  · exact hsub x ⟨hx,he⟩

/-- A subgroup containing P and missing at least one element of Q. -/
def Separates (P Q : G → Prop) : Prop :=
  ∃ H, Subgroup H ∧ (∀ x, P x → H x) ∧ ∃ y, Q y ∧ ¬H y

def Split (P Q : G → Prop) : Prop := Separates P Q ∨ Separates Q P

theorem Mixed.peel (h : Mixed P Q) (hr : ∃ y, Q y ∧ Stab P y)
    (ih : ∀ R S : G → Prop, (items R).length + (items S).length <
      (items P).length + (items Q).length → Mixed R S → Split R S) : Split P Q := by
  obtain ⟨y,hy,ht⟩ := hr
  by_cases hrest : ∃ z, Outside P Q z
  · obtain ⟨z,hz⟩ := hrest
    have hf := fewer (P := Outside P Q) (Q := Q) (fun _ hx => hx.1) hy (fun he => he.2 ht)
    rcases ih P (Outside P Q) (by omega) (h.rest hz) with h1 | h2
    · obtain ⟨H,hs,hsub,x,hx,hout⟩ := h1
      exact Or.inl ⟨H,hs,hsub,x,hx.1,hout⟩
    · obtain ⟨H,hs,hsub,x,hx,hout⟩ := h2
      exact Or.inr ⟨H,hs,h.recover hz hs hsub,x,hx,hout⟩
  · obtain ⟨x,hx⟩ := h.p
    refine Or.inr ⟨Stab P, stab_group P, ?_, x,hx,?_⟩
    · intro z hz
      exact Classical.byContradiction (fun hn => hrest ⟨z,hz,hn⟩)
    · intro hstab
      exact h.p0 ((hstab 0).mp (by rwa [comm 0,zero]))

/-- Lemma 3.2 in the stronger form needed by Lemma 3.3. One support
generates a subgroup that fails to contain the other support. -/
theorem Mixed.split (h : Mixed P Q) : Split P Q := by
  suffices ∀ n : Nat, ∀ P Q : G → Prop, (items P).length + (items Q).length = n →
      Mixed P Q → Split P Q from this _ P Q rfl h
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro P Q hn hm
    rcases hm.nontrivial_stab with h₁ | h₂
    · have ht := hm.symm.peel h₁ (fun R S hl => ih _ (by omega) R S rfl)
      exact Or.symm ht
    · exact hm.peel h₂ (fun R S hl => ih _ (by omega) R S rfl)


def Span (P : G → Prop) (a : G) : Prop :=
  ∀ H, Subgroup H → (∀ x, P x → H x) → H a

omit [FinAbel G] in
theorem gen {a : G} (h : P a) : Span P a := fun _ _ hsub => hsub a h

omit [FinAbel G] in
theorem span_group (P : G → Prop) : Subgroup (Span P) where
  id := fun _ g _ => g.id
  add := fun ha hb H g hs => g.add (ha H g hs) (hb H g hs)
  neg := fun ha H g hs => g.neg (ha H g hs)

def Period (F : G → Int) (t : G) : Prop := ∀ x, F (x+t) = F x

theorem period_group (F : G → Int) : Subgroup (Period F) := by
  constructor
  · intro x; rw [zero]
  · intro x y hx hy a
    rw [← assoc, hy, hx]
  · intro x hx a
    have h := hx (a + -x)
    rw [assoc, comm (-x), inv, zero] at h
    exact h.symm

end General

section Cyclic
open FinAbel
variable {N : Nat} [NeZero N]

def res (N : Nat) [NeZero N] (k : Nat) : Fin N := ⟨k % N, Nat.mod_lt _ ((Nat.pos_of_ne_zero (NeZero.ne N)))⟩

theorem res_add (a b : Nat) : res N (a+b) = res N a + res N b := by
  apply Fin.ext; exact Nat.add_mod a b N

@[simp] theorem res_val (a : Fin N) : res N a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)

@[simp] theorem res_zero : res N 0 = 0 := by apply Fin.ext; exact Nat.zero_mod N

@[simp] theorem res_self : res N N = 0 := by apply Fin.ext; exact Nat.mod_self N

theorem add_eq {a b : Fin N} (h : a.val + b.val = N) : a+b = 0 := by
  apply Fin.ext; rw [Fin.val_add,h,Nat.mod_self]; rfl

theorem multiple {H : Fin N → Prop} (h : Subgroup H) {p : Nat}
    (hp : H (res N p)) (k : Nat) : H (res N (p*k)) := by
  induction k with
  | zero => rw [Nat.mul_zero, res_zero]; exact h.id
  | succ k ih =>
    rw [Nat.mul_succ, res_add]
    exact h.add ih hp

/-- The least positive natural number mapping into a subgroup generates
its full preimage in the integers. In particular this number divides N. -/
theorem cyclic_generator {H : Fin N → Prop} (h : Subgroup H) :
    ∃ p : Nat, 0 < p ∧ p ∣ N ∧ ∀ k : Nat, H (res N k) ↔ p ∣ k := by
  obtain ⟨p,⟨hp,hm⟩,hmin⟩ := least (R := fun k => 0 < k ∧ H (res N k))
    ⟨N,(Nat.pos_of_ne_zero (NeZero.ne N)),by rw [res_self]; exact h.id⟩
  have he : ∀ k : Nat, H (res N k) ↔ p ∣ k := by
    intro k
    constructor
    · intro hk
      have hd := h.add hk (h.neg (multiple h hm (k/p)))
      have hs : res N k = res N (k%p) + res N (p*(k/p)) := by
        rw [← res_add, Nat.mod_add_div]
      rw [hs,cancel] at hd
      apply Nat.dvd_iff_mod_eq_zero.mpr
      by_cases h0 : k%p = 0
      · exact h0
      · exact False.elim (Nat.not_le_of_lt (Nat.mod_lt k hp) (hmin _ ⟨by omega,hd⟩))
    · rintro ⟨q,rfl⟩
      exact multiple h hm q
  exact ⟨p,hp,(he N).mp (by rw [res_self]; exact h.id),he⟩

theorem multiples_group {k : Nat} (hk : k ∣ N) :
    Subgroup (fun x : Fin N => k ∣ x.val) := by
  constructor
  · exact Nat.dvd_zero k
  · intro x y hx hy
    change k ∣ (x.val + y.val) % N
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ hk]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add hx hy)
  · intro x hx
    change k ∣ (-x).val
    rw [Fin.val_neg]
    split
    · exact Nat.dvd_zero k
    · exact Nat.dvd_sub hk hx


def Odd (F : Fin N → Int) := ∀ x, F (-x) = -F x
def Pos (F : Fin N → Int) (x : Fin N) := F x = 1

structure Signed (A B : Fin N → Int) : Prop where
  oddA : Odd A
  oddB : Odd B
  rangeA : ∀ x, -1 ≤ A x ∧ A x ≤ 1
  rangeB : ∀ x, -1 ≤ B x ∧ B x ≤ 1
  someA : ∃ x, A x ≠ 0
  someB : ∃ x, B x ≠ 0
  disjoint : ∀ x, A x ≠ 0 → B x = 0
  mixed : ∀ x y, A x ≠ 0 → B y ≠ 0 → A (x+y) = A x ∨ B (x+y) = B y

variable {A B : Fin N → Int}

theorem Odd.zero (h : Odd A) : A 0 = 0 := by
  have hm : -(0 : Fin N) = 0 := by
    have he := FinAbel.inv (0 : Fin N)
    rwa [comm 0, FinAbel.zero] at he
  have := h 0
  rw [hm] at this
  omega

omit [NeZero N] in
theorem Odd.pos (h : Odd A) (hr : ∀ x, -1 ≤ A x ∧ A x ≤ 1) (hp : ∃ x, A x ≠ 0) :
    ∃ x, Pos A x := by
  obtain ⟨x,hx⟩ := hp
  have he := hr x
  by_cases ha : A x = 1
  · exact ⟨x,ha⟩
  · exact ⟨-x, by unfold Pos; rw [h]; omega⟩

theorem Signed.swap (h : Signed A B) : Signed B A := by
  refine ⟨h.oddB,h.oddA,h.rangeB,h.rangeA,h.someB,h.someA,?_,?_⟩
  · intro x hx
    exact Classical.byContradiction (fun he => hx (h.disjoint x he))
  · intro x y hx hy
    rw [comm]
    exact (h.mixed _ _ hy hx).symm

theorem Signed.oriented (h : Signed A B) : Mixed (Pos A) (Pos B) := by
  refine ⟨h.oddA.pos h.rangeA h.someA, h.oddB.pos h.rangeB h.someB, ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold Pos; rw [h.oddA.zero]; decide
  · unfold Pos; rw [h.oddB.zero]; decide
  · intro x; unfold Pos; rw [h.oddA]; omega
  · intro x; unfold Pos; rw [h.oddB]; omega
  · intro x hx; unfold Pos at *
    rw [h.disjoint x (by omega)]; decide
  · intro x hx; unfold Pos at *
    rw [h.oddB, h.disjoint x (by omega)]; decide
  · intro x y hx hy
    unfold Pos at *
    exact (h.mixed x y (by omega) (by omega)).imp (·.trans hx) (·.trans hy)
  · intro x y hx hy
    unfold Pos at *
    rcases h.mixed x (-y) (by omega) (by rw [h.oddB]; omega) with he | he
    · exact Or.inl (he.trans hx)
    · have he' := h.oddB (x + -y)
      rw [minus_sum, minus_neg, comm (-x), he, h.oddB] at he'
      exact Or.inr (by omega)

def GroupA (A : Fin N → Int) := Span (Pos A)

theorem Signed.in_group (h : Signed A B) {x : Fin N} (hx : A x ≠ 0) : GroupA A x := by
  have he := h.rangeA x
  by_cases ha : A x = 1
  · exact gen (P := Pos A) ha
  · have hneg : Pos A (-x) := by unfold Pos; rw [h.oddA]; omega
    have hh := (span_group (Pos A)).neg (gen hneg)
    rwa [minus_neg] at hh

noncomputable def gamma (A B : Fin N → Int) (x : Fin N) : Int := by
  classical
  exact if GroupA A x then 0 else B x

theorem gamma_eq {x : Fin N} (hx : ¬GroupA A x) : gamma A B x = B x := by
  classical
  simp [gamma,hx]

theorem gamma_zero {x : Fin N} (hx : GroupA A x) : gamma A B x = 0 := by
  classical
  simp [gamma,hx]

theorem Signed.odd_gamma (h : Signed A B) : Odd (gamma A B) := by
  intro x
  have hg : Subgroup (GroupA A) := span_group _
  by_cases hx : GroupA A x
  · rw [gamma_zero hx, gamma_zero (hg.neg hx), Int.neg_zero]
  · have hm : ¬GroupA A (-x) := fun he => hx (by simpa only [minus_neg] using hg.neg he)
    rw [gamma_eq hx, gamma_eq hm, h.oddB]

theorem Signed.period_gamma (h : Signed A B) {t : Fin N} (ht : GroupA A t) :
    Period (gamma A B) t := by
  have hg : Subgroup (GroupA A) := span_group _
  apply ht _ (period_group _)
  intro a ha x
  unfold Pos at ha
  by_cases hx : GroupA A x
  · rw [gamma_zero hx, gamma_zero (hg.add hx (gen (P := Pos A) ha))]
  have hxa : ¬ GroupA A (x+a) := by
    intro he
    apply hx
    have hr := hg.add he (hg.neg (gen (P := Pos A) ha))
    rwa [cancel] at hr
  rw [gamma_eq hx, gamma_eq hxa]
  by_cases hb : B x = 0
  · apply Classical.byContradiction
    intro hn
    have hm := h.oddA a
    have hw := h.mixed (-a) (x+a) (by omega) (by omega)
    rw [comm (-a), cancel] at hw
    exact hx (h.in_group (by omega))
  · have hw := h.mixed a x (by omega) hb
    rw [comm a] at hw
    exact hw.resolve_left (fun he => hxa (h.in_group (by omega)))


theorem neg_value {x : Fin N} (hx : x ≠ 0) : (-x).val = N - x.val := by
  simp [Fin.val_neg,hx]

theorem Odd.size (ha : Odd A) (he : ∃ x, A x ≠ 0)
    {p : Nat} (hp : 0 < p) (hd : p ∣ N) (hm : ∀ x : Fin N, A x ≠ 0 → p ∣ x.val) :
    3 ≤ N / p := by
  obtain ⟨x,hx⟩ := he
  have hmx := ha x
  have h0 : x ≠ 0 := fun e => hx (e ▸ ha.zero)
  have hd₁ := hm x hx
  have hd₂ := hm (-x) (by omega)
  have hne : x.val ≠ (-x).val := by
    intro h
    have he' := congrArg A (Fin.ext h)
    omega
  have hni := x.isLt
  have hn := neg_value h0
  have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun e => h0 (Fin.ext e))
  obtain ⟨i,hi⟩ := hd₁
  obtain ⟨j,hj⟩ := hd₂
  have hpi : i ≠ 0 := by intro e; rw [e,Nat.mul_zero] at hi; omega
  have hpj : j ≠ 0 := by intro e; rw [e,Nat.mul_zero] at hj; omega
  have hij : i ≠ j := by intro e; rw [e] at hi; omega
  have hq : N / p = i+j := by
    apply Nat.mul_left_cancel hp
    rw [Nat.mul_div_cancel' hd, Nat.mul_add]
    omega
  omega

theorem Odd.period_bound {F : Fin N → Int} (hf : Odd F) (he : ∃ x, F x ≠ 0)
    {d : Nat} (hd : 0 < d) (hm : ∀ k : Nat, Period F (res N k) ↔ d ∣ k) :
    3 ≤ d := by
  obtain ⟨x,hx⟩ := he
  by_cases h : d ∣ 2
  · have hper : Period F (x+x) := by
      have hs := (hm (x.val+x.val)).mpr (by
        rw [← Nat.two_mul]
        obtain ⟨a,ha⟩ := h
        rw [ha,Nat.mul_assoc]; exact Nat.dvd_mul_right d _)
      rwa [res_add,res_val] at hs
    have hneg := hper (-x)
    rw [← assoc, comm (-x), inv, comm 0, FinAbel.zero, hf x] at hneg
    omega
  · have h1 : d ≠ 1 := by intro h'; subst d; exact h (by decide)
    have h2 : d ≠ 2 := by intro h'; subst d; exact h (by decide)
    omega

/-- p is the gcd of N and all support indices. d is the least positive
period. Both statements also give their divisibility characterizations. -/
structure Profile (A B : Fin N → Int) (p d : Nat) (γ : Fin N → Int) : Prop where
  p_pos : 0 < p
  p_div : p ∣ N
  support : ∀ x : Fin N, A x ≠ 0 → p ∣ x.val
  gcd : ∀ k, k ∣ N → (∀ x : Fin N, A x ≠ 0 → k ∣ x.val) → k ∣ p
  quotient : 3 ≤ N / p
  d_bound : 3 ≤ d
  d_div : d ∣ p
  odd : Odd γ
  nonzero : ∃ x, γ x ≠ 0
  periods : ∀ k : Nat, Period γ (res N k) ↔ d ∣ k
  off : ∀ x : Fin N, ¬ p ∣ x.val → A x = 0 ∧ γ x = B x
  onGrid : ∀ x : Fin N, p ∣ x.val → γ x = 0

theorem Signed.profile_of_sep (h : Signed A B) (hs : Separates (Pos A) (Pos B)) :
    ∃ p d γ, Profile A B p d γ := by
  obtain ⟨H,hh,hsub,y,hy,hout⟩ := hs
  have hny : ¬GroupA A y := fun hg => hout (hg H hh hsub)
  have hnonzero : ∃ x, gamma A B x ≠ 0 := by
    refine ⟨y, ?_⟩
    rw [gamma_eq hny, show B y = 1 from hy]
    decide
  obtain ⟨p,hp,hpn,hpg⟩ := cyclic_generator (span_group (Pos A))
  obtain ⟨d,hd,_,hdg⟩ := cyclic_generator (period_group (gamma A B))
  have he : ∀ x : Fin N, GroupA A x ↔ p ∣ x.val := by
    intro x; simpa only [res_val, GroupA] using hpg x.val
  have hm : ∀ x : Fin N, A x ≠ 0 → p ∣ x.val :=
    fun x hx => (he _).mp (h.in_group hx)
  have hdp : d ∣ p := (hdg p).mp (h.period_gamma ((hpg p).mpr (Nat.dvd_refl _)))
  refine ⟨p,d,gamma A B,hp,hpn,hm,?_,h.oddA.size h.someA hp hpn hm,
    h.odd_gamma.period_bound hnonzero hd hdg,hdp,h.odd_gamma,hnonzero,hdg,?_,?_⟩
  · intro k hk hk'
    have hgp := (hpg p).mpr (Nat.dvd_refl _)
    have hmod : k ∣ p % N :=
      hgp _ (multiples_group hk) (fun x hx => hk' x (by unfold Pos at hx; omega))
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ hk] at hmod
    exact Nat.dvd_iff_mod_eq_zero.mpr hmod
  · intro x hx
    have ho : ¬GroupA A x := fun hg => hx ((he _).mp hg)
    exact ⟨Classical.byContradiction (fun hn => hx (hm _ hn)), gamma_eq ho⟩
  · intro x hx
    exact gamma_zero ((he _).mpr hx)

theorem Signed.choose_orientation (h : Signed A B) :
    (∃ p d γ, Profile A B p d γ) ∨ (∃ p d γ, Profile B A p d γ) := by
  rcases h.oriented.split with hs | hs
  · exact Or.inl (h.profile_of_sep hs)
  · exact Or.inr (h.swap.profile_of_sep hs)


open Tom41.Cut

def fieldA (c f : Word) (x : Fin (c.length+1)) := diffA c f x.val

def fieldB (c f : Word) (x : Fin (c.length+1)) := diffB c f x.val

theorem bits_ext {c f : Word} (hs : c.length = f.length)
    (hb : ∀ x : Fin (c.length+1), bit c x.val = bit f x.val) : c = f := by
  apply List.ext_getElem hs
  intro i hi hj
  have he := hb ⟨i+1,by omega⟩
  simp only [bit, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at he
  cases h1 : c[i] <;> cases h2 : f[i] <;> simp_all

theorem field_zero (c f : Word) : fieldA c f 0 = 0 ∧ fieldB c f 0 = 0 := by
  simp [fieldA,fieldB,diffA,diffB,bit]

theorem field_odd {c f : Word} (hs : c.length = f.length) (hq : EqualQuadratic c f) :
    ∀ x, fieldA c f (-x) = -fieldA c f x ∧ fieldB c f (-x) = -fieldB c f x := by
  intro x
  by_cases hx : x = 0
  · have hm : -(0 : Fin (c.length+1)) = 0 := by
      have he := FinAbel.inv (0 : Fin (c.length+1))
      rwa [comm 0, FinAbel.zero] at he
    rw [hx,hm,(field_zero c f).1,(field_zero c f).2,Int.neg_zero]
    exact ⟨rfl,rfl⟩
  · have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun he => hx (Fin.ext he))
    unfold fieldA fieldB
    rw [neg_value hx]
    exact hq.odd hs hpos (Nat.le_of_lt_succ x.isLt)

theorem field_signed {c f : Word} (hs : c.length = f.length) (hq : EqualQuadratic c f)
    (hc : EqualCubic c f) (hne : c ≠ f) (hnr : c ≠ f.reverse) :
    Signed (fieldA c f) (fieldB c f) := by
  refine ⟨fun x => (field_odd hs hq x).1, fun x => (field_odd hs hq x).2,
          ?_,?_,?_,?_,?_,?_⟩
  · intro x
    have := bit_bool c x.val
    have := bit_bool f x.val
    unfold fieldA diffA; omega
  · intro x
    have := bit_bool c x.val
    have := bit_bool f.reverse x.val
    unfold fieldB diffB; omega
  · apply Classical.byContradiction
    intro hn
    apply hne
    apply bits_ext hs
    intro x
    apply Classical.byContradiction
    intro he
    exact hn ⟨x,by unfold fieldA diffA; omega⟩
  · apply Classical.byContradiction
    intro hn
    apply hnr
    apply bits_ext (by simpa)
    intro x
    apply Classical.byContradiction
    intro he
    exact hn ⟨x,by unfold fieldB diffB; omega⟩
  · intro x hx
    have hp : 0 < x.val := Nat.pos_of_ne_zero
      (fun he => hx (by rw [show x = 0 from Fin.ext he]; exact (field_zero ..).1))
    exact (Int.mul_eq_zero.mp (hq.disjoint hs hp (Nat.le_of_lt_succ x.isLt))).resolve_left hx
  · intro x y hx hy
    have hp : 0 < x.val := Nat.pos_of_ne_zero
      (fun he => hx (by rw [show x = 0 from Fin.ext he]; exact (field_zero ..).1))
    have hr : 0 < y.val := Nat.pos_of_ne_zero
      (fun he => hy (by rw [show y = 0 from Fin.ext he]; exact (field_zero ..).2))
    exact (hc.inherit hq hs hp hr (Nat.le_of_lt_succ x.isLt) (Nat.le_of_lt_succ y.isLt) hx hy).2

def Oriented (c f : Word) : Prop :=
  ∃ p d γ, Profile (fieldA c f) (fieldB c f) p d γ

theorem orient {c f : Word} (hs : c.length = f.length) (hq : EqualQuadratic c f)
    (hc : EqualCubic c f) (hne : c ≠ f) (hnr : c ≠ f.reverse) :
    Oriented c f ∨ Oriented c f.reverse := by
  have he : fieldA c f.reverse = fieldB c f := rfl
  have hf : fieldB c f.reverse = fieldA c f := by
    funext x; simp [fieldA,fieldB,diffA,diffB]
  unfold Oriented
  rw [he,hf]
  exact (field_signed hs hq hc hne hnr).choose_orientation


theorem off_grid {c f : Word} {p d : Nat} {γ : Fin (c.length+1) → Int}
    (h : Profile (fieldA c f) (fieldB c f) p d γ)
    (hs : c.length = f.length) (hq : EqualQuadratic c f)
    (x : Fin (c.length+1)) (hx : ¬p ∣ x.val) :
    bit c x.val = bit f x.val ∧ γ x = bit c x.val - bit c (c.length+1-x.val) := by
  have hp : 0 < x.val := Nat.pos_of_ne_zero (by intro e; exact hx (e ▸ Nat.dvd_zero _))
  have hl := Nat.le_of_lt_succ x.isLt
  have hm := hq.sum_bits hs hp hl
  have he := h.off x hx
  unfold fieldA fieldB diffA diffB at he
  rw [← bit_reverse c x.val hp hl]
  omega

theorem least_period {p d : Nat} {γ : Fin N → Int} (h : Profile A B p d γ) :
    Period γ (res N d) ∧ ∀ k, 0 < k → Period γ (res N k) → d ≤ k :=
  ⟨(h.periods _).mpr (Nat.dvd_refl _),
    fun k hk hp => Nat.le_of_dvd hk ((h.periods k).mp hp)⟩

open Tom41.Descent

theorem ins_split (a : List Nat) (x k : Nat) (hk : k ≤ a.length) :
    a.insertIdx k x = a.take k ++ x :: a.drop k := by
  induction a generalizing k with
  | nil =>
    have h : k = 0 := by simpa using hk
    subst k; rfl
  | cons y ys ih =>
    cases k with
    | zero => rfl
    | succ k => exact congrArg (List.cons y) (ih k (Nat.le_of_succ_le_succ hk))

theorem ins_reverse (a : List Nat) (x k : Nat) (hk : k ≤ a.length) :
    (a.insertIdx k x).reverse = a.reverse.insertIdx (a.length-k) x := by
  rw [ins_split a x k hk,ins_split a.reverse x _ (by simp),List.reverse_append,
    List.reverse_cons,List.reverse_take,List.reverse_drop,List.append_assoc]
  rfl

def insertSum (F : List Nat → Int) (x : Nat) (a : List Nat) :=
  ((List.range (a.length+1)).map (fun i => F (a.insertIdx i x))).sum

theorem insertSum_reverse (F : List Nat → Int) (x : Nat) (a : List Nat) :
    insertSum (fun l => F l.reverse) x a = insertSum F x a.reverse := by
  unfold insertSum
  rw [List.length_reverse, ← List.sum_reverse]
  apply congrArg List.sum
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [List.length_reverse, List.length_map, List.length_range] at hi hj
  rw [List.getElem_reverse, List.getElem_map, List.getElem_range, List.getElem_map,
      List.getElem_range]
  simp only [List.length_map, List.length_range, Nat.add_sub_cancel]
  rw [ins_reverse a x _ (by omega), show a.length-(a.length-i) = i by omega]

def sumSigned (F : List Nat → Int) (a : List Nat) :=
  ((signed a).map (fun p => F p.2)).sum

theorem sumSigned_cons (F : List Nat → Int) (x : Nat) (a : List Nat) :
    sumSigned F (x :: a) = sumSigned (insertSum F x) a := by
  unfold sumSigned
  rw [signed]
  generalize signed a = ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons,
      List.map_map]
    rfl

theorem sumSigned_reverse (F : List Nat → Int) (a : List Nat) :
    sumSigned (fun l => F l.reverse) a = sumSigned F a := by
  induction a generalizing F with
  | nil => rfl
  | cons x xs ih =>
    rw [sumSigned_cons,sumSigned_cons,← ih (insertSum F x)]
    exact congrArg (fun g => sumSigned g xs) (funext (insertSum_reverse F x))

theorem coeff_reverse (w : Word) (a : List Nat) : coeff w.reverse a = coeff w a := by
  change sumSigned (fun l => chiCoeff w.reverse (word l)) a = sumSigned (fun l => chiCoeff w (word l)) a
  rw [← sumSigned_reverse]
  simp only [word_reverse,chiCoeff_reverse]


theorem reverse_candidate {c f : Word} {u v : List Nat} {σ : Int}
    (h : Candidate c f u v σ) : Candidate c f.reverse u v σ := by
  refine ⟨h.rank,h.square,h.arms,h.legs,by simpa using h.same,h.weight,h.sign,?_,?_,h.witness⟩
  · intro a ha hw hl; rw [coeff_reverse]; exact h.lower a ha hw hl
  · intro a ha hw hl; rw [coeff_reverse]; exact h.leading a ha hw hl

theorem distinct {c f : Word} {u v : List Nat} {σ : Int}
    (h : Candidate c f u v σ) : c ≠ f := by
  intro he
  obtain ⟨a,ha,hw,hl,hne⟩ := h.witness
  have hlead := h.leading a ha hw hl
  rw [he,Int.sub_self] at hlead
  exact hne ((Int.mul_eq_zero.mp hlead.symm).resolve_left (by have := h.sign; omega))

/-- Lemma 3.3 with the original or reversed second word. All parts of the
initial comparison are retained, so subsequent arguments only need the
chosen orientation. -/
theorem period_structure {c f : Word} {u v : List Nat} {σ : Int}
    (h : Candidate c f u v σ) :
    ∃ (f' : Word) (p d : Nat) (γ : Fin (c.length+1) → Int),
      (f' = f ∨ f' = f.reverse) ∧ Candidate c f' u v σ ∧
      Profile (fieldA c f') (fieldB c f') p d γ ∧
      ∀ i : Fin (c.length+1), ¬p ∣ i.val →
        bit c i.val = bit f' i.val ∧ γ i = bit c i.val - bit c (c.length+1-i.val) := by
  rcases orient h.same h.quadratic_eq h.cubic_eq (distinct h) (distinct (reverse_candidate h))
    with ⟨p,d,γ,hg⟩ | ⟨p,d,γ,hg⟩
  · exact ⟨f,p,d,γ,Or.inl rfl,h,hg,off_grid hg h.same h.quadratic_eq⟩
  · have hr := reverse_candidate h
    exact ⟨f.reverse,p,d,γ,Or.inr rfl,hr,hg,off_grid hg hr.same hr.quadratic_eq⟩

/-- The outstanding grid claim after orientation and construction of
the period. It only involves candidates carrying the structure of §3. -/
def PostPeriodGrid : Prop :=
  ∀ c f u v σ p d γ, Candidate c f u v σ →
    Profile (fieldA c f) (fieldB c f) p d γ → Grid d u v

theorem grid_of_period (hgrid : PostPeriodGrid) : GridConclusion := by
  intro c f u v σ h _ _ _
  obtain ⟨f',p,d,γ,_,hc,hp,_⟩ := period_structure h
  have := hp.d_bound
  exact ⟨d,by omega,hgrid _ _ _ _ _ _ _ _ hc hp⟩

theorem exclude (hgrid : PostPeriodGrid) (c f : Word) (u v : List Nat) (σ : Int) :
    ¬Candidate c f u v σ :=
  Descent.exclude (grid_of_period hgrid) c f u v σ


/-- For 0 < r < d the bits in column r are shared. Their differences
from the reflected entries are the same at every admissible depth. -/
theorem column {c f : Word} {p d : Nat} {γ : Fin (c.length+1) → Int}
    (h : Profile (fieldA c f) (fieldB c f) p d γ)
    (hs : c.length = f.length) (hq : EqualQuadratic c f)
    {r j : Nat} (h0 : 0 < r) (hr : r < d) (hj : r + d*j < c.length+1) :
    let i := r + d*j
    bit c i = bit f i ∧ γ (res _ r) = bit c i - bit c (c.length+1-i) := by
  let i := r + d*j
  let x : Fin (c.length+1) := ⟨i,hj⟩
  have he : ¬p ∣ x.val := by
    intro hp
    have hd : d ∣ r + d*j := Nat.dvd_trans h.d_div hp
    have hrd := (Nat.dvd_add_iff_left (Nat.dvd_mul_right d j)).mpr hd
    exact Nat.not_le_of_lt hr (Nat.le_of_dvd h0 hrd)
  have ho := off_grid h hs hq x he
  have hp := (h.periods (d*j)).mpr (Nat.dvd_mul_right d j)
  have heq : γ x = γ (res _ r) := by
    have hres : x = res _ r + res _ (d*j) := by
      rw [← res_add]
      exact (res_val x).symm
    rw [hres,hp]
  rw [heq] at ho
  exact ho

theorem column_bits {c f : Word} {p d : Nat} {γ : Fin (c.length+1) → Int}
    (h : Profile (fieldA c f) (fieldB c f) p d γ)
    (hs : c.length = f.length) (hq : EqualQuadratic c f)
    {r j : Nat} (h0 : 0 < r) (hr : r < d) (hj : r + d*j < c.length+1) :
    let i := r + d*j
    (γ (res _ r) = 0 ∧ bit c i = bit c (c.length+1-i)) ∨
    (γ (res _ r) = 1 ∧ bit c i = 1 ∧ bit c (c.length+1-i) = 0) ∨
    (γ (res _ r) = -1 ∧ bit c i = 0 ∧ bit c (c.length+1-i) = 1) := by
  have he := (column h hs hq h0 hr hj).2
  have := bit_bool c (r + d*j)
  have := bit_bool c (c.length+1-(r+d*j))
  dsimp
  omega

end Cyclic
end Tom41.Sumset
