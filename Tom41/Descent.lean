import Tom41.Cubic

/-!
# Descent in weight (Proposition 5.3)

Compression at multiples of d preserves labelled coefficients. Every
ordinary monomial is represented once for each ordering of its labels,
so coincident part sizes pose no division problem.
-/

namespace Tom41.Descent

open Tom41.Cut

def sample (d : Nat) (w : Word) : Word :=
  (List.range ((w.length+1)/d - 1)).map fun i => w[d*(i+1)-1]?.getD false

def stretch (d : Nat) (a : List Nat) : List Nat := a.map (d * ·)
def shrink (d : Nat) (a : List Nat) : List Nat := a.map (· / d)

theorem sample_weight {d : Nat} {w : Word} (hd : 0 < d) (hw : d ∣ w.length+1) :
    (sample d w).length + 1 = (w.length+1)/d := by
  have := Nat.div_pos (Nat.le_of_dvd (by omega) hw) hd
  simp [sample]; omega

theorem sample_get {d : Nat} {w : Word} {i : Nat} (_hd : 0 < d)
    (hi : i < (sample d w).length) :
    (sample d w)[i]? = some true ↔ w[d*(i+1)-1]? = some true := by
  simp only [sample, List.length_map, List.length_range] at hi
  rw [sample, List.getElem?_map, List.getElem?_range hi]
  cases e : w[d*(i+1)-1]? with
  | none => simp [e]
  | some b => simp [e]

theorem stretch_valid {d : Nat} (hd : 0 < d) {a : List Nat} (ha : Valid a) :
    Valid (stretch d a) := by
  refine ⟨by simp [stretch, ha.1], ?_⟩
  intro m hm
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hm
  exact Nat.mul_pos hd (ha.2 n hn)

theorem stretch_sum (d : Nat) (a : List Nat) : (stretch d a).sum = d * a.sum := by
  induction a with
  | nil => simp [stretch]
  | cons n r ih =>
    simp only [stretch, List.map_cons, List.sum_cons, Nat.mul_add] at *
    rw [ih]

theorem mask_sample {d : Nat} {w : Word} (hd : 0 < d) {a : List Nat}
    (ha : Valid a) (hw : w.length+1 = d * a.sum) :
    mask (sample d w) (word a) = true ↔ mask w (word (stretch d a)) = true := by
  have hv := stretch_valid hd ha
  have hs : (sample d w).length + 1 = a.sum := by
    rw [sample_weight hd (by rw [hw]; exact Nat.dvd_mul_right d _), hw,
        Nat.mul_div_cancel_left _ hd]
  rw [mask_iff, mask_iff]
  constructor
  · rintro ⟨_, h⟩
    refine ⟨Nat.add_right_cancel (hw.trans ((stretch_sum d a).symm.trans
                    (word_size hv).symm)), ?_⟩
    intro i hi
    obtain ⟨l,r,he,hl,hr,hp⟩ := (true_iff_partial_sum hv i).mp hi
    obtain ⟨u,v,ha',rfl,rfl⟩ := List.map_eq_append_iff.mp he
    have hu : u ≠ [] := by simpa using hl
    have hvi : v ≠ [] := by simpa using hr
    change (stretch d u).sum = i+1 at hp
    rw [stretch_sum] at hp
    have hpos : 0 < u.sum := Nat.pos_of_ne_zero (by
      intro he; rw [he, Nat.mul_zero] at hp; omega)
    have hu' := (true_iff_partial_sum ha (u.sum-1)).mpr ⟨u,v,ha',hu,hvi,by omega⟩
    have hm := h _ hu'
    have hi' := (List.getElem?_eq_some_iff.mp hm).choose
    have hbit := (sample_get hd hi').mp hm
    rwa [show u.sum-1+1 = u.sum by omega, hp, Nat.add_sub_cancel] at hbit
  · rintro ⟨_, h⟩
    have hlen : (sample d w).length = (word a).length :=
      Nat.add_right_cancel (hs.trans (word_size ha).symm)
    refine ⟨hlen, ?_⟩
    intro i hi
    have hi' := (List.getElem?_eq_some_iff.mp hi).choose
    apply (sample_get hd (by omega : i < (sample d w).length)).mpr
    apply h
    obtain ⟨u,v,ha',hu,hv',hsm⟩ := (true_iff_partial_sum ha i).mp hi
    apply (true_iff_partial_sum hv _).mpr
    refine ⟨stretch d u, stretch d v, by simp [ha',stretch],
      by simp [stretch,hu], by simp [stretch,hv'], ?_⟩
    rw [stretch_sum, hsm]
    have := Nat.mul_pos hd (show 0 < i+1 by omega)
    omega

theorem chiCoeff_sample {d : Nat} {w : Word} (hd : 0 < d) {a : List Nat}
    (ha : Valid a) (hw : w.length+1 = d * a.sum) :
    chiCoeff (sample d w) (word a) = chiCoeff w (word (stretch d a)) := by
  have hcnt : (word a).count true = (word (stretch d a)).count true := by
    apply Nat.add_right_cancel (m := 1)
    rw [word_cuts ha, word_cuts (stretch_valid hd ha)]
    simp [stretch]
  simp only [chiCoeff, mask_sample hd ha hw, hcnt]


/-- Enumerate all orderings of labelled parts by insertion, recording the
sign of each permutation as a product of adjacent transposition signs. -/
def signed : List Nat → List (Int × List Nat)
  | [] => [(1, [])]
  | x :: xs =>
    (signed xs).flatMap fun z =>
      (List.range (z.2.length+1)).map fun k => (z.1 * (-1)^k, z.2.insertIdx k x)

theorem signed_perm {a : List Nat} {p : Int × List Nat} (hp : p ∈ signed a) :
    p.2.Perm a := by
  induction a generalizing p with
  | nil =>
    simp [signed] at hp
    subst p; exact .refl _
  | cons n xs ih =>
    rw [signed] at hp
    obtain ⟨z,hz,hp'⟩ := List.mem_flatMap.mp hp
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp'
    have hk' : k ≤ z.2.length := Nat.le_of_lt_succ (List.mem_range.mp hk)
    exact (List.perm_insertIdx n z.2 hk').trans (.cons _ (ih hz))

theorem map_insert (f : Nat → Nat) (a : List Nat) (i n : Nat) :
    (a.insertIdx i n).map f = (a.map f).insertIdx i (f n) := by
  induction a generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact congrArg (List.cons (f x)) (ih i)

theorem signed_map (f : Nat → Nat) (a : List Nat) :
    signed (a.map f) = (signed a).map (fun p => (p.1, p.2.map f)) := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, signed, ih, List.flatMap_map, signed, List.map_flatMap]
    simp [List.map_map, Function.comp_def, map_insert]

/-- Coefficient of the commutative monomial multiplied by the factorials of
the multiplicities. This is the labelled convention used in §3. -/
def coeff (w : Word) (a : List Nat) : Int :=
  ((signed a).map (fun p => chiCoeff w (word p.2))).sum

theorem perm_sum {a b : List Nat} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons n _ ih => simp [ih]
  | swap => simp; omega
  | trans _ _ ih ih' => exact ih.trans ih'

theorem coeff_sample {d : Nat} {w : Word} (hd : 0 < d) {a : List Nat}
    (ha : Valid a) (hw : w.length+1 = d * a.sum) :
    coeff (sample d w) a = coeff w (stretch d a) := by
  rw [coeff, coeff, stretch, signed_map, List.map_map]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro p hp
  have he := signed_perm hp
  have hv : Valid p.2 := by
    refine ⟨?_, fun n hn => ha.2 n (he.mem_iff.mp hn)⟩
    intro hz
    have hlen := he.length_eq
    rw [hz, List.length_nil] at hlen
    exact ha.1 (List.length_eq_zero_iff.mp hlen.symm)
  apply chiCoeff_sample hd hv
  rw [perm_sum he, hw]

theorem coeff_pair (w : Word) (x y : Nat) : coeff w [x,y] = quadratic w x y := by
  change chiCoeff w (word [x,y]) + (chiCoeff w (word [y,x]) + 0) = _
  simp [quadratic]

theorem coeff_triple (w : Word) (x y z : Nat) : coeff w [x,y,z] = triple w x y z := by
  change chiCoeff w (word [x,y,z]) + (chiCoeff w (word [y,x,z]) +
    (chiCoeff w (word [y,z,x]) + (chiCoeff w (word [x,z,y]) +
    (chiCoeff w (word [z,x,y]) + (chiCoeff w (word [z,y,x]) + 0))))) = _
  unfold triple
  omega


/-- All hook indices lie on the same grid. -/
def Grid (d : Nat) (u v : List Nat) : Prop := ∀ x ∈ u, ∀ y ∈ v, d ∣ x+y+1

/-- With positive d, divisibility of x+y+1 forces the residues to be
complementary. Their sum plus one is positive and strictly below 2d. -/
theorem grid_index {x y d : Nat} (hd : 0 < d) (hg : d ∣ x+y+1) :
    x+y+1 = d * (x/d + y/d + 1) := by
  have hx := Nat.mod_add_div x d
  have hy := Nat.mod_add_div y d
  have hxy : x+y+1 = d*(x/d+y/d) + (x%d+y%d+1) := by
    rw [Nat.mul_add]; omega
  rw [hxy, ← Nat.dvd_add_iff_right (Nat.dvd_mul_right d _)] at hg
  have hlt : x%d+y%d+1 < 2*d := by
    have := Nat.mod_lt x hd
    have := Nat.mod_lt y hd
    omega
  have he : x%d+y%d+1 = d := by
    obtain ⟨q,hq⟩ := hg
    have hq2 : q < 2 := by
      apply (Nat.mul_lt_mul_left hd).mp
      rw [← hq, Nat.mul_comm d 2]
      exact hlt
    have hq0 : q ≠ 0 := by intro e; rw [e,Nat.mul_zero] at hq; omega
    rw [hq, show q = 1 by omega, Nat.mul_one]
  rw [hxy, he, Nat.mul_add d (x/d+y/d), Nat.mul_one]

theorem Grid.strict {d : Nat} {u v : List Nat} (g : Grid d u v) (hd : 0 < d)
    (hv : v ≠ []) (hu : u.Pairwise (· < ·)) : (shrink d u).Pairwise (· < ·) := by
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil v hv
  rw [shrink, List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ hu
  intro x x' hx hx' hlt
  have h := grid_index hd (g x hx y hy)
  have h' := grid_index hd (g x' hx' y hy)
  have h₁ : d * (x/d + y/d + 1) < d * (x'/d + y/d + 1) := by omega
  have h₂ := (Nat.mul_lt_mul_left hd).mp h₁
  omega

theorem Grid.symm {d : Nat} {u v : List Nat} (g : Grid d u v) : Grid d v u := by
  intro y hy x hx
  rw [Nat.add_comm y x]
  exact g x hx y hy

def indices (u v : List Nat) := List.zipWith (fun x y => x+y+1) u v

theorem Grid.indices_eq {d : Nat} {u v : List Nat} (g : Grid d u v) (hd : 0 < d) :
    indices u v = stretch d (indices (shrink d u) (shrink d v)) := by
  induction u generalizing v with
  | nil => simp [indices,stretch,shrink]
  | cons x xs ih =>
    cases v with
    | nil => simp [indices,stretch,shrink]
    | cons y ys =>
      have hg : Grid d xs ys :=
        fun a ha b hb => g a (by simp [ha]) b (by simp [hb])
      have h := grid_index hd (g x (by simp) y (by simp))
      have htail := ih hg
      simp only [indices, stretch, shrink, List.zipWith_cons_cons, List.map_cons] at htail ⊢
      rw [h, htail]


/-- Labelled coefficient of one determinant monomial. -/
def mult (a b : List Nat) : Int :=
  ((signed a).map (fun p => if p.2 = b then (1:Int) else 0)).sum

/-- Labelled coefficient of h_a in det(h_(u_i+v_j+1)). -/
def det (u v a : List Nat) : Int :=
  ((signed v).map (fun p => p.1 * mult a (indices u p.2))).sum

theorem mult_stretch {d : Nat} (hd : 0 < d) (a b : List Nat) :
    mult (stretch d a) (stretch d b) = mult a b := by
  rw [mult, mult, stretch, stretch, signed_map, List.map_map]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro p _
  simp [List.map_inj_right (fun x y => Nat.mul_left_cancel hd :
    ∀ x y : Nat, d*x = d*y → x = y)]

theorem Grid.det_scale {d : Nat} {u v : List Nat} (g : Grid d u v) (hd : 0 < d)
    (a : List Nat) : det u v (stretch d a) = det (shrink d u) (shrink d v) a := by
  rw [det, det]
  unfold shrink
  rw [signed_map, List.map_map]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro p hp
  have gp : Grid d u p.2 :=
    fun x hx y hy => g x hx y ((signed_perm hp).mem_iff.mp hy)
  change p.1 * mult (stretch d a) (indices u p.2) =
    p.1 * mult a (indices (shrink d u) (shrink d p.2))
  rw [gp.indices_eq hd, mult_stretch hd]

theorem mult_three (x y z a b c : Nat) :
    mult [x,y,z] [a,b,c] = RankThree.lab x y z a b c := by
  let δ := fun (x y z : Nat) => if [x,y,z] = [a,b,c] then (1 : Int) else 0
  change δ x y z + (δ y x z + (δ y z x + (δ x z y + (δ z x y + (δ z y x + 0))))) = _
  simp only [δ, List.cons.injEq, RankThree.lab, and_assoc, and_left_comm, and_comm,
    Int.add_zero]
  ac_rfl

theorem det_three (u v w r s t x y z : Nat) :
    det [u,v,w] [r,s,t] [x,y,z] = RankThree.frobeniusDet u v w r s t x y z := by
  have base : signed [1,2,3] = [(1,[1,2,3]),(-1,[2,1,3]),(1,[2,3,1]),
      (-1,[1,3,2]),(1,[3,1,2]),(-1,[3,2,1])] := by decide
  let φ := fun (i : Nat) => if i = 1 then r else if i = 2 then s else t
  have h : signed [r,s,t] = [(1,[r,s,t]),(-1,[s,r,t]),(1,[s,t,r]),
      (-1,[r,t,s]),(1,[t,r,s]),(-1,[t,s,r])] := by
    have he := signed_map φ [1,2,3]
    rw [base] at he
    exact he
  rw [det, h]
  let t' := fun (i j k : Nat) => mult [x,y,z] [u+i+1,v+j+1,w+k+1]
  change (1:Int) * t' r s t + (-1 * t' s r t + (1 * t' s t r +
    (-1 * t' r t s + (1 * t' t r s + (-1 * t' t s r + 0))))) = _
  simp only [t', mult_three, RankThree.frobeniusDet, RankThree.det3, Int.one_mul, Int.neg_mul]
  omega


/-- A nonzero sum has at least one contributing summand. -/
private theorem source {α : Type} {a : List α} {f : α → Int}
    (h : (a.map f).sum ≠ 0) : ∃ x ∈ a, f x ≠ 0 := by
  induction a with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : f x = 0
    · have hh : (xs.map f).sum ≠ 0 := by simpa [hx] using h
      obtain ⟨y,hy,he⟩ := ih hh
      exact ⟨y, List.mem_cons_of_mem x hy, he⟩
    · exact ⟨x, by simp, hx⟩

theorem Grid.dvd {d : Nat} {u v : List Nat} (g : Grid d u v) (hd : 0 < d)
    {a : List Nat} (h : det u v a ≠ 0) : ∀ n ∈ a, d ∣ n := by
  unfold det at h
  obtain ⟨p,hp,hs⟩ := source h
  have hm : mult a (indices u p.2) ≠ 0 := by intro h0; apply hs; simp [h0]
  unfold mult at hm
  obtain ⟨q,hq,ht⟩ := source hm
  have he : q.2 = indices u p.2 := by
    by_cases h' : q.2 = indices u p.2
    · exact h'
    · exact False.elim (ht (by simp [h']))
  have gp : Grid d u p.2 :=
    fun x hx y hy => g x hx y ((signed_perm hp).mem_iff.mp hy)
  intro n hn
  have hm' := (signed_perm hq).mem_iff.mpr hn
  rw [he, gp.indices_eq hd] at hm'
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp hm'
  exact Nat.dvd_mul_right d m

theorem stretch_shrink {d : Nat} {a : List Nat} (g : ∀ n ∈ a, d ∣ n) :
    stretch d (shrink d a) = a := by
  rw [stretch, shrink, List.map_map]
  conv => rhs; rw [← List.map_id a]
  exact List.map_inj_left.mpr (fun n hn => Nat.mul_div_cancel' (g n hn))

theorem shrink_valid {d : Nat} {a : List Nat} (hd : 0 < d) (ha : Valid a)
    (g : ∀ n ∈ a, d ∣ n) : Valid (shrink d a) := by
  refine ⟨by simp [shrink, ha.1], ?_⟩
  intro m hm
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hm
  exact Nat.div_pos (Nat.le_of_dvd (ha.2 n hn) (g n hn)) hd

/-- A possible obstruction at degree u.length. All equalities are stated
directly for labelled coefficients. 'witness' explicitly records that the
leading term has not vanished. -/
structure Candidate (c f : Word) (u v : List Nat) (σ : Int) : Prop where
  rank : 3 ≤ u.length
  square : u.length = v.length
  arms : u.Pairwise (· < ·)
  legs : v.Pairwise (· < ·)
  same : c.length = f.length
  weight : c.length + 1 = (indices u v).sum
  sign : σ = 1 ∨ σ = -1
  lower : ∀ a, Valid a → c.length+1 = a.sum → a.length < u.length →
    coeff c a = coeff f a
  leading : ∀ a, Valid a → c.length+1 = a.sum → a.length = u.length →
    coeff f a - coeff c a = σ * det u v a
  witness : ∃ a, Valid a ∧ c.length+1 = a.sum ∧ a.length = u.length ∧ det u v a ≠ 0

theorem Candidate.quadratic_eq {c f : Word} {u v : List Nat} {σ : Int}
    (h : Candidate c f u v σ) : EqualQuadratic c f := by
  intro x y hx hy hs
  have hr := h.rank
  rw [← coeff_pair, ← coeff_pair]
  exact h.lower [x,y] (by simp [Valid,hx,hy]) (by simpa using hs) (by simp; omega)

private theorem three_parts {xs : List Nat} (h : xs.length = 3) :
    ∃ x y z, xs = [x,y,z] := by
  cases xs with
  | nil => simp at h
  | cons x xs =>
    cases xs with
    | nil => simp at h
    | cons y xs =>
      cases xs with
      | nil => simp at h
      | cons z xs =>
        have he : xs = [] := by simpa using h
        exact ⟨x,y,z,by rw [he]⟩

/-- Rank three is already excluded by the sign obstruction in §3. -/
theorem Candidate.rank_four {c f : Word} {u v : List Nat} {σ : Int}
    (h : Candidate c f u v σ) : 4 ≤ u.length := by
  have hr := h.rank
  by_cases h₃ : u.length = 3
  · have h₃' := h.square.symm.trans h₃
    obtain ⟨u₁,u₂,u₃,rfl⟩ := three_parts h₃
    obtain ⟨v₁,v₂,v₃,rfl⟩ := three_parts h₃'
    have hu := h.arms
    have hv := h.legs
    simp at hu hv
    have hw : c.length+1 = (u₁+v₁+1) + (u₂+v₂+1) + (u₃+v₃+1) := by
      have := h.weight
      simp [indices] at this
      omega
    apply False.elim
    apply RankThree.exclude h.quadratic_eq h.same hu.1.1 hu.2 hv.1.1 hv.2 hw h.sign
    intro x y z hx hy hz hn
    rw [← coeff_triple, ← coeff_triple, ← det_three]
    apply h.leading [x,y,z] (by simp [Valid,hx,hy,hz]) _ rfl
    simp; omega
  · omega


theorem Candidate.cubic_eq {c f : Word} {u v : List Nat} {σ : Int}
    (h : Candidate c f u v σ) : EqualCubic c f := by
  intro x y z hx hy hz hs
  have hr := h.rank_four
  rw [← coeff_triple, ← coeff_triple]
  exact h.lower [x,y,z] (by simp [Valid,hx,hy,hz]) (by simp; omega) (by simp; omega)

/-- The compressed words satisfy exactly the same initial-form comparison
in the same degree. No determinant nonvanishing result is assumed for the
new table. The original nonzero witness descends. -/
theorem Candidate.compress {c f : Word} {u v : List Nat} {σ : Int}
    (h : Candidate c f u v σ) {d : Nat} (hd : 0 < d) (g : Grid d u v) :
    Candidate (sample d c) (sample d f) (shrink d u) (shrink d v) σ := by
  have hr := h.rank
  have he := h.square
  have hu : u ≠ [] := by intro hz; simp [hz] at hr
  have hv : v ≠ [] := by intro hz; rw [hz,List.length_nil] at he; omega
  have hm : c.length+1 = d * (indices (shrink d u) (shrink d v)).sum := by
    rw [h.weight, g.indices_eq hd, stretch_sum]
  have hdiv : d ∣ c.length + 1 := ⟨_,hm⟩
  have hdiv' : d ∣ f.length + 1 := by rw [← h.same]; exact hdiv
  have hcs := sample_weight hd hdiv
  have hfs := sample_weight hd hdiv'
  have size (a : List Nat) (ha : (sample d c).length+1 = a.sum) :
      c.length+1 = d * a.sum := by rw [← ha, hcs, Nat.mul_div_cancel' hdiv]
  refine ⟨by simp [shrink,hr], by simp [shrink,he], g.strict hd hv h.arms,
    g.symm.strict hd hu h.legs, ?_, ?_, h.sign, ?_, ?_, ?_⟩
  · rw [h.same] at hcs
    omega
  · rw [hcs, hm, Nat.mul_div_cancel_left _ hd]
  · intro a ha ha' hl
    have heq := size a ha'
    rw [coeff_sample hd ha heq, coeff_sample hd ha (by rw [← h.same, heq])]
    apply h.lower _ (stretch_valid hd ha) (by rw [stretch_sum, heq])
    simpa [shrink, stretch] using hl
  · intro a ha ha' hl
    have heq := size a ha'
    rw [coeff_sample hd ha (by rw [← h.same, heq]), coeff_sample hd ha heq, ← g.det_scale hd]
    apply h.leading _ (stretch_valid hd ha) (by rw [stretch_sum, heq])
    simpa [shrink, stretch] using hl
  · obtain ⟨a,ha,hw,hl,hne⟩ := h.witness
    have hdv := g.dvd hd hne
    have eq := stretch_shrink hdv
    refine ⟨shrink d a, shrink_valid hd ha hdv, ?_, by simp [shrink,hl], ?_⟩
    · have hm' := stretch_sum d (shrink d a)
      rw [eq] at hm'
      rw [hcs, hw, hm', Nat.mul_div_cancel_left _ hd]
    · rw [← g.det_scale hd, eq]
      exact hne

/-- The precise remaining input from the period and rank arguments
of §§3–5. Reorienting a word does not change the entries uᵢ+vⱼ+1. -/
def GridConclusion : Prop :=
  ∀ c f u v σ, Candidate c f u v σ → 4 ≤ u.length → EqualQuadratic c f →
    EqualCubic c f → ∃ d : Nat, 1 < d ∧ Grid d u v

theorem Candidate.smaller {c f : Word} {u v : List Nat} {σ : Int}
    (h : Candidate c f u v σ) {d : Nat} (hd : 1 < d) (g : Grid d u v) :
    (sample d c).length+1 < c.length+1 := by
  have hdiv : d ∣ c.length + 1 := by
    rw [h.weight, g.indices_eq (by omega : 0 < d), stretch_sum]
    exact Nat.dvd_mul_right d _
  rw [sample_weight (by omega) hdiv]
  exact Nat.div_lt_self (by omega) hd

/-- Well-founded descent reduces Proposition 5.3 to GridConclusion.
The period-and-rank theorem itself is an explicit argument. -/
theorem exclude (grid : GridConclusion) (c f : Word) (u v : List Nat) (σ : Int) :
    ¬Candidate c f u v σ := by
  suffices ∀ n : Nat, ∀ c f u v σ, c.length + 1 = n → Candidate c f u v σ → False from
    this _ c f u v σ rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro c f u v σ hn h
    obtain ⟨d,hd,g⟩ := grid c f u v σ h h.rank_four h.quadratic_eq h.cubic_eq
    have hlt := h.smaller hd g
    rw [hn] at hlt
    exact ih _ hlt _ _ _ _ _ rfl (h.compress (by omega) g)


/-- The mathematical bit position i in the sampled word is the original
position d*i. Both positions are numbered from 1. -/
theorem sample_bit {w : Word} {d i : Nat} (hd : 0 < d) (hi : 0 < i)
    (hl : i ≤ (sample d w).length) : bit (sample d w) i = bit w (d*i) := by
  have ht := sample_get (w := w) hd (by omega : i-1 < (sample d w).length)
  rw [show i-1+1 = i by omega] at ht
  have hpos := Nat.mul_pos hd hi
  simp only [bit, show i ≠ 0 by omega, show d*i ≠ 0 by omega, ht, ↓reduceIte]

/-- Proposition 5.2 in the common-color notation of the paper. -/
def CommonColor (d : Nat) (u v : List Nat) : Prop :=
  ∃ t, t < d ∧ (∀ x ∈ u, x = d*(x/d)+t) ∧
    (∀ y ∈ v, y = d*(y/d)+(d-1-t))

theorem CommonColor.grid {d : Nat} {u v : List Nat} (h : CommonColor d u v) :
    Grid d u v := by
  obtain ⟨t,ht,hu,hv⟩ := h
  intro x hx y hy
  refine ⟨x/d + y/d + 1, ?_⟩
  have := hu x hx
  have := hv y hy
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  omega

theorem Grid.commonColor {d : Nat} {u v : List Nat} (g : Grid d u v)
    (hd : 0 < d) (hu : u ≠ []) (hv : v ≠ []) : CommonColor d u v := by
  obtain ⟨x₀,hx₀⟩ := List.exists_mem_of_ne_nil u hu
  obtain ⟨y₀,hy₀⟩ := List.exists_mem_of_ne_nil v hv
  have ht := Nat.mod_lt x₀ hd
  have hm := Nat.mod_add_div x₀ d
  have h₀ := grid_index hd (g x₀ hx₀ y₀ hy₀)
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at h₀
  refine ⟨x₀%d, ht, ?_, ?_⟩
  · intro x hx
    have h := grid_index hd (g x hx y₀ hy₀)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at h
    omega
  · intro y hy
    have h := grid_index hd (g x₀ hx₀ y hy)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at h
    omega

end Tom41.Descent
