import Tom41.Sumset

/-!
# The change of basis and paths in §4

A noncommuting series is given by its coefficients on ordered lists of
indices. For each target word there are finitely many ways to coarsen its
joins. The transformations below compute those sums by splitting at the
first join. They are inverse on every coefficient, hence also on each
positive homogeneous weight space.
-/

namespace Tom41.Paths

open Tom41.Cut Tom41.Descent Tom41.Sumset

abbrev Series := List Nat → Int

def merge (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: t => (a+b) :: t

/-- Expand a series in the X generators as a series in S. When a join
lies inside an X block, its weight is minus the bit at its position
relative to the start of that block. -/
def expand (c : Word) (F : Series) : Series
  | [] => F []
  | [a] => F [a]
  | a :: b :: t =>
    expand c (fun u => F (a::u)) (b::t) - bit c a * expand c F ((a+b)::t)

/-- In the reverse substitution, the inserted join has weight c_a,
where a is the length of the part immediately before that join. -/
def change (c : Word) (F : Series) : Series
  | [] => F []
  | [a] => F [a]
  | a :: b :: t =>
    change c (fun u => F (a::u) + bit c a * F (merge a u)) (b::t)

theorem change_cons (c : Word) {F G : Series} (h : ∀ n r, F (n::r) = G (n::r))
    (a : Nat) (t : List Nat) : change c F (a::t) = change c G (a::t) := by
  induction t generalizing a F G with
  | nil => exact h a []
  | cons b t ih =>
    rw [change,change]
    apply ih
    intro n r
    simp only [merge,h]

theorem expand_cons (c : Word) {F G : Series} (h : ∀ n r, F (n::r) = G (n::r))
    (a : Nat) (t : List Nat) : expand c F (a::t) = expand c G (a::t) := by
  induction t generalizing a F G with
  | nil => simpa only [expand] using h a []
  | cons b t ih =>
    rw [expand,expand,ih h]
    rw [ih (F := fun u => F (a::u)) (G := fun u => G (a::u)) (fun n r => h a (n::r))]

theorem change_expand (c : Word) (F : Series) (l : List Nat) :
    change c (expand c F) l = F l := by
  induction l generalizing F with
  | nil => simp only [change,expand]
  | cons a t ih =>
    cases t with
    | nil => simp only [change,expand]
    | cons b t =>
      rw [change]
      refine Eq.trans (change_cons c (G := expand c (fun u => F (a::u))) ?_ b t)
        (ih (fun u => F (a::u)))
      intro n r
      rw [expand, merge]
      omega

theorem expand_change (c : Word) (F : Series) (l : List Nat) :
    expand c (change c F) l = F l := by
  cases l with
  | nil => simp only [change,expand]
  | cons a t =>
    induction t generalizing a F with
    | nil => simp only [change,expand]
    | cons b t ih =>
      rw [expand]
      have he := expand_cons c (F := fun u => change c F (a::u))
        (G := change c (fun u => F (a::u) + bit c a * F (merge a u)))
        (fun n r => by rw [change]) b t
      rw [he, ih]
      simp only [merge, ih]
      omega


/-- Ordered signed coarsening coefficients of the prefix ending at the
chosen total weight. The offset is the weight preceding that prefix. -/
def ordered (f : Word) (i : Nat) : Series
  | [] => 0
  | [_] => 1
  | a :: b :: t => -bit f (i+a) * ordered f (i+a) (b::t)

/-- An atom has coefficient one at each single generator. -/
def atom : Series
  | [_] => 1
  | _ => 0

theorem expand_zero (c : Word) {F : Series} (h : ∀ n r, F (n::r) = 0)
    (a : Nat) (t : List Nat) : expand c F (a::t) = 0 := by
  induction t generalizing a F with
  | nil => simpa only [expand] using h a []
  | cons b t ih =>
    rw [expand, ih h, ih (F := fun u => F (a::u)) (fun n r => h a (n::r))]
    simp

theorem ordered_merge (f : Word) (i a b : Nat) (r : List Nat) :
    ordered f i (merge a (b::r)) = ordered f (i+a) (b::r) := by
  cases r <;> simp [ordered,merge,Nat.add_assoc]

theorem expand_atom (f : Word) (l : List Nat) : expand f atom l = ordered f 0 l := by
  cases l with
  | nil => simp [expand,ordered,atom]
  | cons a t =>
    induction t generalizing a with
    | nil => simp [expand,ordered,atom]
    | cons b t ih =>
      rw [expand,expand_zero f (F := fun u => atom (a::u)) (fun n r => rfl),
        ih,ordered]
      have he := ordered_merge f 0 a b t
      rw [merge,Nat.zero_add] at he
      rw [he,Nat.zero_add]
      simp [Int.neg_mul]

theorem bit_drop {f : Word} {i x : Nat} (hx : 0 < x) :
    bit (f.drop i) x = bit f (i+x) := by
  simp [bit, List.getElem?_drop, show x ≠ 0 by omega,
    show i+(x-1) = i+x-1 by omega]

/-- The ordered product specializes to the exact χ coefficient from §2. -/
theorem ordered_coeff {f : Word} {i : Nat} {l : List Nat} (hl : Valid l)
    (hs : (f.drop i).length+1 = l.sum) :
    ordered f i l = chiCoeff (f.drop i) (word l) := by
  induction l generalizing i with
  | nil => exact False.elim (hl.1 rfl)
  | cons a t ih =>
    have ha := hl.2 a (by simp)
    cases t with
    | nil =>
      simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at hs
      rw [ordered,chiCoeff_linear hs]
    | cons b t =>
      have hb := hl.2 b (by simp)
      have hv : Valid (b::t) :=
        ⟨by simp, fun n hn => hl.2 n (List.mem_cons_of_mem a hn)⟩
      have he : a ≤ (f.drop i).length := by simp only [List.sum_cons] at hs; omega
      rw [ordered,word,chiCoeff_cut ha he,bit_drop ha,List.drop_drop]
      have hs' : (f.drop (i+a)).length+1 = (b::t).sum := by
        simp only [List.length_drop,List.sum_cons] at *
        omega
      rw [ih hv hs']

theorem change_scale (c : Word) (t : Int) (F : Series) (l : List Nat) :
    change c (fun u => t * F u) l = t * change c F l := by
  induction l generalizing F with
  | nil => rfl
  | cons a r ih =>
    cases r with
    | nil => rfl
    | cons b r =>
      rw [change,change,← ih]
      apply change_cons
      intro x t
      grind

def junction (c f : Word) (i : Nat) : Series
  | [] => 0
  | [_] => 1
  | a :: b :: u => (bit c a - bit f (i+a)) * junction c f (i+a) (b::u)

/-- The ordered coefficient formula of Lemma 4.1. -/
theorem change_ordered (c f : Word) (i : Nat) (l : List Nat) :
    change c (ordered f i) l = junction c f i l := by
  induction l generalizing i with
  | nil => rfl
  | cons a r ih =>
    cases r with
    | nil => rfl
    | cons b r =>
      rw [change, junction, ← ih, ← change_scale]
      apply change_cons
      intro x t
      rw [ordered, ordered_merge]
      grind

theorem junction_self (c : Word) (l : List Nat) : junction c c 0 l = atom l := by
  rw [← change_ordered]
  have he : ordered c 0 = expand c atom := funext (fun a => (expand_atom c a).symm)
  rw [he,change_expand]


/-- The weight of a prefix includes the final edge. The weight of a complete
junction word deliberately omits its last edge. -/
def walk (c f : Word) (i : Nat) : Series
  | [] => 1
  | a :: t => (bit c a - bit f (i+a)) * walk c f (i+a) t

def travels (c f : Word) (i : Nat) : List Nat → Prop
  | [] => True
  | a :: t => bit c a ≠ bit f (i+a) ∧ travels c f (i+a) t

def pathSign (c : Word) : Series
  | [] => 1
  | a :: t => (2*bit c a - 1) * pathSign c t

theorem sign_perm (c : Word) {a b : List Nat} (h : a.Perm b) :
    pathSign c a = pathSign c b := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [pathSign,pathSign,ih]
  | swap => simp only [pathSign]; ac_rfl
  | trans _ _ ih ih' => exact ih.trans ih'

theorem sign_nonzero (c : Word) (a : List Nat) : pathSign c a ≠ 0 := by
  induction a with
  | nil => simp [pathSign]
  | cons x xs ih =>
    rw [pathSign]
    exact Int.mul_ne_zero (by omega) ih

theorem walk_nonzero (c f : Word) (i : Nat) (a : List Nat) :
    walk c f i a ≠ 0 ↔ travels c f i a := by
  induction a generalizing i with
  | nil => simp [walk,travels]
  | cons x t ih =>
    rw [walk,travels,← ih,Ne,Int.mul_eq_zero]
    omega

theorem walk_sign {c f : Word} {i : Nat} {a : List Nat} (h : travels c f i a) :
    walk c f i a = pathSign c a := by
  induction a generalizing i with
  | nil => rfl
  | cons x t ih =>
    rw [travels] at h
    have := bit_bool c x
    have := bit_bool f (i+x)
    have hs : bit c x - bit f (i+x) = 2 * bit c x - 1 := by omega
    rw [walk,pathSign,hs,ih h.2]

theorem junction_append (c f : Word) (i : Nat) (p : List Nat) (x : Nat) (t : List Nat) :
    junction c f i (p ++ x::t) =
    walk c f i p * junction c f (i+p.sum) (x::t) := by
  induction p generalizing i with
  | nil => simp [walk]
  | cons a p ih =>
    rw [List.cons_append, walk, List.sum_cons, ← Nat.add_assoc, Int.mul_assoc, ← ih]
    cases p <;> rfl

/-- Every ordering occurs in the labelled sum at least in its given order. -/
theorem signed_identity (a : List Nat) : ∃ s, (s,a) ∈ signed a := by
  induction a with
  | nil => exact ⟨1, by simp [signed]⟩
  | cons x xs ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t * (-1)^0, ?_⟩
    rw [signed]
    exact List.mem_flatMap.mpr ⟨(t,xs),ht,List.mem_map.mpr ⟨0, by simp,rfl⟩⟩

theorem sum_nonzero {α : Type} {F : α → Int} {xs : List α}
    (h : (xs.map F).sum ≠ 0) : ∃ x ∈ xs, F x ≠ 0 := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases ha : F a = 0
    · obtain ⟨x,hx,he⟩ := ih (by simpa [ha] using h)
      exact ⟨x, List.mem_cons_of_mem a hx, he⟩
    · exact ⟨a,by simp,ha⟩

theorem sum_fixed_sign {α : Type} {F : α → Int} {s : Int} (hs : s ≠ 0)
    (xs : List α) (h : ∀ x ∈ xs, F x = 0 ∨ F x = s) :
    (xs.map F).sum ≠ 0 ↔ ∃ x ∈ xs, F x ≠ 0 := by
  refine ⟨sum_nonzero, ?_⟩
  have aux : ∀ l : List α, (∀ x ∈ l, F x = 0 ∨ F x = s) →
      (s > 0 ∧ 0 ≤ (l.map F).sum) ∨ (s < 0 ∧ (l.map F).sum ≤ 0) := by
    intro l
    induction l with
    | nil => intro; simp; omega
    | cons x l ih =>
      intro ha
      have h1 := ha x (by simp)
      have h2 := ih (fun y hy => ha y (by simp [hy]))
      rw [List.map_cons,List.sum_cons]
      omega
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro hx
    have ht := fun y (hy : y ∈ xs) => h y (List.mem_cons_of_mem a hy)
    have hsign := aux xs ht
    have ha := h a (by simp)
    rw [List.map_cons,List.sum_cons]
    obtain ⟨x,hx,he⟩ := hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := ih ht ⟨_,hx,he⟩
      omega

/-- Labelled coefficient of T at the monomial of actual step sizes. -/
def pathCoeff (c f : Word) (a : List Nat) : Int :=
  ((signed a).map (fun p => walk c f 0 p.2)).sum

theorem pathCoeff_nonzero (c f : Word) (a : List Nat) :
    pathCoeff c f a ≠ 0 ↔ ∃ p ∈ signed a, travels c f 0 p.2 := by
  unfold pathCoeff
  rw [sum_fixed_sign (sign_nonzero c a)]
  · simp only [walk_nonzero]
  · intro p hp
    by_cases he : walk c f 0 p.2 = 0
    · exact Or.inl he
    · exact Or.inr ((walk_sign ((walk_nonzero ..).mp he)).trans (sign_perm c (signed_perm hp)))


def GridPath (d N k : Nat) (a : List Nat) : Prop :=
  k < N ∧ a.sum = k ∧ ∀ x ∈ a, 0 < x ∧ d ∣ x

theorem GridPath.perm {a b : List Nat} {d N k : Nat}
    (h : GridPath d N k a) (he : b.Perm a) : GridPath d N k b :=
  ⟨h.1,(perm_sum he).trans h.2.1, fun x hx => h.2.2 x (he.mem_iff.mp hx)⟩

/-- Equality of the degree supports, including an empty support at
unreachable vertices, implies equality of their minima. -/
theorem path_degree (c f : Word) (d k r : Nat) :
    (∃ a, GridPath d (c.length+1) k a ∧ a.length = r ∧ pathCoeff c f a ≠ 0) ↔
    (∃ a, GridPath d (c.length+1) k a ∧ a.length = r ∧ travels c f 0 a) := by
  constructor
  · rintro ⟨a,ha,hl,hc⟩
    obtain ⟨p,hp,ht⟩ := (pathCoeff_nonzero ..).mp hc
    have he := signed_perm hp
    exact ⟨p.2,ha.perm he,he.length_eq.trans hl,ht⟩
  · rintro ⟨a,ha,hl,ht⟩
    obtain ⟨s,hs⟩ := signed_identity a
    exact ⟨a,ha,hl,(pathCoeff_nonzero ..).mpr ⟨(s,a),hs,ht⟩⟩

/-- Agreement of all off-grid columns after translation by t positions
of the original cut word. For t=d*k this is the common cyclic-period test. -/
def Stable (c : Word) (d t : Nat) : Prop :=
  ∀ x, 0 < x → x < c.length+1 → ¬d ∣ x →
    bit c ((x+t) % (c.length+1)) = bit c x

def Escape (c f : Word) (d : Nat) (u : List Nat) : Prop :=
  GridPath d (c.length+1) u.sum u ∧ travels c f 0 u ∧ ¬Stable c d u.sum

def gridCount (d : Nat) (a : List Nat) := (a.filter (fun x => decide (d ∣ x))).length

theorem first_off {a : List Nat} {d : Nat} (h : ∃ x ∈ a, ¬d ∣ x) :
    ∃ u x v, a = u ++ x::v ∧ (∀ n ∈ u, d ∣ n) ∧ ¬d ∣ x := by
  induction a with
  | nil => simp at h
  | cons n a ih =>
    by_cases hd : d ∣ n
    · obtain ⟨x,hx,hne⟩ := h
      have hx' : x ∈ a := (List.mem_cons.mp hx).resolve_left (by intro he; subst x; contradiction)
      obtain ⟨u,y,v,he,hg,hn⟩ := ih ⟨x,hx',hne⟩
      refine ⟨n::u,y,v,by simp [he],?_,hn⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hh
      · exact hd
      · exact hg _ hh
    · exact ⟨[],n,a,rfl,by simp,hd⟩

theorem dvd_sum {u : List Nat} {d : Nat} (h : ∀ x ∈ u, d ∣ x) : d ∣ u.sum := by
  induction u with
  | nil => exact Nat.dvd_zero _
  | cons n u ih =>
    rw [List.sum_cons]
    exact Nat.dvd_add (h n (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem gridCount_bound {u : List Nat} {d : Nat} (h : ∀ x ∈ u, d ∣ x) (v : List Nat) :
    u.length ≤ gridCount d (u ++ v) := by
  rw [gridCount,List.filter_append,List.filter_eq_self.mpr (by simpa using h)]
  simp

section Period
variable {c f : Word} {p d : Nat} {γ : Fin (c.length+1) → Int}
  (hp : Profile (fieldA c f) (fieldB c f) p d γ) (hs : c.length = f.length)
  (hq : EqualQuadratic c f)

include hp hs hq

theorem off_equal {a : Nat} (ha : ¬d ∣ a) (hh : a < c.length+1) :
    bit c a = bit f a ∧ γ ⟨a,hh⟩ = bit c a - bit c (c.length+1-a) :=
  off_grid hp hs hq ⟨a,hh⟩ (fun h => ha (Nat.dvd_trans hp.d_div h))

/-- A nonzero ordered off-grid term must start with an escaping path.
The prefix is stated in the original (unscaled) coordinates. -/
theorem escape_of_junction {a : List Nat} (ha : Valid a) (hw : a.sum = c.length+1)
    (hne : junction c f 0 a ≠ 0) (ho : ∃ x ∈ a, ¬d ∣ x) :
    ∃ u x v, a = u ++ x::v ∧ ¬ d ∣ x ∧ v ≠ [] ∧ Escape c f d u := by
  obtain ⟨u,x,v,rfl,hg,hx⟩ := first_off ho
  have hd := dvd_sum hg
  have hn := Nat.dvd_trans hp.d_div hp.p_div
  have hxpos := ha.2 x (by simp)
  have hv : v ≠ [] := by
    intro e
    subst v
    simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero] at hw
    rw [← hw] at hn
    exact hx ((Nat.dvd_add_iff_right hd).mpr hn)
  refine ⟨u,x,v,rfl,hx,hv,?_⟩
  cases v with
  | nil => contradiction
  | cons y v =>
    have hy := ha.2 y (by simp)
    rw [junction_append,Nat.zero_add,junction] at hne
    have hwk : walk c f 0 u ≠ 0 := fun h => hne (by rw [h,Int.zero_mul])
    have he : bit c x ≠ bit f (u.sum+x) := fun h =>
      hne (by rw [h,Int.sub_self,Int.zero_mul,Int.mul_zero])
    simp only [List.sum_append,List.sum_cons] at hw
    refine ⟨⟨by omega,rfl,fun t ht => ⟨ha.2 t (List.mem_append_left _ ht),hg t ht⟩⟩,
            (walk_nonzero ..).mp hwk,?_⟩
    intro hstable
    have hbit := hstable x hxpos (by omega) hx
    rw [Nat.add_comm x, Nat.mod_eq_of_lt (by omega)] at hbit
    have hne' : ¬d ∣ u.sum+x := fun hh => hx ((Nat.dvd_add_iff_right hd).mpr hh)
    exact he (hbit.symm.trans (off_equal hp hs hq hne' (by omega)).1)
end Period


/-- Labelled coefficient in the new commutative coordinates. -/
def newCoeff (c f : Word) (a : List Nat) :=
  sumSigned (fun l => junction c f 0 l - atom l) a

def offCount (d : Nat) (a : List Nat) := a.length - gridCount d a

theorem offCount_pos_iff (d : Nat) (a : List Nat) :
    0 < offCount d a ↔ ∃ x ∈ a, ¬d ∣ x := by
  have ht (m n : Nat) : 0 < n - m ↔ m < n := by omega
  rw [offCount,gridCount,ht]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have h0 : ∀ x ∈ a, decide (d ∣ x) = true := fun x hx =>
      decide_eq_true (Classical.byContradiction (fun he => hn ⟨x,hx,he⟩))
    rw [List.filter_eq_self.mpr h0] at h
    omega
  · rintro ⟨x,hx,hn⟩
    have h := List.length_filter_le (fun t => decide (d ∣ t)) a
    apply Nat.lt_of_le_of_ne h
    intro he
    have heq := List.Sublist.eq_of_length List.filter_sublist he
    have := List.filter_eq_self.mp heq x hx
    exact hn (of_decide_eq_true this)

theorem offCount_perm {a b : List Nat} (d : Nat) (h : a.Perm b) :
    offCount d a = offCount d b := by
  unfold offCount gridCount
  rw [h.length_eq,(h.filter _).length_eq]

theorem degree_balance (d : Nat) (a : List Nat) :
    gridCount d a + offCount d a = a.length := by
  unfold offCount gridCount
  exact Nat.add_sub_of_le (List.length_filter_le _ _)

section End
variable {c f : Word} {p d : Nat} {γ : Fin (c.length+1) → Int}
  (hp : Profile (fieldA c f) (fieldB c f) p d γ) (hs : c.length = f.length)
  (hq : EqualQuadratic c f)

include hp hs hq

/-- Monomial version of Lemma 4.2. This includes the case where
no escaping vertex is reachable. -/
theorem escape_of_newCoeff {a : List Nat} (ha : Valid a) (hw : a.sum = c.length+1)
    (hne : newCoeff c f a ≠ 0) (ho : 0 < offCount d a) :
    ∃ u, Escape c f d u ∧ u.length ≤ gridCount d a := by
  obtain ⟨z,hz,he⟩ := sum_nonzero hne
  have hperm := signed_perm hz
  have hvalid : Valid z.2 := by
    refine ⟨?_, fun x hx => ha.2 x (hperm.mem_iff.mp hx)⟩
    intro he
    have hlen := hperm.length_eq
    rw [he,List.length_nil] at hlen
    exact ha.1 (List.length_eq_zero_iff.mp hlen.symm)
  have hweight := (perm_sum hperm).trans hw
  have ho' := (offCount_pos_iff d z.2).mp (by rwa [offCount_perm d hperm])
  have hatom : atom z.2 = 0 := by
    have hd := Nat.dvd_trans hp.d_div hp.p_div
    rw [← hweight] at hd
    obtain ⟨x,hx,hn⟩ := ho'
    cases ez : z.2 with
    | nil => rfl
    | cons y t =>
      cases t with
      | nil =>
        rw [ez] at hx hd
        simp at hx hd
        exact False.elim (hn (hx ▸ hd))
      | cons => rfl
  dsimp only at he
  rw [hatom,Int.sub_zero] at he
  obtain ⟨u,x,v,hu,_,_,he'⟩ := escape_of_junction hp hs hq hvalid hweight he ho'
  refine ⟨u,he',?_⟩
  have hc : gridCount d z.2 = gridCount d a := (hperm.filter _).length_eq
  rw [← hc,hu]
  exact gridCount_bound (fun x hx => (he'.1.2.2 x hx).2) _

theorem shortest_bound {r : Nat} (hmin : ∀ u, Escape c f d u → r ≤ u.length)
    {a : List Nat} (ha : Valid a) (hw : a.sum = c.length+1) (hne : newCoeff c f a ≠ 0)
    (ho : 0 < offCount d a) : r + offCount d a ≤ a.length := by
  obtain ⟨u,hu,hl⟩ := escape_of_newCoeff hp hs hq ha hw hne ho
  have := hmin _ hu
  have := degree_balance d a
  omega

omit hp hs hq in
def delta (c : Word) (k a : Nat) := bit c (a+k) - bit c a

theorem exit_edge {k a : Nat} (hk : d ∣ k) (ha : ¬ d ∣ a)
    (hw : k+a < c.length+1) :
    bit c a - bit f (k+a) = -delta c k a := by
  have h' : ¬d ∣ k+a := fun h => ha ((Nat.dvd_add_iff_right hk).mpr h)
  have he := (off_equal hp hs hq h' hw).1
  unfold delta; rw [Nat.add_comm a]; omega

theorem two_off {k a b : Nat} (hk : d ∣ k) (ha : ¬d ∣ a) (hb : ¬d ∣ b)
    (hw : k+a+b = c.length+1) :
    delta c k a + delta c k b = 0 := by
  have h0a : 0 < a := Nat.pos_of_ne_zero (by intro e; exact ha (e ▸ Nat.dvd_zero _))
  have h0b : 0 < b := Nat.pos_of_ne_zero (by intro e; exact hb (e ▸ Nat.dvd_zero _))
  have h' : ¬d ∣ k+a := fun h => ha ((Nat.dvd_add_iff_right hk).mpr h)
  have he := (off_equal hp hs hq h' (by omega)).2
  have he' := (off_equal hp hs hq ha (by omega)).2
  have ht := (hp.periods k).mpr hk (res _ a)
  have h1 : res (c.length+1) (k+a) = ⟨k+a,by omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (by omega))
  have h2 : res (c.length+1) a = ⟨a,by omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (by omega))
  rw [← res_add,Nat.add_comm a,h1,h2] at ht
  rw [show c.length+1-(k+a) = b by omega] at he
  rw [show c.length+1-a = b+k by omega] at he'
  unfold delta
  rw [Nat.add_comm a]
  omega

theorem two_cancel {k a b : Nat} (hk : d ∣ k) (ha : ¬d ∣ a) (hb : ¬d ∣ b)
    (hw : k+a+b = c.length+1) :
    junction c f k [a,b] + junction c f k [b,a] = 0 := by
  have h0a : 0 < a := Nat.pos_of_ne_zero (by intro e; exact ha (e ▸ Nat.dvd_zero _))
  have h0b : 0 < b := Nat.pos_of_ne_zero (by intro e; exact hb (e ▸ Nat.dvd_zero _))
  have ht := two_off hp hs hq hk ha hb hw
  simp only [junction,Int.mul_one]
  rw [exit_edge hp hs hq hk ha (by omega),exit_edge hp hs hq hk hb (by omega)]
  omega
end End


def suffix3 (c f : Word) (k a b e : Nat) :=
    junction c f k [a,b,e] + junction c f k [a,e,b] +
    (junction c f k [b,e,a] + junction c f k [b,a,e]) +
    (junction c f k [e,a,b] + junction c f k [e,b,a])

section Triple
variable {c f : Word} {p d : Nat} {γ : Fin (c.length+1) → Int}
  (hp : Profile (fieldA c f) (fieldB c f) p d γ) (hs : c.length = f.length)
  (hq : EqualQuadratic c f)

theorem off_pos {a d : Nat} (h : ¬ d ∣ a) : 0 < a :=
  Nat.pos_of_ne_zero (by intro e; exact h (e ▸ Nat.dvd_zero _))

include hp hs hq

theorem last_difference {x : Nat} (hx : ¬ d ∣ x) (hx' : x < c.length+1) :
    bit c x - bit f (c.length+1-x) = γ (res _ x) := by
  have hd := Nat.dvd_trans hp.d_div hp.p_div
  have hx0 := off_pos hx
  have hr : ¬d ∣ c.length+1-x := by
    intro h
    have := Nat.dvd_sub hd h
    rw [Nat.sub_sub_self (Nat.le_of_lt hx')] at this
    contradiction
  have e := off_equal hp hs hq hx hx'
  have e' := off_equal hp hs hq hr (by omega)
  have hrx : res (c.length+1) x = ⟨x,hx'⟩ := Fin.ext (Nat.mod_eq_of_lt hx')
  rw [hrx,← e.2.symm,← e'.1]

theorem pair_last {k a b e : Nat} (hk : d ∣ k) (ha : ¬d ∣ a) (hb : ¬d ∣ b)
    (he : ¬d ∣ e) (hw : k+a+b+e = c.length+1) :
    junction c f k [a,b,e] + junction c f k [a,e,b] =
    -delta c k a * (γ (res _ b) + γ (res _ e)) := by
  have := off_pos ha
  have := off_pos hb
  have := off_pos he
  have h₁ := last_difference hp hs hq hb (by omega)
  have h₂ := last_difference hp hs hq he (by omega)
  rw [show c.length + 1 - b = k+a+e by omega] at h₁
  rw [show c.length + 1 - e = k+a+b by omega] at h₂
  simp only [junction,Int.mul_one]
  rw [exit_edge hp hs hq hk ha (by omega),← Int.mul_add]
  congr 1
  omega

/-- The cyclic identity for the six labelled orders of the last three
steps, with no distinctness assumption on a, b, e. -/
theorem three_off {k a b e : Nat} (hk : d ∣ k) (ha : ¬d ∣ a) (hb : ¬d ∣ b)
    (he : ¬d ∣ e) (hw : k+a+b+e = c.length+1) :
    suffix3 c f k a b e =
      -(delta c k a * (γ (res _ b) + γ (res _ e)) +
        delta c k b * (γ (res _ e) + γ (res _ a)) +
        delta c k e * (γ (res _ a) + γ (res _ b))) := by
  rw [suffix3, pair_last hp hs hq hk ha hb he hw,
    pair_last hp hs hq hk hb he ha (by omega),
    pair_last hp hs hq hk he ha hb (by omega)]
  simp only [Int.neg_mul]
  omega

theorem active_delta_zero {k a : Nat} (hk : d ∣ k) (ha : ¬d ∣ a)
    (hw : k+a < c.length+1) (hact : γ (res _ a) ≠ 0) : delta c k a = 0 := by
  have h := (hp.periods k).mpr hk (res _ a)
  have ha' := off_pos ha
  have h1 : res (c.length+1) (a+k) = ⟨a+k,by omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (by omega))
  have h2 : res (c.length+1) a = ⟨a,by omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (by omega))
  rw [← res_add,h1,h2] at h
  rw [h2] at hact
  have h3 : ¬d ∣ a+k := fun he => ha ((Nat.dvd_add_iff_left hk).mpr he)
  have he := (off_equal hp hs hq ha (by omega)).2
  have he' := (off_equal hp hs hq h3 (by omega)).2
  have := bit_bool c a
  have := bit_bool c (a+k)
  have := bit_bool c (c.length+1-a)
  have := bit_bool c (c.length+1-(a+k))
  unfold delta
  omega
end Triple


/-! ## Multiplicativity of the substitutions -/

/-- Noncommutative Cauchy product. Splits occur before the first part,
after any part, and at the end. -/
def mul (F G : Series) : Series
  | [] => F [] * G []
  | a :: r => F [] * G (a::r) + mul (fun u => F (a::u)) G r

def step (c : Word) (F : Series) (a : Nat) : Series
  | [] => F [a]
  | b :: r => F (a::b::r) + bit c a * F ((a+b)::r)

theorem change_step (c : Word) (F : Series) (a : Nat) (r : List Nat) :
    change c F (a::r) = change c (step c F a) r := by
  cases r with
  | nil => rfl
  | cons b r =>
    rw [change]
    apply change_cons
    intro n t
    rfl

theorem change_add (c : Word) (F G : Series) (a : List Nat) :
    change c (fun u => F u + G u) a = change c F a + change c G a := by
  induction a generalizing F G with
  | nil => rfl
  | cons x xs ih =>
    rw [change_step,change_step c F,change_step c G,← ih]
    apply congrArg (fun f => change c f xs)
    funext l
    cases l with
    | nil => rfl
    | cons b r => simp only [step]; grind

theorem mul_add (F G H : Series) (a : List Nat) :
    mul (fun u => F u + G u) H a = mul F H a + mul G H a := by
  induction a generalizing F G with
  | nil => simp only [mul,Int.add_mul]
  | cons x xs ih =>
    simp only [mul]
    rw [ih (fun u => F (x::u)) (fun u => G (x::u))]
    grind

theorem mul_scale (t : Int) (F G : Series) (a : List Nat) :
    mul (fun u => t * F u) G a = t * mul F G a := by
  induction a generalizing F with
  | nil => simp only [mul,Int.mul_assoc]
  | cons x xs ih =>
    simp only [mul]
    rw [ih (fun u => F (x::u))]
    grind

theorem step_mul (c : Word) (F G : Series) (a : Nat) :
    step c (mul F G) a =
    (fun u => F [] * step c G a u + mul (step c F a) G u) := by
  funext l
  cases l with
  | nil => simp only [step,mul]
  | cons b r =>
    simp only [step,mul]
    rw [mul_add (fun u => F (a::b::u)) (fun u => bit c a * F ((a+b)::u)),
        mul_scale (bit c a) (fun u => F ((a+b)::u))]
    grind

theorem change_mul (c : Word) (F G : Series) (l : List Nat) :
    change c (mul F G) l = mul (change c F) (change c G) l := by
  induction l generalizing F G with
  | nil => rfl
  | cons a r ih =>
    rw [change_step, step_mul, change_add c (fun u => F [] * step c G a u),
        change_scale, ih, mul, change_step c G]
    have he : (fun u => change c F (a::u)) = change c (step c F a) :=
      funext (change_step c F a)
    rw [he]
    rfl

theorem expand_mul (c : Word) (F G : Series) (l : List Nat) :
    expand c (mul F G) l = mul (expand c F) (expand c G) l := by
  have hf : change c (expand c F) = F := funext (change_expand c F)
  have hg : change c (expand c G) = G := funext (change_expand c G)
  have he : change c (mul (expand c F) (expand c G)) = mul F G := by
    funext u
    rw [change_mul,hf,hg]
  rw [← he,expand_change]

theorem change_delta (c f : Word) (a : List Nat) :
    change c (fun u => ordered f 0 u - ordered c 0 u) a = junction c f 0 a - atom a := by
  have he : (fun u => ordered f 0 u - ordered c 0 u) =
      (fun u => ordered f 0 u + (-1) * ordered c 0 u) := by
    funext u
    omega
  rw [he, change_add c (ordered f 0) (fun u => (-1) * ordered c 0 u),
      change_scale, change_ordered, change_ordered, junction_self]
  omega



/-! ## Symmetrization by insertion of one labelled part -/

theorem insert_empty (x : Nat) (F : Series) : insertSum F x [] = F [x] := by
  change F [x] + 0 = _
  omega

theorem insert_cons (F : Series) (x y : Nat) (a : List Nat) :
    insertSum F x (y::a) = F (x::y::a) + insertSum (fun l => F (y::l)) x a := by
  unfold insertSum
  rw [List.range_succ_eq_map,List.map_cons,List.sum_cons]
  simp only [List.map_map,List.length_cons]
  rfl

theorem insert_add (F G : Series) (x : Nat) (a : List Nat) :
    insertSum (fun u => F u + G u) x a = insertSum F x a + insertSum G x a := by
  induction a generalizing F G with
  | nil => simp [insert_empty]
  | cons y u ih =>
    rw [insert_cons,insert_cons,insert_cons,
        ih (fun u => F (y::u)) (fun u => G (y::u))]
    omega

theorem insert_scale (F : Series) (x : Nat) (k : Int) (a : List Nat) :
    insertSum (fun u => k * F u) x a = k * insertSum F x a := by
  induction a generalizing F with
  | nil => simp [insert_empty]
  | cons y u ih =>
    rw [insert_cons,insert_cons,ih (fun u => F (y::u)), Int.mul_add]

theorem insert_mul (F G : Series) (x : Nat) (a : List Nat) :
    insertSum (mul F G) x a =
    mul (insertSum F x) G a + mul F (insertSum G x) a := by
  induction a generalizing F G with
  | nil => simp only [insert_empty,mul]; omega
  | cons y a ih =>
    rw [insert_cons,mul]
    conv => rhs; lhs; rw [mul]
    have h : (fun u => mul F G (y::u)) =
      fun u => F [] * G (y::u) + mul (fun v => F (y::v)) G u := rfl
    rw [h,insert_add (fun u => F [] * G (y::u)) (mul (fun v => F (y::v)) G),
      insert_scale (fun u => G (y::u)), ih]
    have he : (fun u => insertSum F x (y::u)) = fun u =>
      F (x::y::u) + insertSum (fun v => F (y::v)) x u := funext (insert_cons F x y)
    rw [he,mul_add (fun u => F (x::y::u)) (insertSum (fun v => F (y::v)) x)]
    simp only [mul,insert_cons,insert_empty]
    grind

theorem sym_add (F G : Series) (a : List Nat) :
    sumSigned (fun u => F u + G u) a = sumSigned F a + sumSigned G a := by
  unfold sumSigned
  generalize signed a = l
  induction l <;> simp_all <;> omega

theorem sym_scale (k : Int) (F : Series) (a : List Nat) :
    sumSigned (fun u => k * F u) a = k * sumSigned F a := by
  unfold sumSigned
  generalize signed a = l
  induction l <;> simp_all [Int.mul_add]

theorem sym_empty (F : Series) : sumSigned F [] = F [] := by
  change F [] + 0 = _
  omega

theorem sym_mul_cons (F G : Series) (x : Nat) (a : List Nat) :
    sumSigned (mul F G) (x::a) =
    sumSigned (mul (insertSum F x) G) a + sumSigned (mul F (insertSum G x)) a := by
  rw [sumSigned_cons, funext (insert_mul F G x),sym_add]

def EquivS (F G : Series) : Prop := ∀ a, sumSigned F a = sumSigned G a

theorem symmetric_mul (F G : Series) : EquivS (mul F G) (mul G F) := by
  intro a
  induction a generalizing F G with
  | nil => rw [sym_empty,sym_empty,mul,mul,Int.mul_comm]
  | cons x a ih =>
    rw [sym_mul_cons,sym_mul_cons,ih (insertSum F x) G,ih F (insertSum G x),Int.add_comm]

theorem sym_mul_right {F G : Series} (h : EquivS F G) (H : Series) :
    EquivS (mul F H) (mul G H) := by
  intro a
  induction a generalizing F G H with
  | nil =>
    have he := h []
    rw [sym_empty,sym_empty] at he
    rw [sym_empty,sym_empty,mul,mul,he]
  | cons x a ih =>
    have hi : EquivS (insertSum F x) (insertSum G x) := by
      intro u; rw [← sumSigned_cons,← sumSigned_cons,h]
    rw [sym_mul_cons,sym_mul_cons,ih hi,ih h]


theorem sym_mul_left {F G : Series} (h : EquivS F G) (H : Series) :
    EquivS (mul H F) (mul H G) := by
  intro a
  rw [symmetric_mul H F, sym_mul_right h H, symmetric_mul G H]

def single (v : List Nat) : Series := fun w => if w = v then 1 else 0

theorem mul_single (u v : List Nat) : mul (single u) (single v) = single (u++v) := by
  funext w
  induction w generalizing u with
  | nil => cases u <;> simp [mul,single]
  | cons x w ih =>
    rw [mul]
    cases u with
    | nil =>
      have h : (fun t => single [] (x::t)) = (fun t => (0:Int) * single [] t) := by
        funext t; simp [single]
      rw [h,mul_scale]
      simp [single]
    | cons y u =>
      by_cases he : x = y
      · subst y
        have h : (fun t => single (x::u) (x::t)) = single u := by funext t; simp [single]
        rw [h,ih]
        simp [single]
      · have h : (fun t => single (y::u) (x::t)) = (fun t => (0:Int) * single [] t) := by
          funext t; simp [single,he]
        rw [h,mul_scale]
        simp [single,he]

theorem change_append (c : Word) (u v : List Nat) :
    change c (single (u++v)) = mul (change c (single u)) (change c (single v)) := by
  rw [← mul_single]; exact funext (change_mul c _ _)

theorem change_perm (c : Word) {b a : List Nat} (h : b.Perm a) :
    EquivS (change c (single b)) (change c (single a)) := by
  induction h with
  | nil => exact fun _ => rfl
  | cons x _ ih =>
    have he (a : List Nat) : change c (single (x::a)) =
      mul (change c (single [x])) (change c (single a)) := change_append c [x] a
    conv => lhs; rw [he]
    conv => rhs; rw [he]
    exact sym_mul_left ih _
  | swap x y a =>
    have he (x y : Nat) : change c (single (x::y::a)) =
      mul (mul (change c (single [x])) (change c (single [y]))) (change c (single a)) := by
      rw [← change_append,← change_append]; rfl
    rw [he,he x y]
    exact sym_mul_right (symmetric_mul _ _) _
  | trans _ _ ih ih' => exact fun a => (ih a).trans (ih' a)

theorem single_perm {b a : List Nat} (h : b.Perm a) :
    EquivS (single b) (single a) := by
  induction h with
  | nil => exact fun _ => rfl
  | cons x _ ih =>
    have he (a : List Nat) : single (x::a) =
      mul (single [x]) (single a) := (mul_single [x] a).symm
    conv => lhs; rw [he]
    conv => rhs; rw [he]
    exact sym_mul_left ih _
  | swap x y a =>
    have he (x y : Nat) : single (x::y::a) =
      mul (mul (single [x]) (single [y])) (single a) := by
      rw [mul_single,mul_single]; rfl
    rw [he,he x y]
    exact sym_mul_right (symmetric_mul _ _) _
  | trans _ _ ih ih' => exact fun a => (ih a).trans (ih' a)



structure Functional (L : Series → Int) : Prop where
  add : ∀ F G, L (fun v => F v + G v) = L F + L G
  scale : ∀ k F, L (fun v => k * F v) = k * L F
  invariant : ∀ u v : List Nat, u.Perm v → L (single u) = L (single v)

def SymValue (c : Word) (a : List Nat) (F : Series) := sumSigned (change c F) a

theorem sym_linearity (c : Word) (a : List Nat) : Functional (SymValue c a) := by
  constructor
  · intro F G
    unfold SymValue
    rw [funext (change_add c F G),sym_add]
  · intro k F
    unfold SymValue
    rw [funext (change_scale c k F),sym_scale]
  · intro u v h
    exact change_perm c h a

def restrictOrbit (F : Series) (a : List Nat) : Series :=
  fun v => if v.Perm a then F v else 0

theorem sumSigned_nonzero (a : List Nat) : sumSigned (single a) a ≠ 0 := by
  obtain ⟨s,hs⟩ := signed_identity a
  unfold sumSigned
  apply (sum_fixed_sign (s := 1) (by decide) _ _).mpr
  · exact ⟨(s,a),hs, by simp [single]⟩
  · intro p _
    simp [single]; grind

theorem orbit_sum (F : Series) (a : List Nat) :
    (fun v => ((signed a).map (fun p => F p.2 * single p.2 v)).sum) =
    fun v => sumSigned (single a) a * restrictOrbit F a v := by
  funext v
  by_cases h : v.Perm a
  · rw [restrictOrbit,ite_eq_left h,← single_perm h a, Int.mul_comm,← sym_scale]
    unfold sumSigned
    apply congrArg List.sum
    apply List.map_inj_left.mpr
    intro p _
    by_cases h₁ : p.2 = v
    · simp [single,h₁]
    · simp [single,h₁,Ne.symm h₁]
  · rw [restrictOrbit,ite_eq_right h,Int.mul_zero]
    apply Classical.byContradiction
    intro he
    obtain ⟨p,hp,hn⟩ := sum_nonzero he
    have hne : v ≠ p.2 := fun he => h (he ▸ signed_perm hp)
    exact hn (by simp [single,hne])

theorem Functional.sum {L : Series → Int} (hl : Functional L)
    (F : Series) (ps : List (Int × List Nat)) :
    L (fun v => (ps.map (fun p => F p.2 * single p.2 v)).sum) =
      (ps.map (fun p => F p.2 * L (single p.2))).sum := by
  induction ps with
  | nil =>
    have hz := hl.scale 0 F
    simpa only [Int.zero_mul,List.map_nil,List.sum_nil] using hz
  | cons z zs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [hl.add (fun v => F z.2 * single z.2 v) (fun v =>
      (zs.map (fun p => F p.2 * single p.2 v)).sum), hl.scale,ih]

theorem Functional.on_orbit {L : Series → Int} (hl : Functional L)
    (F : Series) (a : List Nat) (hF : sumSigned F a = 0) :
    L (restrictOrbit F a) = 0 := by
  have hh := hl.sum F (signed a)
  rw [orbit_sum,hl.scale] at hh
  have ht : ((signed a).map (fun p => F p.2 * L (single p.2))).sum =
      sumSigned (fun v => L (single a) * F v) a := by
    unfold sumSigned
    apply congrArg List.sum
    apply List.map_inj_left.mpr
    intro p hp
    rw [hl.invariant _ _ (signed_perm hp),Int.mul_comm]
  rw [ht,sym_scale,hF,Int.mul_zero] at hh
  exact (Int.mul_eq_zero.mp hh).resolve_left (sumSigned_nonzero a)


def eraseOrbit (F : Series) (a : List Nat) : Series :=
  fun v => if v.Perm a then 0 else F v

theorem Functional.erase {L : Series → Int} (hl : Functional L)
    (F : Series) (a : List Nat) (hF : sumSigned F a = 0) :
    L F = L (eraseOrbit F a) := by
  have he : F = (fun v => restrictOrbit F a v + eraseOrbit F a v) := by
    funext v
    unfold restrictOrbit eraseOrbit
    split <;> omega
  conv => lhs; rw [he]
  rw [hl.add (restrictOrbit F a) (eraseOrbit F a), hl.on_orbit F a hF,Int.zero_add]

theorem symmetric_congr {F G : Series} {a : List Nat}
    (h : ∀ v, v.Perm a → F v = G v) : sumSigned F a = sumSigned G a := by
  unfold sumSigned
  exact congrArg List.sum (List.map_congr_left (fun p hp => h _ (signed_perm hp)))

theorem sym_zero {F : Series} {a : List Nat} (h : ∀ v, v.Perm a → F v = 0) :
    sumSigned F a = 0 := by
  rw [symmetric_congr (G := fun v => (0:Int) * F v) (fun v hv => by rw [h v hv, Int.zero_mul]),
      sym_scale, Int.zero_mul]

theorem erase_preserves {F : Series} (h : ∀ b, sumSigned F b = 0)
    (a b : List Nat) : sumSigned (eraseOrbit F a) b = 0 := by
  by_cases he : b.Perm a
  · exact sym_zero (fun v hv => by simp [eraseOrbit,hv.trans he])
  · refine Eq.trans (symmetric_congr (G := F) ?_) (h b)
    intro v hv
    have hn : ¬v.Perm a := fun hh => he (hv.symm.trans hh)
    simp [eraseOrbit,hn]

/-- One orbit can be removed at a time. Any prescribed finite family
of input coefficients can therefore be set to zero without altering L. -/
theorem Functional.kill {L : Series → Int} (hl : Functional L)
    (F : Series) (h : ∀ b, sumSigned F b = 0) (s : List (List Nat)) :
    ∃ G, L F = L G ∧ (∀ b, sumSigned G b = 0) ∧ ∀ v ∈ s, G v = 0 := by
  induction s with
  | nil => exact ⟨F,rfl,h,by simp⟩
  | cons a s ih =>
    obtain ⟨G,he,hg,hgs⟩ := ih
    refine ⟨eraseOrbit G a, he.trans (hl.erase G a (hg a)), erase_preserves hg a, ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · simp [eraseOrbit]
    · simp [eraseOrbit,hgs v hv]

def deps : List Nat → List (List Nat)
  | [] => [[]]
  | [a] => [[a]]
  | a :: b :: r => ((deps (b::r)).map (a::·)) ++ ((deps (b::r)).map (merge a))

theorem change_deps {F : Series} {a : List Nat} (c : Word) (h : ∀ v ∈ deps a, F v = 0) :
    change c F a = 0 := by
  induction a generalizing F with
  | nil => exact h [] (by simp [deps])
  | cons a t ih =>
    cases t with
    | nil => exact h [a] (by simp [deps])
    | cons b t =>
      rw [change]
      apply ih
      intro v hv
      rw [h (a::v) (by rw [deps]; exact List.mem_append_left _ (List.mem_map.mpr ⟨v,hv,rfl⟩)),
        h (merge a v) (by rw [deps]; exact List.mem_append_right _ (List.mem_map.mpr ⟨v,hv,rfl⟩))]
      simp


theorem change_vanishes (c : Word) (F : Series) (h : ∀ b, sumSigned F b = 0) (a : List Nat) :
    sumSigned (change c F) a = 0 := by
  obtain ⟨G,he,_,hg⟩ := (sym_linearity c a).kill F h
    ((signed a).flatMap fun p => deps p.2)
  refine he.trans ?_
  apply Classical.byContradiction
  intro hn
  obtain ⟨p,hp,hne⟩ := sum_nonzero hn
  apply hne
  apply change_deps
  intro v hv
  exact hg v (List.mem_flatMap.mpr ⟨p,hp,hv⟩)

theorem triangular (c : Word) (F : Series) {a : List Nat} (ha : Valid a)
    (h : ∀ b, Valid b → b.sum = a.sum → b.length < a.length → F b = 0) :
    change c F a = F a := by
  induction a generalizing F with
  | nil => exact False.elim (ha.1 rfl)
  | cons x a ih =>
    cases a with
    | nil => rfl
    | cons y t =>
      have hx := ha.2 x (by simp)
      have hv : Valid (y::t) := ⟨by simp,fun n hn => ha.2 n (List.mem_cons_of_mem x hn)⟩
      have merged (b : List Nat) (hb : Valid b) (hb' : b.sum = (y::t).sum)
          (hl : b.length ≤ (y::t).length) : F (merge x b) = 0 := by
        cases b with
        | nil => exact False.elim (hb.1 rfl)
        | cons z u =>
          rw [merge]
          apply h
          · refine ⟨by simp, ?_⟩
            intro n hn
            rcases List.mem_cons.mp hn with rfl | hn
            · omega
            · exact hb.2 n (List.mem_cons_of_mem z hn)
          · simp only [List.sum_cons] at *; omega
          · simp only [List.length_cons] at *; omega
      rw [change, ih _ hv]
      · rw [merged _ hv rfl (Nat.le_refl _),Int.mul_zero,Int.add_zero]
      · intro b hb hb' hl
        have he : F (x::b) = 0 := by
          apply h
          · refine ⟨by simp,fun n hn => ?_⟩
            rcases List.mem_cons.mp hn with rfl | hn
            · exact hx
            · exact hb.2 n hn
          · rw [List.sum_cons,hb']; rfl
          · exact Nat.succ_lt_succ hl
        rw [he,merged _ hb hb' (by omega),Int.mul_zero,Int.add_zero]

theorem valid_perm {a b : List Nat} (h : a.Perm b) (hb : Valid b) : Valid a := by
  refine ⟨?_,fun n hn => hb.2 n (h.mem_iff.mp hn)⟩
  intro he
  have hl := h.length_eq
  rw [he,List.length_nil] at hl
  exact hb.1 (List.length_eq_zero_iff.mp hl.symm)

/-- A triangular change in the free series preserves the lowest degree
of the commutative image, including cancellation between different
orders of the same parts. -/
theorem initial (c : Word) (F : Series) {a : List Nat} (ha : Valid a)
    (h : ∀ b, Valid b → b.sum = a.sum → b.length < a.length → sumSigned F b = 0) :
    sumSigned (change c F) a = sumSigned F a := by
  classical
  let small := fun b : List Nat => Valid b ∧ b.sum = a.sum ∧ b.length < a.length
  let G : Series := fun b => if small b then F b else 0
  let H : Series := fun b => if small b then 0 else F b
  have hG : ∀ b, sumSigned G b = 0 := by
    intro b
    have iffS (v : List Nat) (hv : v.Perm b) : small v ↔ small b := by
      have hvalid : Valid v ↔ Valid b := ⟨valid_perm hv.symm,valid_perm hv⟩
      simp only [small,hvalid,perm_sum hv,hv.length_eq]
    by_cases hb : small b
    · rw [symmetric_congr (G := F) (fun v hv => by simp [G,(iffS v hv).mpr hb])]
      exact h _ hb.1 hb.2.1 hb.2.2
    · exact sym_zero (fun v hv => by simp [G,iffS v hv,hb])
  have hf : F = (fun v => G v + H v) := by
    funext v; unfold G H; split <;> omega
  conv => lhs; rw [hf]
  rw [funext (change_add c G H), sym_add, change_vanishes c G hG, Int.zero_add]
  apply symmetric_congr
  intro v hv
  have hv' := valid_perm hv ha
  rw [triangular c H hv']
  · simp [H,small,hv.length_eq]
  · intro b hb hb' hl
    have ht : small b := ⟨hb,hb'.trans (perm_sum hv),by rwa [← hv.length_eq]⟩
    simp [H,ht]


theorem sym_ordered (w : Word) {a : List Nat} (ha : Valid a) (hw : w.length+1 = a.sum) :
    sumSigned (ordered w 0) a = coeff w a := by
  change sumSigned (ordered w 0) a = sumSigned (fun l => chiCoeff w (word l)) a
  apply symmetric_congr
  intro v hv
  exact ordered_coeff (f := w) (i := 0) (valid_perm hv ha)
    (by simp only [List.drop_zero,perm_sum hv,hw])

theorem sym_delta {c f : Word} (hs : c.length = f.length)
    {a : List Nat} (ha : Valid a) (hw : c.length+1 = a.sum) :
    sumSigned (fun u => ordered f 0 u - ordered c 0 u) a = coeff f a - coeff c a := by
  have he : (fun u => ordered f 0 u - ordered c 0 u) =
      (fun u => ordered f 0 u + (-1) * ordered c 0 u) := by
    funext u
    omega
  rw [he,sym_add (ordered f 0) (fun u => (-1) * ordered c 0 u),
    sym_scale, sym_ordered c ha hw, sym_ordered f ha (by rwa [← hs])]
  omega

/-- Full lowest-degree claim of Lemma 4.1 in the coefficient model. -/
theorem newCoeff_initial {c f : Word} {u v : List Nat} {σ : Int}
    (h : Candidate c f u v σ) {a : List Nat} (ha : Valid a)
    (hw : c.length + 1 = a.sum) (hl : a.length ≤ u.length) :
    newCoeff c f a = coeff f a - coeff c a := by
  let F := fun l => ordered f 0 l - ordered c 0 l
  have he : change c F = (fun l => junction c f 0 l - atom l) := funext (change_delta c f)
  rw [newCoeff, ← he, initial c F ha, sym_delta h.same ha hw]
  intro b hb hb' hl'
  have ht := hw.trans hb'.symm
  unfold F
  rw [sym_delta h.same hb ht,h.lower b hb ht (by omega), Int.sub_self]

theorem newCoeff_lower {c f : Word} {u v : List Nat} {σ : Int}
    (h : Candidate c f u v σ) {a : List Nat} (ha : Valid a)
    (hw : c.length + 1 = a.sum) (hl : a.length < u.length) : newCoeff c f a = 0 := by
  rw [newCoeff_initial h ha hw (by omega),h.lower a ha hw hl,Int.sub_self]

theorem newCoeff_leading {c f : Word} {u v : List Nat} {σ : Int}
    (h : Candidate c f u v σ) {a : List Nat} (ha : Valid a)
    (hw : c.length + 1 = a.sum) (hl : a.length = u.length) :
    newCoeff c f a = σ * det u v a := by
  rw [newCoeff_initial h ha hw (by omega),h.leading a ha hw hl]

/-- In degree D, each determinant monomial containing an off-grid index
requires an escaping prefix whose length is at most its grid degree. -/
theorem det_escape {c f : Word} {u v : List Nat} {σ : Int} {p d : Nat}
    {γ : Fin (c.length+1) → Int} (h : Candidate c f u v σ)
    (hp : Profile (fieldA c f) (fieldB c f) p d γ)
    {a : List Nat} (ha : Valid a) (hw : c.length+1 = a.sum)
    (hl : a.length = u.length) (he : det u v a ≠ 0) (ho : 0 < offCount d a) :
    ∃ l, Escape c f d l ∧ l.length ≤ gridCount d a := by
  apply escape_of_newCoeff hp h.same h.quadratic_eq ha hw.symm _ ho
  rw [newCoeff_leading h ha hw hl]
  exact Int.mul_ne_zero (by have := h.sign; omega) he

theorem det_off_bound {c f : Word} {u v : List Nat} {σ : Int} {p d r : Nat}
    {γ : Fin (c.length+1) → Int} (h : Candidate c f u v σ)
    (hp : Profile (fieldA c f) (fieldB c f) p d γ)
    (hmin : ∀ l, Escape c f d l → r ≤ l.length) (hmax : u.length ≤ r+3)
    {a : List Nat} (ha : Valid a) (hw : c.length+1 = a.sum)
    (hl : a.length = u.length) (he : det u v a ≠ 0) : offCount d a ≤ 3 := by
  by_cases ho : 0 < offCount d a
  · obtain ⟨l,he',hg⟩ := det_escape h hp ha hw hl he ho
    have := hmin l he'
    have := degree_balance d a
    omega
  · omega



/-- A first off-grid part before position r+1 forces a zero term. -/
def Early (d r : Nat) (F : Series) : Prop :=
  ∀ u x v, (∀ n ∈ u, d ∣ n) → u.length < r → ¬ d ∣ x → F (u ++ x::v) = 0

def focused (c f : Word) (a : List Nat) : Int :=
  if a.sum = c.length+1 ∧ a ≠ [] ∧ a.all (fun x => decide (0 < x)) then
    junction c f 0 a - atom a else 0

theorem focused_eq {c f : Word} {l : List Nat} (hl : Valid l) (hw : l.sum = c.length+1) :
    focused c f l = junction c f 0 l - atom l := by
  have hall : l.all (fun x => decide (0 < x)) := by
    rw [List.all_eq_true]
    exact fun x hx => decide_eq_true (hl.2 x hx)
  simp [focused,hw,hl.1,hall]

theorem focus_sym {c f : Word} {a : List Nat} (ha : Valid a) (hw : a.sum = c.length+1) :
    newCoeff c f a = sumSigned (focused c f) a := by
  apply symmetric_congr
  intro v hv
  exact (focused_eq (valid_perm hv ha) ((perm_sum hv).trans hw)).symm

theorem early_term {c f : Word} {p d r : Nat} {γ : Fin (c.length+1) → Int}
    (hp : Profile (fieldA c f) (fieldB c f) p d γ)
    (hs : c.length = f.length) (hq : EqualQuadratic c f)
    (hr : ∀ u, Escape c f d u → r ≤ u.length) : Early d r (focused c f) := by
  intro u x v hg hl hx
  unfold focused
  split
  · rename_i h
    obtain ⟨hw,hne,hall⟩ := h
    have hd := dvd_sum hg
    have hn := Nat.dvd_trans hp.d_div hp.p_div
    have hv : v ≠ [] := by
      intro hv
      subst v
      simp only [List.sum_append, List.sum_cons,List.sum_nil,Nat.add_zero] at hw
      rw [← hw] at hn
      exact hx ((Nat.dvd_add_iff_right hd).mpr hn)
    cases v with
    | nil => contradiction
    | cons y v =>
      have hpos : ∀ t ∈ (u ++ x::y::v), 0 < t := by
        intro t ht
        exact of_decide_eq_true ((List.all_eq_true.mp hall) t ht)
      have hy := hpos y (by simp)
      have hxpos := hpos x (by simp)
      have hatom : atom (u ++ x::y::v) = 0 := by
        cases u with
        | nil => rfl
        | cons a u => cases u <;> rfl
      rw [hatom,Int.sub_zero,junction_append,Nat.zero_add,junction]
      simp only [List.sum_append,List.sum_cons] at hw
      by_cases hz : walk c f 0 u = 0
      · rw [hz,Int.zero_mul]
      have st : Stable c d u.sum := by
        apply Classical.byContradiction
        intro hno
        have hpath : Escape c f d u :=
          ⟨⟨by omega,rfl,fun t ht => ⟨hpos _ (List.mem_append_left _ ht),hg _ ht⟩⟩,
            (walk_nonzero ..).mp hz,hno⟩
        exact Nat.not_le_of_lt hl (hr u hpath)
      have he := st x hxpos (by omega) hx
      rw [Nat.add_comm x,Nat.mod_eq_of_lt (by omega)] at he
      have hne' : ¬d ∣ u.sum+x := fun hh => hx ((Nat.dvd_add_iff_right hd).mpr hh)
      rw [← he,(off_equal hp hs hq hne' (by omega)).1,Int.sub_self,Int.zero_mul,Int.mul_zero]
  · rfl

theorem inserted_early {F : Series} {d r : Nat} (he : Early d r F)
    {x : Nat} (hx : ¬d ∣ x) {u : List Nat} (hg : ∀ n ∈ u, d ∣ n) (hl : u.length ≤ r)
    (v : List Nat) :
    insertSum F x (u ++ v) = insertSum (fun a => F (u ++ a)) x v := by
  induction u generalizing r F with
  | nil => rfl
  | cons n u ih =>
    have hn := hg n (by simp)
    have ht : Early d (r-1) (fun a => F (n::a)) := by
      intro p y t hp hp' hy
      exact he (n::p) y t (by simp [hn];exact hp) (by simp; omega) hy
    rw [List.cons_append, insert_cons]
    have hz := he [] x (n::(u++v)) (by simp) (by simp at hl; simp; omega) hx
    rw [List.nil_append] at hz
    rw [hz, Int.zero_add]
    exact ih ht (fun y hy => hg _ (List.mem_cons_of_mem n hy))
      (by simp only [List.length_cons] at hl; omega)

theorem Early.insert {F : Series} {d r : Nat} (he : Early d r F)
    {x : Nat} (hx : ¬d ∣ x) : Early d r (insertSum F x) := by
  intro u a v hg hl ha
  rw [inserted_early he hx hg (Nat.le_of_lt hl),insert_cons]
  rw [he _ _ _ hg hl hx]
  have hz : (fun t => F (u ++ a::t)) = (fun t => (0:Int) * F t) := by
    funext t; rw [he u a t hg hl ha,Int.zero_mul]
  rw [hz,insert_scale,Int.zero_mul,Int.zero_add]


theorem only_last {F : Series} {d r : Nat} (he : Early d r F)
    {x : Nat} (hx : ¬d ∣ x) {u : List Nat} (hg : ∀ n ∈ u, d ∣ n) (hl : u.length ≤ r) :
    insertSum F x u = F (u++[x]) := by
  simpa only [List.append_nil,insert_empty] using inserted_early he hx hg hl []

theorem last_two {F : Series} {d r : Nat} (he : Early d r F)
    {x y : Nat} (hx : ¬d ∣ x) (hy : ¬d ∣ y) {u : List Nat}
    (hg : ∀ n ∈ u, d ∣ n) (hl : u.length ≤ r) :
    insertSum (insertSum F x) y u = F (u++[x,y]) + F (u++[y,x]) := by
  rw [only_last (he.insert hx) hy hg hl,inserted_early he hx hg hl,insert_cons,insert_empty]

theorem last_three {F : Series} {d r : Nat} (he : Early d r F)
    {x y z : Nat} (hx : ¬d ∣ x) (hy : ¬d ∣ y) (hz : ¬d ∣ z) {u : List Nat}
    (hg : ∀ n ∈ u, d ∣ n) (hl : u.length ≤ r) :
    insertSum (insertSum (insertSum F x) y) z u =
      F (u++[x,y,z]) + F (u++[x,z,y]) + (F (u++[y,z,x]) + F (u++[y,x,z])) +
      (F (u++[z,x,y]) + F (u++[z,y,x])) := by
  rw [last_two (he.insert hx) hy hz hg hl,inserted_early he hx hg hl,
      inserted_early he hx hg hl]
  simp only [insert_cons,insert_empty]
  omega

theorem focused_append {c f : Word} {d k : Nat} {u v : List Nat} {x y : Nat}
    (hg : GridPath d (c.length+1) k u) (hx : 0 < x) (hy : 0 < y)
    (hv : ∀ n ∈ v, 0 < n) (hw : k+x+y+v.sum = c.length+1) :
    focused c f (u ++ x::y::v) =
    walk c f 0 u * junction c f k (x::y::v) := by
  have ha : Valid (u ++ x::y::v) := by
    refine ⟨by simp, ?_⟩
    intro n hn
    rcases List.mem_append.mp hn with he | he
    · exact (hg.2.2 n he).1
    · simp only [List.mem_cons] at he
      rcases he with rfl | rfl | he
      · exact hx
      · exact hy
      · exact hv _ he
  have hatom : atom (u ++ x::y::v) = 0 := by
    cases u with
    | nil => rfl
    | cons a u => cases u <;> rfl
  rw [focused_eq ha (by simp only [List.sum_append,List.sum_cons,hg.2.1];omega),
      hatom,Int.sub_zero,junction_append,Nat.zero_add,hg.2.1]

section Labelled
variable {c f : Word} {p d r : Nat} {γ : Fin (c.length+1) → Int}
  (hp : Profile (fieldA c f) (fieldB c f) p d γ) (hs : c.length = f.length)
  (hq : EqualQuadratic c f) (hr : ∀ l, Escape c f d l → r ≤ l.length)
  {k : Nat} {m : List Nat} (hm : GridPath d (c.length+1) k m) (hl : m.length = r)

theorem grid_dvd {d N k : Nat} {m : List Nat} (h : GridPath d N k m) : d ∣ k := by
  rw [← h.2.1]
  exact dvd_sum (fun x hx => (h.2.2 _ hx).2)

include hp hs hq hr hm hl

theorem two_labelled {a b : Nat} (ha : ¬d ∣ a) (hb : ¬d ∣ b)
    (hw : k+a+b = c.length+1) : newCoeff c f (a::b::m) = 0 := by
  have h1 := off_pos ha
  have h2 := off_pos hb
  have hv : Valid (a::b::m) := by
    refine ⟨by simp, ?_⟩
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact h1
    rcases List.mem_cons.mp hn with rfl | hn
    · exact h2
    · exact (hm.2.2 _ hn).1
  rw [focus_sym hv (by simp only [List.sum_cons,hm.2.1];omega),sumSigned_cons,sumSigned_cons]
  apply sym_zero
  intro l he
  have hg := hm.perm he
  have ht := early_term hp hs hq hr
  have hgl : ∀ n ∈ l, d ∣ n := fun n hn => (hg.2.2 _ hn).2
  rw [last_two ht ha hb hgl (by rw [he.length_eq,hl];omega),
      focused_append hg h1 h2 (by simp) (by simp;omega),
      focused_append hg h2 h1 (by simp) (by simp;omega), ← Int.mul_add,
      two_cancel hp hs hq (grid_dvd hm) ha hb hw,Int.mul_zero]


theorem three_labelled {a b e : Nat} (ha : ¬d ∣ a) (hb : ¬d ∣ b)
    (he : ¬d ∣ e) (hw : k+a+b+e = c.length+1) :
    newCoeff c f (a::b::e::m) =
      -pathCoeff c f m *
        (delta c k a * (γ (res _ b) + γ (res _ e)) +
         delta c k b * (γ (res _ e) + γ (res _ a)) +
         delta c k e * (γ (res _ a) + γ (res _ b))) := by
  have h1 := off_pos ha
  have h2 := off_pos hb
  have h3 := off_pos he
  have hv : Valid (a::b::e::m) := by
    refine ⟨by simp, ?_⟩
    intro n hn
    simp only [List.mem_cons] at hn
    rcases hn with rfl | rfl | rfl | hn
    · exact h1
    · exact h2
    · exact h3
    · exact (hm.2.2 _ hn).1
  rw [focus_sym hv (by simp only [List.sum_cons,hm.2.1];omega),
    sumSigned_cons,sumSigned_cons,sumSigned_cons, Int.neg_mul,←Int.mul_neg,
    ←three_off hp hs hq (grid_dvd hm) ha hb he hw,Int.mul_comm]
  change _ = _ * sumSigned (walk c f 0) m
  rw [← sym_scale]
  apply symmetric_congr
  intro l hperm
  have hg := hm.perm hperm
  have ht := early_term hp hs hq hr
  have hgl : ∀ n ∈ l, d ∣ n := fun n hn => (hg.2.2 _ hn).2
  rw [last_three ht ha hb he hgl (by rw [hperm.length_eq,hl];omega),
      focused_append hg h1 h2 (by simp [h3]) (by simp;omega),
      focused_append hg h1 h3 (by simp [h2]) (by simp;omega),
      focused_append hg h2 h3 (by simp [h1]) (by simp;omega),
      focused_append hg h2 h1 (by simp [h3]) (by simp;omega),
      focused_append hg h3 h1 (by simp [h2]) (by simp;omega),
      focused_append hg h3 h2 (by simp [h1]) (by simp;omega)]
  dsimp only [suffix3]
  grind

end Labelled


theorem insert_comm (F : Series) (x y : Nat) (a : List Nat) :
    insertSum (insertSum F x) y a = insertSum (insertSum F y) x a := by
  induction a generalizing F with
  | nil => simp only [insert_empty,insert_cons];omega
  | cons b a ih =>
    have hh (x : Nat) : (fun t => insertSum F x (b::t)) =
      fun t => F (x::b::t) + insertSum (fun u => F (b::u)) x t := funext (insert_cons F x b)
    rw [insert_cons,insert_cons (insertSum F y),hh x,hh y,
        insert_add (fun t => F (x::b::t)),insert_add (fun t => F (y::b::t)),ih,
        insert_cons F x y,insert_cons F y x]
    simp only [insert_cons]
    omega

theorem sym_perm (F : Series) {a b : List Nat} (h : a.Perm b) :
    sumSigned F a = sumSigned F b := by
  induction h generalizing F with
  | nil => rfl
  | cons x _ ih => rw [sumSigned_cons,sumSigned_cons,ih]
  | swap x y t =>
    rw [sumSigned_cons,sumSigned_cons,sumSigned_cons,sumSigned_cons]
    exact congrArg (fun f => sumSigned f t) (funext (insert_comm F y x))
  | trans _ _ ih ih' => exact (ih F).trans (ih' F)

theorem sorted_parts (a : List Nat) (d : Nat) :
    ∃ z m : List Nat, a.Perm (z++m) ∧ z.length = offCount d a ∧
      m.length = gridCount d a ∧ (∀ x ∈ z, ¬d ∣ x) ∧ (∀ x ∈ m, d ∣ x) := by
  let p := fun x : Nat => decide (d ∣ x)
  let m := a.filter p
  let z := a.filter (fun x => !p x)
  have he : a.Perm (z++m) :=
    (List.filter_append_perm p a).symm.trans List.perm_append_comm
  have hh := he.length_eq
  rw [List.length_append] at hh
  refine ⟨z,m,he,?_,rfl,?_,?_⟩
  · change z.length = a.length - m.length
    omega
  · intro x hx
    simpa [p] using (List.mem_filter.mp hx).2
  · intro x hx
    simpa [p] using (List.mem_filter.mp hx).2

theorem no_single {a : List Nat} {d : Nat} (h : d ∣ a.sum) : offCount d a ≠ 1 := by
  intro h₁
  obtain ⟨z,m,he,hz,_,hzo,hmg⟩ := sorted_parts a d
  rw [h₁] at hz
  obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp hz
  subst z
  rw [perm_sum he,List.singleton_append,List.sum_cons] at h
  exact hzo x (by simp) ((Nat.dvd_add_iff_left (dvd_sum hmg)).mpr h)

/-- If all r available grid steps are required, no monomial can have just
two more factors, both off-grid. The two labelled ends cancel. -/
theorem no_two {c f : Word} {p d r : Nat} {γ : Fin (c.length+1) → Int}
    (hp : Profile (fieldA c f) (fieldB c f) p d γ) (hs : c.length = f.length)
    (hq : EqualQuadratic c f) (hr : ∀ l, Escape c f d l → r ≤ l.length)
    {a : List Nat} (ha : Valid a) (hw : c.length+1 = a.sum) (h2 : offCount d a = 2)
    (hg : gridCount d a = r) : newCoeff c f a = 0 := by
  obtain ⟨z,m,he,hz,hl,hzo,hmg⟩ := sorted_parts a d
  rw [h2] at hz
  have h2z : ∃ x y : Nat, z = [x,y] := by
    cases z with
    | nil => simp at hz
    | cons x z =>
      have ht : z.length = 1 := by simp at hz; exact hz
      obtain ⟨y,hy⟩ := List.length_eq_one_iff.mp ht
      exact ⟨x,y,by rw [hy]⟩
  obtain ⟨x,y,hxy⟩ := h2z
  subst z
  have hx := hzo x (by simp)
  have hy := hzo y (by simp)
  have := off_pos hx
  have := off_pos hy
  rw [perm_sum he] at hw
  have hsum : m.sum+x+y = c.length+1 := by simp at hw; omega
  have hpath : GridPath d (c.length+1) m.sum m := by
    refine ⟨by omega,rfl, fun n hn => ⟨ha.2 _ (he.mem_iff.mpr ?_),hmg _ hn⟩⟩
    exact List.mem_append_right _ hn
  rw [newCoeff,sym_perm _ he]
  exact two_labelled hp hs hq hr hpath (hl.trans hg) hx hy hsum



/-- A visible nonconstant displacement, expressed in the original units. -/
structure Variation (c : Word) (d k v a b : Nat) : Prop where
  pos : 0 < v
  lt : v < d
  left : a % d = v
  right : b % d = v
  ax : k+a < c.length+1
  bx : k+b < c.length+1
  varies : delta c k a ≠ delta c k b

section Vary
variable {N p d : Nat} [NeZero N] {A B γ : Fin N → Int} (h : Profile A B p d γ)
include h

theorem gamma_mod (a : Nat) : γ (res N a) = γ (res N (a%d)) := by
  have he := (h.periods (d * (a/d))).mpr (Nat.dvd_mul_right _ _) (res N (a%d))
  rwa [← res_add,Nat.mod_add_div] at he

theorem gamma_opp {i j : Nat} (hij : d ∣ i+j) :
    γ (res N i) = -γ (res N j) := by
  have ht := (h.periods _).mpr hij (-res N j)
  rw [res_add,FinAbel.comm (res N i),← FinAbel.assoc,FinAbel.comm (-(res N j)),
    FinAbel.inv, FinAbel.comm 0,FinAbel.zero,h.odd] at ht
  exact ht

theorem active_shift {v : Nat} (hv : 0 < v) (hvd : v < d) :
    ∃ u, 0 < u ∧ u < d ∧ γ (res N u) ≠ 0 ∧ γ (res N (u+v)) ≠ γ (res N u) := by
  have hnon : ¬ Period γ (res N v) := by
    intro ht
    exact Nat.not_le_of_lt hvd (Nat.le_of_dvd hv ((h.periods v).mp ht))
  have hex : ∃ x, γ x ≠ 0 ∧ γ (x+res N v) ≠ γ x := by
    apply Classical.byContradiction
    intro hn
    have hstep : ∀ x, γ x ≠ 0 → γ (x+res N v) = γ x :=
      fun x hx => Classical.byContradiction (fun he => hn ⟨x,hx,he⟩)
    have hstab := stabilizes (P := fun x => γ x ≠ 0) (t := res N v)
      (fun x hx => by rw [hstep x hx];exact hx)
    apply hnon
    intro x
    by_cases hx : γ x ≠ 0
    · exact hstep x hx
    · have ht := mt (hstab x).mp hx
      rw [Classical.byContradiction hx,Classical.byContradiction ht]
  obtain ⟨x,hx,he⟩ := hex
  have hx' := gamma_mod h x.val
  rw [res_val] at hx'
  have hxy := (h.periods _).mpr (Nat.dvd_mul_right d (x.val/d)) (res N (x.val%d+v))
  have hm : x.val%d + v + d*(x.val/d) = x.val+v := by
    have := Nat.mod_add_div x.val d;omega
  rw [← res_add,hm,res_add,res_val] at hxy
  refine ⟨x.val%d, ?_, Nat.mod_lt _ (by have := h.d_bound; omega), ?_, ?_⟩
  · apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,res_zero,h.odd.zero] at hx'
    contradiction
  · rwa [← hx']
  · rwa [← hx',← hxy]

theorem active_residues {v : Nat} (hv : 0 < v) (hvd : v < d) (h0 : γ (res N v) = 0) :
    ∃ u w, 0 < u ∧ 0 < w ∧ u < d ∧ w < d ∧
      (v+w+u = d ∨ v+w+u = 2*d) ∧
      γ (res N u) ≠ 0 ∧ γ (res N u) + γ (res N w) ≠ 0 := by
  obtain ⟨u,hu,hud,hn,he⟩ := active_shift h hv hvd
  have hne : u+v ≠ d := by
    intro hh
    have hneg := gamma_opp h (i := u) (j := v) (by rw [hh]; exact Nat.dvd_refl _)
    omega
  by_cases ht : u+v < d
  · let w := d-(u+v)
    have hw : u+v+w = d := by omega
    have hneg := gamma_opp h (i := u+v) (j := w) (by rw [hw]; exact Nat.dvd_refl _)
    exact ⟨u,w,hu,by omega,hud,by omega,Or.inl (by omega),hn,by omega⟩
  · let w := 2*d-(u+v)
    have hw : u+v+w = 2*d := by omega
    have hneg := gamma_opp h (i := u+v) (j := w) (by rw [hw,Nat.mul_comm]; exact Nat.dvd_mul_right _ _)
    exact ⟨u,w,hu,by omega,hud,by omega,Or.inr (by omega),hn,by omega⟩
end Vary

theorem off_mod {v a d : Nat} (hv : 0 < v) (ha : a%d = v) : ¬d ∣ a := by
  intro h
  rw [Nat.mod_eq_zero_of_dvd h] at ha
  omega

theorem reflected_mod {N d k v a : Nat} (hd : d ∣ N) (hk : d ∣ k)
    (hv : 0 < v) (hl : v < d) (ha : a%d = v) (hw : k+a < N) :
    (N-k-a)%d = d-v := by
  let b := N-k-a
  have h0 : d ∣ a+b := (Nat.dvd_add_iff_right hk).mpr (by rw [show k+(a+b) = N by omega]; exact hd)
  have hm : (a+b)%d = 0 := Nat.mod_eq_zero_of_dvd h0
  rw [Nat.add_mod,ha] at hm
  have hb := Nat.mod_lt b (show 0 < d by omega)
  change b%d = d-v
  by_cases ht : v + b%d < d
  · rw [Nat.mod_eq_of_lt ht] at hm; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm
    omega

section Neutral
variable {c f : Word} {p d k v a b : Nat} {γ : Fin (c.length+1) → Int}
    (hp : Profile (fieldA c f) (fieldB c f) p d γ) (hs : c.length = f.length)
    (hq : EqualQuadratic c f) (hk : d ∣ k) (hv : Variation c d k v a b)
include hp hs hq hk hv

theorem Variation.reflect :
    Variation c d k (d-v) (c.length+1-k-a) (c.length+1-k-b) := by
  have hd := Nat.dvd_trans hp.d_div hp.p_div
  have ha := reflected_mod hd hk hv.pos hv.lt hv.left hv.ax
  have hb := reflected_mod hd hk hv.pos hv.lt hv.right hv.bx
  have hv' : 0 < d-v := Nat.sub_pos_of_lt hv.lt
  have h1 := off_mod hv.pos hv.left
  have h2 := off_mod hv.pos hv.right
  have := off_pos h1
  have := off_pos h2
  have := hv.ax
  have := hv.bx
  have := hv.pos
  refine ⟨hv',by omega,ha,hb,by omega,by omega,?_⟩
  have := two_off hp hs hq hk h1 (off_mod hv' ha) (by omega)
  have := two_off hp hs hq hk h2 (off_mod hv' hb) (by omega)
  have := hv.varies
  omega

theorem Variation.neutral : γ (res _ v) = 0 := by
  apply Classical.byContradiction
  intro hn
  have hga := gamma_mod hp a
  have hgb := gamma_mod hp b
  rw [hv.left] at hga
  rw [hv.right] at hgb
  apply hv.varies
  rw [active_delta_zero hp hs hq hk (off_mod hv.pos hv.left) hv.ax (by rwa [hga]),
    active_delta_zero hp hs hq hk (off_mod hv.pos hv.right) hv.bx (by rwa [hgb])]
end Neutral


/-- A nonzero labelled term with exactly three off-grid variables. -/
def Triple (c f : Word) (d r : Nat) : Prop :=
  ∃ a, Valid a ∧ a.sum = c.length+1 ∧ a.length = r+3 ∧
    offCount d a = 3 ∧ newCoeff c f a ≠ 0

section Visible
variable {c f : Word} {p d r k : Nat} {γ : Fin (c.length+1) → Int}
  (hp : Profile (fieldA c f) (fieldB c f) p d γ) (hs : c.length = f.length)
  (hq : EqualQuadratic c f) (hr : ∀ l, Escape c f d l → r ≤ l.length)
  {m : List Nat} (hm : GridPath d (c.length+1) k m) (hl : m.length = r)
  (hn : pathCoeff c f m ≠ 0)
include hp hs hq hr hm hl hn

theorem triple_of_step {s u v w : Nat} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (ht : v+w+u = d) (hnv : γ (res _ v) = 0) (hnu : γ (res _ u) ≠ 0)
    (hsm : s%d = v) (hsx : k+s < c.length+1)
    (hterm : delta c k s * (γ (res _ w) + γ (res _ u)) + delta c k w * γ (res _ u) ≠ 0) :
    Triple c f d r := by
  have hso := off_mod hv hsm
  have hwo := off_mod hw (Nat.mod_eq_of_lt (show w < d by omega))
  have hk := grid_dvd hm
  let y := c.length+1-k-s
  have hy : y%d = d-v :=
    reflected_mod (Nat.dvd_trans hp.d_div hp.p_div) hk hv (by omega) hsm hsx
  have hh := Nat.mod_add_div y d
  let z := y-w
  have hzm : z%d = u := by
    rw [show z = u + d*(y/d) by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have hzo := off_mod hu hzm
  have hz := off_pos hzo
  have hsum : k+s+w+z = c.length+1 := by omega
  have hgs := gamma_mod hp s
  have hgz := gamma_mod hp z
  rw [hsm,hnv] at hgs
  rw [hzm] at hgz
  refine ⟨s::w::z::m, ⟨by simp, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro n h
    simp only [List.mem_cons] at h
    rcases h with rfl | rfl | rfl | h
    · exact off_pos hso
    · exact hw
    · exact hz
    · exact (hm.2.2 n h).1
  · simp only [List.sum_cons,hm.2.1];omega
  · simp [hl]
  · have hg : m.filter (fun x => decide (d ∣ x)) = m := List.filter_eq_self.mpr
      (fun x hx => decide_eq_true (hm.2.2 x hx).2)
    simp [offCount,gridCount,hso,hwo,hzo,hg];omega
  · have hdz := active_delta_zero hp hs hq hk hzo (by omega) (by rwa [hgz])
    rw [three_labelled hp hs hq hr hm hl hso hwo hzo hsum,hgs,hgz,hdz,
      Int.zero_mul,Int.add_zero,Int.add_zero]
    exact Int.mul_ne_zero (by omega) hterm

theorem triple_of_oriented {u v w a b : Nat} (hv : Variation c d k v a b)
    (hu : 0 < u) (hw : 0 < w) (ht : v+w+u = d)
    (hnu : γ (res _ u) ≠ 0) (hnw : γ (res _ u) + γ (res _ w) ≠ 0) :
    Triple c f d r := by
  have h0 := Variation.neutral hp hs hq (grid_dvd hm) hv
  have haux (s : Nat) := triple_of_step (s:=s) hp hs hq hr hm hl hn hu hv.pos hw ht h0 hnu
  by_cases ha : delta c k a * (γ (res _ w) + γ (res _ u)) + delta c k w * γ (res _ u) ≠ 0
  · exact haux a hv.left hv.ax ha
  · apply haux b hv.right hv.bx
    intro hb
    have hh : (delta c k a - delta c k b) * (γ (res _ w) + γ (res _ u)) ≠ 0 :=
      Int.mul_ne_zero (by have := hv.varies; omega) (by omega)
    rw [Int.sub_mul] at hh
    omega

theorem triple_of_variation {v a b : Nat} (hv : Variation c d k v a b) : Triple c f d r := by
  have h0 := Variation.neutral hp hs hq (grid_dvd hm) hv
  obtain ⟨u,w,hu,hw,hud,hwd,ht,hn1,hn2⟩ := active_residues hp hv.pos hv.lt h0
  rcases ht with ht | ht
  · exact triple_of_oriented hp hs hq hr hm hl hn hv hu hw ht hn1 hn2
  · have hv' := Variation.reflect hp hs hq (grid_dvd hm) hv
    have hnu := gamma_opp hp (i := d-u) (j := u) (by rw [Nat.sub_add_cancel (by omega)]; exact Nat.dvd_refl _)
    have hnw := gamma_opp hp (i := d-w) (j := w) (by rw [Nat.sub_add_cancel (by omega)]; exact Nat.dvd_refl _)
    have := hv.lt
    exact triple_of_oriented hp hs hq hr hm hl hn hv'
      (Nat.sub_pos_of_lt hud) (Nat.sub_pos_of_lt hwd) (by omega) (by omega) (by omega)
end Visible


/-- The finite alternative in Lemma 4.3. The endpoint is expressed in
weight units, so that the columns have spacing d. -/
def Visible (c f : Word) (d : Nat) : Prop :=
  ∀ r, (∀ l, Escape c f d l → r ≤ l.length) →
    (∃ l, Escape c f d l ∧ l.length = r) →
    ∃ m v a b, GridPath d (c.length+1) m.sum m ∧ m.length = r ∧
      pathCoeff c f m ≠ 0 ∧ Variation c d m.sum v a b

def Term (c : Word) (u v a : List Nat) : Prop :=
  Valid a ∧ c.length+1 = a.sum ∧ a.length = u.length ∧ det u v a ≠ 0

def Shortest (c f : Word) (d r : Nat) : Prop :=
  (∀ l, Escape c f d l → r ≤ l.length) ∧ (∃ l, Escape c f d l ∧ l.length = r)

theorem shortest_of_escape {c f : Word} {d : Nat} {m : List Nat} (he : Escape c f d m) :
    ∃ r, Shortest c f d r := by
  suffices ∀ n, (∃ l, Escape c f d l ∧ l.length ≤ n) → ∃ r, Shortest c f d r from
    this _ ⟨m,he,Nat.le_refl _⟩
  intro n
  induction n with
  | zero =>
    rintro ⟨l,hl,h0⟩
    exact ⟨0,fun _ _ => Nat.zero_le _, l,hl,by omega⟩
  | succ n ih =>
    rintro ⟨l,hl,h0⟩
    by_cases hn : ∃ m, Escape c f d m ∧ m.length ≤ n
    · exact ih hn
    · have hh : ∀ m, Escape c f d m → n+1 ≤ m.length :=
        fun m hm => Nat.lt_of_not_ge (fun h => hn ⟨m,hm,h⟩)
      exact ⟨n+1,hh,l,hl,Nat.le_antisymm h0 (hh l hl)⟩

section Degree
variable {c f : Word} {u v : List Nat} {σ : Int} {p d : Nat}
    {γ : Fin (c.length+1) → Int} (h : Candidate c f u v σ)
    (hp : Profile (fieldA c f) (fieldB c f) p d γ)
    (hvis : Visible c f d)

include h hp hvis

theorem shortest_triple {r : Nat} (hr : Shortest c f d r) : Triple c f d r := by
  obtain ⟨m,x,a,b,hm,hl,hn,hv⟩ := hvis r hr.1 hr.2
  exact triple_of_variation hp h.same h.quadratic_eq hr.1 hm hl hn hv

theorem rank_bound {r : Nat} (hr : Shortest c f d r) : u.length ≤ r+3 := by
  obtain ⟨a,ha,hw,hl,_,he⟩ := shortest_triple h hp hvis hr
  exact Nat.le_of_not_lt (fun hx => he (newCoeff_lower h ha hw.symm (by omega)))

/-- The weight obstruction, two-label cancellation, and a visible
shortest path force rank r+3 as soon as any off-grid factor occurs. -/
theorem off_rank {a : List Nat} (ha : Term c u v a) (ho : 0 < offCount d a) :
    ∃ r, Shortest c f d r ∧ u.length = r+3 ∧ offCount d a ≤ 3 := by
  obtain ⟨hv,hw,hl,he⟩ := ha
  obtain ⟨l,hes,hg⟩ := det_escape h hp hv hw hl he ho
  obtain ⟨r,hr⟩ := shortest_of_escape hes
  have hmax := rank_bound h hp hvis hr
  have hmin := hr.1 l hes
  have ht := degree_balance d a
  have hw' := Nat.dvd_trans hp.d_div hp.p_div
  rw [hw] at hw'
  have h1 := no_single hw'
  refine ⟨r,hr,?_,by omega⟩
  apply Classical.byContradiction
  intro hn
  have hc := no_two hp h.same h.quadratic_eq hr.1 hv hw (by omega) (by omega)
  rw [newCoeff_leading h hv hw hl] at hc
  exact Int.mul_ne_zero (by have := h.sign;omega) he hc

/-- Proposition 4.4 with Lemma 4.3 isolated as a premise.
The existential formulation includes the case with no escaping path. -/
theorem off_grid_alternatives :
    (∀ a, Term c u v a → offCount d a ≤ 3) ∧
    ((∃ a, Term c u v a ∧ offCount d a = 3) ↔
      ∃ r, Shortest c f d r ∧ u.length = r+3) ∧
    ((¬ ∃ a, Term c u v a ∧ offCount d a = 3) → ∀ a, Term c u v a → offCount d a = 0) := by
  have hi : (∃ a, Term c u v a ∧ offCount d a = 3) ↔
      ∃ r, Shortest c f d r ∧ u.length = r+3 := by
    constructor
    · rintro ⟨a,ha,he⟩
      obtain ⟨r,hr,hl,_⟩ := off_rank h hp hvis ha (by omega)
      exact ⟨r,hr,hl⟩
    · rintro ⟨r,hr,hl⟩
      obtain ⟨a,hv,hw,hl',ho,he⟩ := shortest_triple h hp hvis hr
      have hal := hl'.trans hl.symm
      rw [newCoeff_leading h hv hw.symm hal] at he
      refine ⟨a,⟨hv,hw.symm,hal,?_⟩,ho⟩
      intro e
      rw [e,Int.mul_zero] at he
      contradiction
  refine ⟨?_,hi,?_⟩
  · intro a ha
    by_cases ho : 0 < offCount d a
    · obtain ⟨_,_,_,he⟩ := off_rank h hp hvis ha ho
      exact he
    · omega
  · intro hn a ha
    apply Nat.eq_zero_of_not_pos
    intro ho
    obtain ⟨r,hr,hl,_⟩ := off_rank h hp hvis ha ho
    exact hn (hi.mpr ⟨r,hr,hl⟩)
end Degree



/-! ## Visibility of a shortest escaping path (Lemma 4.3)
We measure q in weight units. The sentinel -1 at grid positions makes
periods of the whole function exactly the common periods of the off-grid
columns that are themselves grid displacements. -/

def marked (c : Word) (d : Nat) (x : Fin (c.length+1)) : Int :=
  if d ∣ x.val then -1 else bit c x.val

theorem shift_mod {d N k : Nat} (hd : d ∣ N) (hk : d ∣ k) (x : Nat) :
    (x+k)%N%d = x%d := by
  rw [Nat.mod_mod_of_dvd _ hd,Nat.add_mod,Nat.mod_eq_zero_of_dvd hk,Nat.add_zero,Nat.mod_mod]

theorem marked_period {c : Word} {d k : Nat} (hd : d ∣ c.length+1) :
    Period (marked c d) (res _ k) ↔ d ∣ k ∧ Stable c d k := by
  constructor
  · intro hp
    have hk : d ∣ k := by
      have ht := hp 0
      rw [FinAbel.comm 0,FinAbel.zero] at ht
      have h0 : marked c d 0 = -1 := ite_eq_left (Nat.dvd_zero d)
      rw [h0] at ht
      by_cases hx : d ∣ (res (c.length+1) k).val
      · rw [Nat.dvd_iff_mod_eq_zero] at hx ⊢
        change k%(c.length+1)%d = 0 at hx
        rwa [Nat.mod_mod_of_dvd _ hd] at hx
      · rw [marked,ite_eq_right hx] at ht
        have := bit_bool c (res (c.length+1) k).val
        omega
    refine ⟨hk,?_⟩
    intro x _ hx h
    have hy := hp (res _ x)
    rw [← res_add] at hy
    change (if d ∣ (x+k)%(c.length+1) then -1 else bit c ((x+k)%(c.length+1))) =
      (if d ∣ x%(c.length+1) then -1 else bit c (x%(c.length+1))) at hy
    have h' : ¬d ∣ (x+k)%(c.length+1) := by
      rwa [Nat.dvd_iff_mod_eq_zero,shift_mod hd hk,← Nat.dvd_iff_mod_eq_zero]
    rwa [Nat.mod_eq_of_lt hx,ite_eq_right h,ite_eq_right h'] at hy
  · rintro ⟨hk,hs⟩ y
    have he : d ∣ (y+res _ k).val ↔ d ∣ y.val := by
      rw [← res_val y,← res_add,res_val]
      change d ∣ (y.val+k)%(c.length+1) ↔ _
      rw [Nat.dvd_iff_mod_eq_zero,shift_mod hd hk,← Nat.dvd_iff_mod_eq_zero]
    unfold marked
    simp only [he]
    split
    · rfl
    · next hn =>
      have ha := hs y.val (off_pos hn) y.isLt hn
      have hh : (y+res _ k).val = (y.val+k)%(c.length+1) := by
        rw [← res_val y,← res_add,res_val]
        rfl
      rwa [hh]

structure ColumnPeriod (c : Word) (d q : Nat) : Prop where
  pos : 0 < q
  weight : q ∣ c.length+1
  mult : d ∣ q
  test : ∀ k, d ∣ k → (Stable c d k ↔ q ∣ k)

theorem least_column {c : Word} {d : Nat} (hd : d ∣ c.length+1) :
    ∃ q, ColumnPeriod c d q := by
  obtain ⟨q,hp,hN,hq⟩ := cyclic_generator (period_group (marked c d))
  have hm := (marked_period hd).mp ((hq q).mpr (Nat.dvd_refl _))
  refine ⟨q,hp,hN,hm.1,?_⟩
  intro k hk
  rw [← hq,marked_period hd]
  simp [hk]

theorem ColumnPeriod.reduce {c : Word} {d q : Nat} (h : ColumnPeriod c d q)
    {x : Nat} (hx : ¬ d ∣ x) (hl : x < c.length+1) : bit c x = bit c (x%q) := by
  have hqm : x%q%d = x%d := Nat.mod_mod_of_dvd _ h.mult
  have hy : ¬ d ∣ x%q := by rwa [Nat.dvd_iff_mod_eq_zero,hqm,← Nat.dvd_iff_mod_eq_zero]
  have hu := (h.test _ (Nat.dvd_trans h.mult (Nat.dvd_mul_right q (x/q)))).mpr
    (Nat.dvd_mul_right _ _) _ (off_pos hy) (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hl) hy
  rwa [Nat.mod_add_div,Nat.mod_eq_of_lt hl] at hu

def cyclicDelta (c : Word) (k x : Nat) : Int := bit c ((x+k)%(c.length+1)) - bit c x

/-- Opposite changes occur within the same column. This uses closure
under a translation of a finite set in place of a telescoping sum. -/
theorem cyclic_variation {c : Word} {d k : Nat} (hd : d ∣ c.length+1) (hk : d ∣ k)
    (hn : ¬ Stable c d k) :
    ∃ x y, ¬d ∣ x ∧ x < c.length+1 ∧ y < c.length+1 ∧ y%d = x%d ∧
      cyclicDelta c k x ≠ 0 ∧ cyclicDelta c k y ≠ 0 ∧ cyclicDelta c k x ≠ cyclicDelta c k y := by
  have he : ∃ x, ¬d ∣ x ∧ x < c.length+1 ∧ bit c ((x+k)%(c.length+1)) ≠ bit c x := by
    apply Classical.byContradiction
    intro h
    apply hn
    intro x _ hl hx
    exact Classical.byContradiction (fun hh => h ⟨x,hx,hl,hh⟩)
  obtain ⟨x,hx,hl,hb⟩ := he
  let P := fun y : Fin (c.length+1) => y.val%d = x%d ∧ bit c y.val = bit c x
  have hreturn : ∃ y, ¬P y ∧ P (y+res _ k) := by
    apply Classical.byContradiction
    intro h
    have ht := stabilizes (P := fun y => ¬P y) (t := res _ k)
      (fun y hy hm => h ⟨y,hy,hm⟩)
    have hs := (ht (res _ x)).mp
    rw [← res_add] at hs
    exact hs (fun hh => hb hh.2) (by unfold P res; simp [Nat.mod_eq_of_lt hl])
  obtain ⟨y,hy,hy'⟩ := hreturn
  have hi : (y+res _ k).val = (y.val+k)%(c.length+1) := by
    rw [← res_val y,← res_add,res_val]
    rfl
  unfold P at hy hy'
  rw [hi,shift_mod hd hk] at hy'
  have := bit_bool c x
  have := bit_bool c y.val
  have := bit_bool c ((x+k)%(c.length+1))
  refine ⟨x,y.val,hx,hl,y.isLt,hy'.1,?_⟩
  unfold cyclicDelta
  omega

theorem ColumnPeriod.cyclic {c : Word} {d q k x : Nat} (h : ColumnPeriod c d q)
    (hk : d ∣ k) (hb : k+q ≤ c.length+1) (hx : ¬d ∣ x) (hl : x < c.length+1) :
    cyclicDelta c k x = delta c k (x%q) := by
  have hd := Nat.dvd_trans h.mult h.weight
  have h1 := Nat.mod_lt x h.pos
  have hx' : ¬ d ∣ (x+k)%(c.length+1) := by
    rwa [Nat.dvd_iff_mod_eq_zero,shift_mod hd hk,← Nat.dvd_iff_mod_eq_zero]
  have hx'' : ¬ d ∣ x%q+k := by
    rwa [← Nat.dvd_add_iff_left hk,Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ h.mult,← Nat.dvd_iff_mod_eq_zero]
  unfold cyclicDelta delta
  rw [h.reduce hx hl,h.reduce hx' (Nat.mod_lt _ (by omega)),h.reduce hx'' (by omega),
    Nat.mod_mod_of_dvd _ h.weight, Nat.add_mod x k q, Nat.add_mod (x%q) k q,Nat.mod_mod]

theorem ColumnPeriod.varies {c : Word} {d q k : Nat} (h : ColumnPeriod c d q)
    (hk : d ∣ k) (hn : ¬ q ∣ k) (hb : k+q ≤ c.length+1) :
    ∃ v a b, Variation c d k v a b := by
  have hd := Nat.dvd_trans h.mult h.weight
  have hs : ¬Stable c d k := fun he => hn ((h.test _ hk).mp he)
  obtain ⟨x,y,hx,hl,hy,hm,_,_,he⟩ := cyclic_variation hd hk hs
  have hy' : ¬ d ∣ y := by rwa [Nat.dvd_iff_mod_eq_zero,hm,← Nat.dvd_iff_mod_eq_zero]
  have := Nat.mod_lt x h.pos
  have := Nat.mod_lt y h.pos
  rw [h.cyclic hk hb hx hl,h.cyclic hk hb hy' hy] at he
  refine ⟨x%d,x%q,y%q,Nat.pos_of_ne_zero (mt Nat.dvd_iff_mod_eq_zero.mpr hx),
    Nat.mod_lt _ (Nat.pos_of_dvd_of_pos h.mult h.pos),
    Nat.mod_mod_of_dvd _ h.mult,(Nat.mod_mod_of_dvd _ h.mult).trans hm,by omega,by omega,he⟩

theorem hidden_wrap {c : Word} {d k x : Nat} (hd : 2*k+d ≤ c.length+1) (hk : d ∣ k)
    (hx : ¬d ∣ x) (hl : x < c.length+1) (hne : cyclicDelta c k x ≠ 0)
    (hn : ¬ ∃ v a b, Variation c d k v a b) :
    let y := (x+k)%(c.length+1)
    y+(c.length+1-k) = x ∧ delta c (c.length+1-k) y = -cyclicDelta c k x := by
  have hd0 : 0 < d := by
    by_cases h0 : d = 0
    · have : k = 0 := Nat.eq_zero_of_zero_dvd (h0 ▸ hk)
      simp [cyclicDelta,this,Nat.mod_eq_of_lt hl] at hne
    · omega
  have hw : c.length+1 ≤ x+k := by
    apply Nat.le_of_not_gt
    intro h
    have hp : 0 < x%d := Nat.pos_of_ne_zero (mt Nat.dvd_iff_mod_eq_zero.mpr hx)
    have hb := Nat.mod_lt x hd0
    have hy : delta c k (x%d) = delta c k x :=
      Classical.byContradiction (fun he => hn ⟨x%d,x%d,x,hp,hb,Nat.mod_mod _ _,rfl,
        by omega,by omega,he⟩)
    have hmod : (x%d+k)%d = x%d := by
      rw [Nat.add_mod,Nat.mod_mod,Nat.mod_eq_zero_of_dvd hk,Nat.add_zero,Nat.mod_mod]
    have hz : delta c k (x%d+k) = delta c k x :=
      Classical.byContradiction (fun he => hn ⟨x%d,x%d+k,x,hp,hb,hmod,rfl,
        by omega,by omega,he⟩)
    unfold cyclicDelta at hne
    rw [Nat.mod_eq_of_lt h] at hne
    unfold delta at hy hz
    have := bit_bool c (x%d)
    have := bit_bool c (x%d+k+k)
    omega
  have he : (x+k)%(c.length+1) + (c.length+1-k) = x := by
    rw [Nat.mod_eq_sub_mod hw,Nat.mod_eq_of_lt (by omega)]
    omega
  exact ⟨he,by unfold delta cyclicDelta;rw [he];omega⟩

theorem one_varies {c : Word} {d k : Nat} (hd : d ∣ c.length+1)
    (hk : d ∣ k) (hb : 2*k < c.length+1) (hn : ¬Stable c d k) :
    (∃ v a b, Variation c d k v a b) ∨ (∃ v a b, Variation c d (c.length+1-k) v a b) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro h
  have hd' : d ∣ c.length+1-2*k := Nat.dvd_sub hd (by rw [Nat.two_mul]; exact Nat.dvd_add hk hk)
  have hm := Nat.le_of_dvd (show 0 < c.length+1-2*k by omega) hd'
  obtain ⟨x,y,hx,hl,hy,he,hne,hny,ht⟩ := cyclic_variation hd hk hn
  have hy' : ¬d ∣ y := by rwa [Nat.dvd_iff_mod_eq_zero,he,← Nat.dvd_iff_mod_eq_zero]
  obtain ⟨hx1,hx2⟩ := hidden_wrap (by omega) hk hx hl hne h
  obtain ⟨hy1,hy2⟩ := hidden_wrap (by omega) hk hy' hy hny h
  exact ⟨x%d,(x+k)%(c.length+1),(y+k)%(c.length+1),
    Nat.pos_of_ne_zero (mt Nat.dvd_iff_mod_eq_zero.mpr hx),
    Nat.mod_lt _ (Nat.pos_of_dvd_of_pos hd (by omega)),
    shift_mod hd hk x,(shift_mod hd hk y).trans he,by omega,by omega,by omega⟩

def Reach (c f : Word) (d i n : Nat) : Prop :=
  ∃ a, GridPath d (c.length+1) i a ∧ a.length = n ∧ travels c f 0 a

def Shown (c f : Word) (d r : Nat) : Prop :=
  ∃ i, Reach c f d i r ∧ ∃ v a b, Variation c d i v a b

theorem travels_append (c f : Word) (i : Nat) (m : List Nat) (b : Nat) :
    travels c f i (m++[b]) ↔ travels c f i m ∧ bit c b ≠ bit f (i+m.sum+b) := by
  induction m generalizing i with
  | nil => simp [travels]
  | cons a m ih => simp only [List.cons_append,travels,ih,List.sum_cons,Nat.add_assoc,and_assoc]

theorem split_last {m : List Nat} (hm : 0 < m.length) : ∃ a b, m = a++[b] := by
  induction m with
  | nil => simp at hm
  | cons a m ih =>
    by_cases he : m = []
    · exact ⟨[],a,by simp [he]⟩
    · obtain ⟨u,v,hu⟩ := ih (List.length_pos_iff.mpr he)
      exact ⟨a::u,v,by rw [hu];rfl⟩

section Reachable
variable {c f : Word} {d q i n r : Nat}

theorem Reach.bound (h : Reach c f d i n) : i < c.length+1 ∧ d ∣ i := by
  obtain ⟨a,ha,_,_⟩ := h
  exact ⟨ha.1,grid_dvd ha⟩

theorem Reach.zero : Reach c f d 0 0 := by
  exact ⟨[],⟨by omega,rfl,by simp⟩,rfl,by simp [travels]⟩

theorem Reach.one {i : Nat} (h : Reach c f d i 1) : 0 < i ∧ bit c i ≠ bit f i := by
  obtain ⟨a,ha,hl,ht⟩ := h
  obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp hl
  have he := ha.2.1
  simp [hx] at he
  subst x
  have hb := (ha.2.2 i (by simp [hx])).1
  exact ⟨hb,by simpa [hx,travels] using ht⟩

theorem Reach.extend (h : Reach c f d i n) {b : Nat} (hb : 0 < b)
    (hd : d ∣ b) (hl : i+b < c.length+1) (he : bit c b ≠ bit f (i+b)) :
    Reach c f d (i+b) (n+1) := by
  obtain ⟨m,hm,hlen,ht⟩ := h
  refine ⟨m++[b],⟨hl,by simp [hm.2.1],?_⟩,by simp [hlen],?_⟩
  · intro a ha
    simp only [List.mem_append,List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact hm.2.2 _ ha
    · exact ⟨hb,hd⟩
  · rw [travels_append,Nat.zero_add,hm.2.1]
    exact ⟨ht,he⟩

theorem Reach.last (h : Reach c f d i n) (hn : 0 < n) :
    ∃ j b, Reach c f d j (n-1) ∧ i = j+b ∧ 0 < b ∧ d ∣ b ∧ bit c b ≠ bit f (j+b) := by
  obtain ⟨m,hm,hl,ht⟩ := h
  obtain ⟨a,b,ha⟩ := split_last (m:=m) (by omega)
  subst m
  have hb := hm.2.2 b (by simp)
  have he := hm.2.1
  have hi := hm.1
  simp only [List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero] at he
  simp only [travels_append,Nat.zero_add] at ht
  simp only [List.length_append,List.length_cons,List.length_nil] at hl
  exact ⟨a.sum,b,⟨a,⟨by omega,rfl,fun z hz => hm.2.2 z (List.mem_append_left _ hz)⟩,
    by omega,ht.1⟩,he.symm,hb.1,hb.2,ht.2⟩

theorem Reach.nonempty (h : Reach c f d i n) (hi : 0 < i) : 0 < n := by
  obtain ⟨m,hm,hl,_⟩ := h
  have he := hm.2.1
  cases m with
  | nil => simp at he;omega
  | cons => simp at hl;omega

theorem Reach.minimum (h : Reach c f d i n) (hcol : ColumnPeriod c d q)
    (hr : Shortest c f d r) (hi : ¬q ∣ i) : r ≤ n := by
  have hne : ¬ Stable c d i := fun hs => hi ((hcol.test _ h.bound.2).mp hs)
  obtain ⟨m,hm,hl,ht⟩ := h
  rw [← hl]
  have he := hm.2.1
  subst i
  exact hr.1 m ⟨hm,ht,hne⟩

theorem Reach.hidden (h : Reach c f d i n) (hcol : ColumnPeriod c d q)
    (hr : Shortest c f d r) (hh : ¬ Shown c f d r) (hn : n ≤ r) (hi : ¬q ∣ i) :
    c.length+1 < i+q := by
  have he := Nat.le_antisymm hn (h.minimum hcol hr hi)
  subst n
  apply Nat.lt_of_not_ge
  exact fun hb => hh ⟨i,h,hcol.varies h.bound.2 hi hb⟩

theorem Reach.seen (h : Reach c f d i n) (hcol : ColumnPeriod c d q)
    (hr : Shortest c f d r) (hn : n < r) : q ∣ i :=
  Classical.byContradiction (fun hi => Nat.not_le_of_lt hn (h.minimum hcol hr hi))

theorem Shortest.reaches (hr : Shortest c f d r) (hcol : ColumnPeriod c d q) :
    ∃ i, Reach c f d i r ∧ ¬q ∣ i := by
  obtain ⟨l,⟨hg,ht,hn⟩,hl⟩ := hr.2
  exact ⟨l.sum,⟨l,hg,hl,ht⟩,fun h => hn ((hcol.test _ (grid_dvd hg)).mpr h)⟩

theorem Reach.single (hi : 0 < i) (hd : d ∣ i) (hl : i < c.length+1)
    (he : bit c i ≠ bit f i) : Reach c f d i 1 := by
  simpa using (Reach.zero (c:=c) (f:=f) (d:=d)).extend hi hd (by omega) (by simpa using he)

theorem Reach.opposite (h : Reach c f d i 1) (hs : c.length = f.length)
    (hq : EqualQuadratic c f) (hd : d ∣ c.length+1) :
    Reach c f d (c.length+1-i) 1 ∧ i ≠ c.length+1-i := by
  obtain ⟨hi,he⟩ := h.one
  have ht := (hq.odd hs hi (Nat.le_of_lt_succ h.bound.1)).1
  have := h.bound.1
  have he' : diffA c f i ≠ 0 := by unfold diffA;omega
  refine ⟨Reach.single (by omega) (Nat.dvd_sub hd h.bound.2) (by omega) ?_,?_⟩
  · unfold diffA at ht;omega
  · intro e;rw [← e] at ht;omega

theorem small_one (h : Reach c f d i 1) (hs : c.length = f.length)
    (hq : EqualQuadratic c f) (hd : d ∣ c.length+1) (hn : ¬Stable c d i)
    (hl : 2*i < c.length+1) : Shown c f d 1 := by
  rcases one_varies hd h.bound.2 hl hn with he | he
  · exact ⟨i,h,he⟩
  · exact ⟨_,(h.opposite hs hq hd).1,he⟩

theorem visible_one (h : Reach c f d i 1) (hs : c.length = f.length)
    (hq : EqualQuadratic c f) (hcol : ColumnPeriod c d q) (hn : ¬q ∣ i) :
    Shown c f d 1 := by
  have hd := Nat.dvd_trans hcol.mult hcol.weight
  have := h.bound.1
  obtain ⟨ho,he⟩ := h.opposite hs hq hd
  by_cases hl : 2*i < c.length+1
  · exact small_one h hs hq hd (fun e => hn ((hcol.test _ h.bound.2).mp e)) hl
  · refine small_one ho hs hq hd ?_ (by omega)
    intro e
    have h' := Nat.dvd_sub hcol.weight ((hcol.test _ ho.bound.2).mp e)
    rw [show c.length+1-(c.length+1-i) = i by omega] at h'
    contradiction
end Reachable


/-- Preservation on all nonmultiples of q in the part before the wrap. -/
def Preserve (c : Word) (q i : Nat) : Prop :=
  ∀ b, ¬q ∣ b → i+b < c.length+1 → bit c b = bit c (i+b)

section MultipleSteps
variable {c f : Word} {p d q r i n : Nat} {γ : Fin (c.length+1) → Int}
    (hp : Profile (fieldA c f) (fieldB c f) p d γ) (hs : c.length = f.length)
    (hq : EqualQuadratic c f) (hcol : ColumnPeriod c d q)
    (hr : Shortest c f d r) (hh : ¬ Shown c f d r) (hr' : 1 < r)

theorem support_one {x : Fin (c.length+1)}
    (h : Profile (fieldA c f) (fieldB c f) p d γ) (hx : fieldA c f x ≠ 0) :
    Reach c f d x.val 1 := by
  have he : bit c x.val ≠ bit f x.val := by unfold fieldA diffA at hx; omega
  have h0 : 0 < x.val := by
    apply Nat.pos_of_ne_zero
    intro ha
    rw [show x = 0 from Fin.ext ha, (field_zero c f).1] at hx
    contradiction
  exact Reach.single h0 (Nat.dvd_trans h.d_div (h.support x hx)) x.isLt he

include hp hcol hr hr'

theorem divides_support : q ∣ p :=
  hp.gcd _ hcol.weight (fun _ hx => (support_one hp hx).seen hcol hr hr')

include hs hq

theorem grid_mirror {b : Nat} (hb : d ∣ b) (hbq : ¬ q ∣ b) (hl : b < c.length+1) :
    bit c b = bit f b ∧ bit c b = bit c (c.length+1-b) := by
  have hnp : ¬ p ∣ b := fun h => hbq (Nat.dvd_trans (divides_support hp hcol hr hr') h)
  have ho := off_grid hp hs hq ⟨b,hl⟩ hnp
  have h0 := (hp.periods _).mpr hb 0
  rw [FinAbel.comm 0,FinAbel.zero,hp.odd.zero,
    show res (c.length+1) b = ⟨b,hl⟩ from Fin.ext (Nat.mod_eq_of_lt hl)] at h0
  change bit c b = bit f b ∧ γ ⟨b,hl⟩ = bit c b - bit c (c.length+1-b) at ho
  omega

include hh

theorem before_last (h : Reach c f d i n) (hn : n < r)
    {b : Nat} (hb : d ∣ b) (hbq : ¬q ∣ b) (hl : i+b < c.length+1)
    (hne : bit c b ≠ bit f (i+b)) : i+q = c.length+1 := by
  have hi := h.seen hcol hr hn
  have hq0 := hcol.pos
  have hqN := hcol.weight
  have hd := Nat.dvd_trans hcol.mult hqN
  have hdi := h.bound.2
  have hbo := off_pos hbq
  have hx : ¬q ∣ i+b := fun e => hbq ((Nat.dvd_add_iff_right hi).mpr e)
  have hy : ¬q ∣ c.length+1-b := by
    intro e
    have he := Nat.dvd_sub hqN e
    rw [show c.length+1-(c.length+1-b) = b by omega] at he
    contradiction
  have h0 := grid_mirror hp hs hq hcol hr hr' hb hbq (by omega)
  have h1 := grid_mirror hp hs hq hcol hr hr' (Nat.dvd_add hdi hb) hx hl
  have h2 := grid_mirror hp hs hq hcol hr hr' (Nat.dvd_sub hd hb) hy (by omega)
  let z := c.length+1-(i+b)
  have hz : i+z = c.length+1-b := by omega
  have hne' : bit c z ≠ bit f (i+z) := by
    rw [hz]
    rw [show c.length+1-(i+b) = z from rfl] at h1
    omega
  have h3 := h.extend hbo hb hl hne
  have h4 := h.extend (show 0 < z by omega) (Nat.dvd_sub hd (Nat.dvd_add hdi hb)) (by omega) hne'
  rw [hz] at h4
  have := h3.hidden hcol hr hh (by omega) hx
  have := h4.hidden hcol hr hh (by omega) hy
  have ht := Nat.dvd_sub hqN hi
  have := Nat.le_of_dvd (show 0 < c.length+1-i by omega) ht
  by_cases he : i+q = c.length+1
  · exact he
  · have := Nat.le_of_dvd (show 0 < c.length+1-i-q by omega)
      (Nat.dvd_sub ht (Nat.dvd_refl _))
    omega

theorem preserves (h : Reach c f d i n) (hn : n < r) (hi : i+q < c.length+1) :
    Preserve c q i := by
  intro b hb hl
  have hhq := h.seen hcol hr hn
  by_cases hdb : d ∣ b
  · have hx : ¬q ∣ i+b := fun e => hb ((Nat.dvd_add_iff_right hhq).mpr e)
    have he := grid_mirror hp hs hq hcol hr hr' (Nat.dvd_add h.bound.2 hdb) hx hl
    rw [he.1]
    exact Classical.byContradiction (fun e =>
      (Nat.ne_of_lt hi) (before_last hp hs hq hcol hr hh hr' h hn hdb hb hl e))
  · have he := (hcol.test _ h.bound.2).mpr hhq _ (off_pos hdb) (by omega) hdb
    rw [Nat.add_comm b,Nat.mod_eq_of_lt hl] at he
    exact he.symm
end MultipleSteps

theorem Preserve.multiple {c : Word} {q : Nat} (h : Preserve c q q)
    {u : Nat} (hu : q ∣ u) : Preserve c q u := by
  obtain ⟨j,rfl⟩ := hu
  induction j with
  | zero => intro b _ _;simp
  | succ j ih =>
    intro b hb hl
    rw [Nat.mul_succ,Nat.add_right_comm,Nat.add_comm _ q] at hl ⊢
    have hh : ¬q ∣ q*j+b := fun he => hb ((Nat.dvd_add_iff_right (Nat.dvd_mul_right q j)).mpr he)
    exact (ih b hb (by omega)).trans (h _ hh hl)

theorem Preserve.dual {c : Word} {q i : Nat} (hq : q ∣ c.length+1) (hi : q ∣ i)
    (hl : i < c.length+1) (h : Preserve c q i) (h' : Preserve c q (c.length+1-i)) :
    Period (marked c q) (res _ i) := by
  apply (marked_period hq).mpr
  refine ⟨hi,?_⟩
  intro b _ hb hbq
  by_cases ht : b+i < c.length+1
  · rw [Nat.mod_eq_of_lt ht,Nat.add_comm];exact (h _ hbq (by omega)).symm
  · have hx : ¬q ∣ (b+i)%(c.length+1) := by
      rwa [Nat.dvd_iff_mod_eq_zero,shift_mod hq hi,← Nat.dvd_iff_mod_eq_zero]
    have he : c.length+1-i+(b+i)%(c.length+1) = b := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)];omega
    have hh := h' _ hx (by omega)
    rwa [he] at hh

section Hidden
variable {c f : Word} {p d q r : Nat} {γ : Fin (c.length+1) → Int}
    (hp : Profile (fieldA c f) (fieldB c f) p d γ) (hs : c.length = f.length)
    (hq : EqualQuadratic c f) (hcol : ColumnPeriod c d q)
    (hr : Shortest c f d r) (hh : ¬ Shown c f d r) (hr' : 1 < r)
include hp hs hq hcol hr hh hr'

theorem one_preserves {i : Nat} (h : Reach c f d i 1) : Preserve c q i := by
  have hqN := hcol.weight
  have hi := h.seen hcol hr hr'
  obtain ⟨ho,he⟩ := h.opposite hs hq (Nat.dvd_trans hcol.mult hqN)
  have := h.bound.1
  have := Nat.le_of_dvd h.one.1 hi
  have := Nat.le_of_dvd ho.one.1 (ho.seen hcol hr hr')
  by_cases hl : i+q < c.length+1
  · exact preserves hp hs hq hcol hr hh hr' h hr' hl
  · have hq' : c.length+1-i = q := by omega
    rw [hq'] at ho
    exact (preserves hp hs hq hcol hr hh hr' ho hr' (by omega)).multiple hi

theorem support_preserves {u : Nat} (hu : p ∣ u) : Preserve c q u := by
  obtain ⟨g,_,hg,ht⟩ := cyclic_generator (period_group (marked c q))
  have he : g ∣ p := by
    apply hp.gcd _ hg
    intro x hx
    have hm := support_one hp hx
    have ho := (hm.opposite hs hq (Nat.dvd_trans hcol.mult hcol.weight)).1
    exact (ht _).mp (Preserve.dual hcol.weight (hm.seen hcol hr hr') x.isLt
      (one_preserves hp hs hq hcol hr hh hr' hm) (one_preserves hp hs hq hcol hr hh hr' ho))
  have hper := (marked_period hcol.weight).mp ((ht _).mpr (Nat.dvd_trans he hu))
  intro b hb hl
  have hbit := hper.2 b (off_pos hb) (by omega) hb
  rw [Nat.add_comm b,Nat.mod_eq_of_lt hl] at hbit
  exact hbit.symm
end Hidden

/-- Adding t+q and subtracting t preserves the restricted column.
Iteration includes the last addition of t without going beyond the endpoint. -/
theorem Preserve.walk {c : Word} {q t u : Nat} (h : Preserve c q t)
    (h' : Preserve c q (t+q)) (hu : q ∣ u) : Preserve c q (t+u) := by
  obtain ⟨j,rfl⟩ := hu
  induction j with
  | zero => simpa using h
  | succ j ih =>
    intro b hb hl
    rw [Nat.mul_succ] at hl ⊢
    have hh : ¬q ∣ q*j+b := fun he => hb ((Nat.dvd_add_iff_right (Nat.dvd_mul_right q j)).mpr he)
    have h1 := ih b hb (by omega)
    have h2 := h _ hh (by omega)
    have h3 := h' _ hh (by omega)
    rw [show t+(q*j+b) = t+q*j+b by omega] at h2
    rw [show t+q+(q*j+b) = t+(q*j+q)+b by omega] at h3
    exact h1.trans (h2.symm.trans h3)

section FinalStep
variable {c f : Word} {p d q r : Nat} {γ : Fin (c.length+1) → Int}
    (hp : Profile (fieldA c f) (fieldB c f) p d γ) (hs : c.length = f.length)
    (hq : EqualQuadratic c f) (hcol : ColumnPeriod c d q)
    (hr : Shortest c f d r) (hh : ¬ Shown c f d r) (hr' : 1 < r)

include hp hs hq

omit hq in
theorem opposite_grid {x : Nat} (hd : d ∣ x) (hx : ¬p ∣ x) (hl : x < c.length+1) :
    bit c x = bit f (c.length+1-x) := by
  have h0 := (hp.periods _).mpr hd 0
  rw [FinAbel.comm 0,FinAbel.zero,hp.odd.zero,
    show res (c.length+1) x = ⟨x,hl⟩ from Fin.ext (Nat.mod_eq_of_lt hl)] at h0
  have he := (hp.off ⟨x,hl⟩ hx).2
  change γ ⟨x,hl⟩ = bit c x - bit f.reverse x at he
  have ht := bit_reverse f x (off_pos hx) (by omega)
  rw [← hs] at ht
  omega

include hcol hr hh hr'

theorem final_preserves {i n : Nat} (h : Reach c f d i n) (hn : n < r)
    (he : i+q = c.length+1) : Preserve c q i := by
  have hqN := hcol.weight
  have hd := Nat.dvd_trans hcol.mult hqN
  have hi := h.seen hcol hr hn
  have hlt := h.bound.1
  by_cases hip : p ∣ i
  · exact support_preserves hp hs hq hcol hr hh hr' hip
  · have hnp : ¬ p ∣ q := by
      intro h1
      apply hip
      rw [show i = c.length+1-q by omega]
      exact Nat.dvd_sub hp.p_div h1
    have hm := h.nonempty (off_pos hip)
    obtain ⟨t,u,ht,htu,hu,hdu,hne⟩ := h.last hm
    have hqt := ht.seen hcol hr (by omega)
    have hqu := (Nat.dvd_add_iff_right hqt).mpr (htu ▸ hi)
    have hpres := preserves hp hs hq hcol hr hh hr' ht (by omega) (by omega)
    by_cases hup : p ∣ u
    · have hu' := support_preserves hp hs hq hcol hr hh hr' hup
      intro b hb hl
      have hb' : ¬q ∣ t+b := fun h1 => hb ((Nat.dvd_add_iff_right hqt).mpr h1)
      rw [show i+b = u+(t+b) by omega]
      exact (hpres _ hb (by omega)).trans (hu' _ hb' (by omega))
    · have h1 := opposite_grid hp hs hcol.mult hnp (by have := off_pos hip;omega)
      have h2 := opposite_grid hp hs hdu hup (by omega)
      rw [show c.length+1-q = t+u by omega] at h1
      rw [show c.length+1-u = t+q by omega] at h2
      have h3 := Nat.le_of_dvd hu hqu
      have h4 : q < u := by
        apply Nat.lt_of_le_of_ne h3
        intro e
        rw [e] at h1
        exact hne h1
      have hne' : bit c q ≠ bit f (t+q) := by omega
      have hnext := ht.extend hcol.pos hcol.mult (by omega) hne'
      have hpres' := preserves hp hs hq hcol hr hh hr' hnext (by omega) (by omega)
      rw [htu]
      exact hpres.walk hpres' hqu

theorem hidden_impossible : False := by
  obtain ⟨k,hk,hne⟩ := hr.reaches hcol
  obtain ⟨i,b,hi,he,hb,hdb,hbit⟩ := hk.last (by omega)
  have hkn := hk.bound.1
  have hqi := hi.seen hcol hr (by omega)
  have hbq : ¬q ∣ b := fun e => hne (he.symm ▸ Nat.dvd_add hqi e)
  have htop := before_last hp hs hq hcol hr hh hr' hi (by omega) hdb hbq (by omega) hbit
  have ht := final_preserves hp hs hq hcol hr hh hr' hi (by omega) htop
  have h1 := ht b hbq (by omega)
  have h2 := (grid_mirror hp hs hq hcol hr hr' hk.bound.2 hne hkn).1
  rw [he] at h2
  exact hbit (h1.trans h2)
end FinalStep

theorem visibility {c f : Word} {p d : Nat} {γ : Fin (c.length+1) → Int}
    (hp : Profile (fieldA c f) (fieldB c f) p d γ) (hs : c.length = f.length)
    (hq : EqualQuadratic c f) : Visible c f d := by
  intro r hmin hex
  have hr : Shortest c f d r := ⟨hmin,hex⟩
  obtain ⟨q,hcol⟩ := least_column (c:=c) (Nat.dvd_trans hp.d_div hp.p_div)
  obtain ⟨k,hk,hne⟩ := hr.reaches hcol
  have ht := hk.nonempty (off_pos hne)
  have hshown : Shown c f d r := by
    by_cases h1 : r = 1
    · subst r; exact visible_one hk hs hq hcol hne
    · exact Classical.byContradiction (fun hh => hidden_impossible hp hs hq hcol hr hh (by omega))
  obtain ⟨i,hi,v,a,b,hv⟩ := hshown
  obtain ⟨m,hm,hl,hn⟩ := (path_degree c f d i r).mpr hi
  have he := hm.2.1
  subst i
  exact ⟨m,v,a,b,hm,hl,hn,hv⟩

/-- Proposition 4.4 in full, including unreachable vertices. -/
theorem off_grid_classification {c f : Word} {u v : List Nat} {σ : Int} {p d : Nat}
    {γ : Fin (c.length+1) → Int} (h : Candidate c f u v σ)
    (hp : Profile (fieldA c f) (fieldB c f) p d γ) :
    (∀ a, Term c u v a → offCount d a ≤ 3) ∧
    ((∃ a, Term c u v a ∧ offCount d a = 3) ↔
      ∃ r, Shortest c f d r ∧ u.length = r+3) ∧
    ((¬ ∃ a, Term c u v a ∧ offCount d a = 3) → ∀ a, Term c u v a → offCount d a = 0) :=
  off_grid_alternatives h hp (visibility hp h.same h.quadratic_eq)

end Tom41.Paths
