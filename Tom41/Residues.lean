import Tom41.Paths

namespace Tom41.Paths
open Tom41.Cut Tom41.Descent Tom41.Sumset

/-! ## Reflection of triples (Lemma 4.5)

It is enough to assume equality of the sums of the nonzero residues,
which follows in particular from equality of their multisets.
-/
def Uniform (c : Word) (u v : List Nat) (d : Nat) : Prop :=
  ∀ x y, Term c u v x → Term c u v y → offCount d x = 3 → offCount d y = 3 →
    (x.map (·%d)).sum = (y.map (·%d)).sum

theorem opposite_sums {a b e x y z d : Nat} (hd : 0 < d)
    (ha : ¬d ∣ a) (hb : ¬d ∣ b) (he : ¬d ∣ e)
    (h : d ∣ a+b+e) (hx : d ∣ a+x) (hy : d ∣ b+y) (hz : d ∣ e+z) :
    a%d+b%d+e%d ≠ x%d+y%d+z%d := by
  have hs : d ∣ a%d+b%d+e%d := by
    have h0 := Nat.dvd_add (Nat.dvd_add (Nat.dvd_mul_right d (a/d))
      (Nat.dvd_mul_right d (b/d))) (Nat.dvd_mul_right d (e/d))
    apply (Nat.dvd_add_iff_left h0).mpr
    rw [show a%d+b%d+e%d + (d*(a/d)+d*(b/d)+d*(e/d)) = a+b+e by
      have := Nat.mod_add_div a d
      have := Nat.mod_add_div b d
      have := Nat.mod_add_div e d
      omega]
    exact h
  have opp : ∀ i j, ¬d ∣ i → d ∣ i+j → j%d = d-i%d := by
    intro i j hi hij
    have hh := reflected_mod (N:=i+j) (k:=0) (a:=i) (v:=i%d) hij (Nat.dvd_zero _)
    have hu : 0 < i%d := Nat.pos_of_ne_zero (mt Nat.dvd_iff_mod_eq_zero.mpr hi)
    have hj : ¬ d ∣ j := fun h => hi ((Nat.dvd_add_iff_left h).mpr hij)
    have := off_pos hj
    simpa using hh hu (Nat.mod_lt _ hd) rfl (by omega)
  rw [opp _ _ ha hx,opp _ _ hb hy,opp _ _ he hz]
  have := Nat.mod_lt a hd
  have := Nat.mod_lt b hd
  have := Nat.mod_lt e hd
  intro h0
  have := Nat.le_of_dvd (show 0 < a%d+b%d+e%d-d by omega) (Nat.dvd_sub hs (Nat.dvd_refl _))
  omega

theorem triple_data {c : Word} {d k r a b e : Nat} {m : List Nat}
    (hm : GridPath d (c.length+1) k m) (hl : m.length = r)
    (ha : ¬d ∣ a) (hb : ¬d ∣ b) (he : ¬d ∣ e) (hw : k+a+b+e = c.length+1) :
    Valid (a::b::e::m) ∧ c.length+1 = (a::b::e::m).sum ∧
      (a::b::e::m).length = r+3 ∧ offCount d (a::b::e::m) = 3 := by
  refine ⟨⟨by simp,?_⟩,by simp only [List.sum_cons,hm.2.1];omega,by simp [hl],?_⟩
  · intro n hn
    simp only [List.mem_cons] at hn
    rcases hn with rfl | rfl | rfl | hn
    · exact off_pos ha
    · exact off_pos hb
    · exact off_pos he
    · exact (hm.2.2 n hn).1
  · have hg : m.filter (fun x => decide (d ∣ x)) = m := List.filter_eq_self.mpr
      (fun x hx => decide_eq_true (hm.2.2 x hx).2)
    simp [offCount,gridCount,ha,hb,he,hg];omega

theorem opposite_completion {S a b e y z d : Nat} (h : d ∣ S) (hw : a+b+e = S)
    (hy : d ∣ b+y) (hz : d ∣ e+z) (hl : y+z < S) :
    d ∣ a+(S-y-z) := by
  have ht := Nat.dvd_add h h
  apply (Nat.dvd_add_iff_left (Nat.dvd_add hy hz)).mpr
  rwa [show a+(S-y-z)+(b+y+(e+z)) = S+S by omega]

theorem opposite_small {d b : Nat} (hd : 0 < d) : d ∣ b + (d-b%d) := by
  have := Nat.mod_lt b hd
  rw [show b+(d-b%d) = d*(b/d)+d by have := Nat.mod_add_div b d;omega]
  exact Nat.dvd_add (Nat.dvd_mul_right _ _) (Nat.dvd_refl _)
section UniformCase
variable {c f : Word} {u v : List Nat} {σ : Int} {p d r k : Nat}
    {γ : Fin (c.length+1) → Int} (h : Candidate c f u v σ)
    (hp : Profile (fieldA c f) (fieldB c f) p d γ)
    (H : Uniform c u v d) (hr : Shortest c f d r) (hD : u.length = r+3)
    {m : List Nat} (hm : GridPath d (c.length+1) k m) (hl : m.length = r)

include h hD
theorem term_of_newCoeff {a : List Nat} (ha : Valid a) (hw : c.length+1 = a.sum)
    (hlen : a.length = r+3) (he : newCoeff c f a ≠ 0) : Term c u v a := by
  have ht := hlen.trans hD.symm
  refine ⟨ha,hw,ht,?_⟩
  intro hx
  rw [newCoeff_leading h ha hw ht,hx,Int.mul_zero] at he
  contradiction

include hp H hr hm hl

theorem opposite_zero {a b e : Nat} (ha : ¬d ∣ a) (hb : ¬d ∣ b) (he : ¬d ∣ e)
    (hw : k+a+b+e = c.length+1) (hc : newCoeff c f (a::b::e::m) ≠ 0)
    (hag : γ (res _ a) ≠ 0) {y z : Nat}
    (hy : d ∣ b+y) (hz : d ∣ e+z) (hyz : k+y+z < c.length+1) :
    delta c k y * (γ (res _ e) + γ (res _ a)) +
    delta c k z * (γ (res _ a) + γ (res _ b)) = 0 := by
  have hk := grid_dvd hm
  have hdN := Nat.dvd_trans hp.d_div hp.p_div
  have hd : d ∣ a+b+e := (Nat.dvd_add_iff_right hk).mpr
    (by rw [show k+(a+b+e) = c.length+1 by omega];exact hdN)
  let x := (a+b+e)-y-z
  have hx : d ∣ a+x := opposite_completion hd rfl hy hz (by omega)
  have hxo : ¬d ∣ x := fun e => ha ((Nat.dvd_add_iff_left e).mpr hx)
  have hyo : ¬d ∣ y := fun e => hb ((Nat.dvd_add_iff_left e).mpr hy)
  have hzo : ¬d ∣ z := fun e => he ((Nat.dvd_add_iff_left e).mpr hz)
  have hs : k+x+y+z = c.length+1 := by omega
  have hz0 : newCoeff c f (x::y::z::m) = 0 := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨hv,hw',hl',ho⟩ := triple_data hm hl ha hb he hw
    obtain ⟨hv2,hw2,hl2,ho2⟩ := triple_data hm hl hxo hyo hzo hs
    have ht := H _ _ (term_of_newCoeff h hD hv hw' hl' hc) (term_of_newCoeff h hD hv2 hw2 hl2 hn) ho ho2
    have hne := opposite_sums (by have := hp.d_bound;omega) ha hb he hd hx hy hz
    simp only [List.map_cons,List.sum_cons] at ht
    omega
  have hn : -pathCoeff c f m ≠ 0 := by
    intro hm0
    rw [three_labelled hp h.same h.quadratic_eq hr.1 hm hl ha hb he hw,hm0,Int.zero_mul] at hc
    contradiction
  have hga := gamma_opp hp (i:=x) (j:=a) (by rwa [Nat.add_comm])
  have hgb := gamma_opp hp (i:=y) (j:=b) (by rwa [Nat.add_comm])
  have hge := gamma_opp hp (i:=z) (j:=e) (by rwa [Nat.add_comm])
  have hax := active_delta_zero hp h.same h.quadratic_eq hk hxo
    (by have := off_pos hyo;omega) (by omega)
  rw [three_labelled hp h.same h.quadratic_eq hr.1 hm hl hxo hyo hzo hs,
    hax,Int.zero_mul,Int.zero_add,hga,hgb,hge] at hz0
  have ht := (Int.mul_eq_zero.mp hz0).resolve_left hn
  rw [← Int.neg_add,← Int.neg_add,Int.mul_neg,Int.mul_neg] at ht
  omega

theorem active_small {a b e : Nat} (ha : ¬d ∣ a) (hb : ¬d ∣ b) (he : ¬d ∣ e)
    (hw : k+a+b+e = c.length+1) (hc : newCoeff c f (a::b::e::m) ≠ 0)
    (hag : γ (res _ a) ≠ 0) : b < d ∨ e < d := by
  apply Classical.byContradiction
  intro hn
  have hd : 0 < d := by have := hp.d_bound;omega
  have hk := grid_dvd hm
  have hy : d ∣ b+(a+e) := (Nat.dvd_add_iff_right hk).mpr
    (by rw [show k+(b+(a+e)) = c.length+1 by omega];exact Nat.dvd_trans hp.d_div hp.p_div)
  have hz : d ∣ e+(a+b) := by rwa [show e+(a+b) = b+(a+e) by omega]
  have hy' := opposite_small (b:=b) hd
  have hz' := opposite_small (b:=e) hd
  have hb0 := Nat.pos_of_ne_zero (mt Nat.dvd_iff_mod_eq_zero.mpr hb)
  have he0 := Nat.pos_of_ne_zero (mt Nat.dvd_iff_mod_eq_zero.mpr he)
  have h0 := off_pos ha
  have h1 := opposite_zero h hp H hr hD hm hl ha hb he hw hc hag hy hz' (by omega)
  have h2 := opposite_zero h hp H hr hD hm hl ha hb he hw hc hag hy' hz (by omega)
  have h3 := opposite_zero h hp H hr hD hm hl ha hb he hw hc hag hy' hz' (by omega)
  have h4 := two_off hp h.same h.quadratic_eq hk hb
    (show ¬d ∣ a+e from fun hx => hb ((Nat.dvd_add_iff_left hx).mpr hy)) (by omega)
  have h5 := two_off hp h.same h.quadratic_eq hk he
    (show ¬d ∣ a+b from fun hx => he ((Nat.dvd_add_iff_left hx).mpr hz)) (by omega)
  rw [show delta c k (a+e) = -delta c k b by omega,Int.neg_mul] at h1
  rw [show delta c k (a+b) = -delta c k e by omega,Int.neg_mul] at h2
  have hda := active_delta_zero hp h.same h.quadratic_eq hk ha (by omega) hag
  rw [three_labelled hp h.same h.quadratic_eq hr.1 hm hl ha hb he hw,
    hda,Int.zero_mul,Int.zero_add,show delta c k b * (γ (res _ e) + γ (res _ a)) +
    delta c k e * (γ (res _ a) + γ (res _ b)) = 0 by omega,Int.mul_zero] at hc
  contradiction

theorem triple_small {a b e : Nat} (ha : ¬d ∣ a) (hb : ¬d ∣ b) (he : ¬d ∣ e)
    (hw : k+a+b+e = c.length+1) (hc : newCoeff c f (a::b::e::m) ≠ 0) :
    a < d ∨ b < d ∨ e < d := by
  by_cases hga : γ (res _ a) = 0
  · by_cases hgb : γ (res _ b) = 0
    · by_cases hge : γ (res _ e) = 0
      · rw [three_labelled hp h.same h.quadratic_eq hr.1 hm hl ha hb he hw,hga,hgb,hge] at hc
        simp at hc
      · have hp' : (a::b::e::m).Perm (e::a::b::m) :=
          (List.Perm.cons a (List.Perm.swap e b m)).trans (List.Perm.swap e a (b::m))
        rw [newCoeff,sym_perm _ hp'] at hc
        have := active_small h hp H hr hD hm hl he ha hb (by omega) hc hge
        omega
    · rw [newCoeff,sym_perm _ (List.Perm.swap b a (e::m))] at hc
      have := active_small h hp H hr hD hm hl hb ha he (by omega) hc hgb
      omega
  · exact Or.inr (active_small h hp H hr hD hm hl ha hb he hw hc hga)
end UniformCase

/-- Lemma 4.5. In a surviving triple, at least one off-grid index is below d. -/
theorem small_index {c f : Word} {u v : List Nat} {σ : Int} {p d : Nat}
    {γ : Fin (c.length+1) → Int} (h : Candidate c f u v σ)
    (hp : Profile (fieldA c f) (fieldB c f) p d γ) (H : Uniform c u v d)
    {l : List Nat} (ht : Term c u v l) (ho : offCount d l = 3) :
    ∃ x ∈ l, ¬d ∣ x ∧ x < d := by
  obtain ⟨r,hr,hD⟩ := (off_grid_classification h hp).2.1.mp ⟨l,ht,ho⟩
  obtain ⟨hv,hw,hl,hn⟩ := ht
  obtain ⟨z,m,hperm,hz,hm,hzo,hmg⟩ := sorted_parts l d
  rw [ho] at hz
  have h3z : ∃ a b e, z = [a,b,e] := by
    match z with
    | [a,b,e] => exact ⟨a,b,e,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at hz
  obtain ⟨a,b,e,hz'⟩ := h3z
  subst z
  have ha := hzo a (by simp)
  have hb := hzo b (by simp)
  have he := hzo e (by simp)
  have hc : newCoeff c f l ≠ 0 := by
    rw [newCoeff_leading h hv hw hl]
    exact Int.mul_ne_zero (by have := h.sign;omega) hn
  rw [newCoeff,sym_perm _ hperm] at hc
  rw [perm_sum hperm] at hw
  have hsum : m.sum+a+b+e = c.length+1 := by simp at hw;omega
  have hpath : GridPath d (c.length+1) m.sum m := by
    refine ⟨by have := off_pos ha;omega,rfl, fun n hmem => ⟨hv.2 _ (hperm.mem_iff.mpr ?_),hmg _ hmem⟩⟩
    exact List.mem_append_right _ hmem
  have hlen : m.length = r := by have := degree_balance d l;omega
  rcases triple_small h hp H hr hD hpath hlen ha hb he hsum hc with h1 | h1 | h1
  · exact ⟨a,hperm.mem_iff.mpr (by simp),ha,h1⟩
  · exact ⟨b,hperm.mem_iff.mpr (by simp),hb,h1⟩
  · exact ⟨e,hperm.mem_iff.mpr (by simp),he,h1⟩

/-- Positive representatives of the nonzero residue multiset. -/
def residues (d : Nat) (l : List Nat) := (l.map (·%d)).filter (· != 0)

theorem residues_sum (d : Nat) (l : List Nat) :
    (residues d l).sum = (l.map (·%d)).sum := by
  unfold residues
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases he : a%d = 0
    · simp [he,ih]
    · simp [he,ih]

/-- The multiset hypothesis used in the statement of Lemma 4.5. -/
def CommonResidues (c : Word) (u v : List Nat) (d : Nat) : Prop :=
  ∀ x y, Term c u v x → Term c u v y → offCount d x = 3 → offCount d y = 3 →
    (residues d x).Perm (residues d y)

theorem CommonResidues.uniform {c : Word} {u v : List Nat} {d : Nat}
    (H : CommonResidues c u v d) : Uniform c u v d := by
  intro x y hx hy h1 h2
  rw [← residues_sum,← residues_sum]
  exact perm_sum (H x y hx hy h1 h2)

theorem small_off_grid_index {c f : Word} {u v : List Nat} {σ : Int} {p d : Nat}
    {γ : Fin (c.length+1) → Int} (h : Candidate c f u v σ)
    (hp : Profile (fieldA c f) (fieldB c f) p d γ) (H : CommonResidues c u v d)
    {l : List Nat} (ht : Term c u v l) (ho : offCount d l = 3) :
    ∃ x ∈ l, ¬d ∣ x ∧ x < d :=
  small_index h hp H.uniform ht ho

/-- The degree in the restricted variables I' used in §5. -/
def largeOffCount (d : Nat) (l : List Nat) :=
  (l.filter (fun x => decide (¬d ∣ x ∧ d ≤ x))).length

theorem large_off_bound {d : Nat} {l : List Nat} :
    largeOffCount d l ≤ offCount d l ∧
    ((∃ x ∈ l, ¬d ∣ x ∧ x < d) → largeOffCount d l < offCount d l) := by
  induction l with
  | nil => simp [largeOffCount,offCount,gridCount]
  | cons a l ih =>
    obtain ⟨h1,h2⟩ := ih
    have he : offCount d (a::l) = if d ∣ a then offCount d l else offCount d l+1 := by
      have hb := degree_balance d l
      have hb' := degree_balance d (a::l)
      by_cases h : d ∣ a
      · simp [gridCount,h] at hb hb' ⊢;omega
      · simp [gridCount,h] at hb hb' ⊢;omega
    rw [he]
    have ht : largeOffCount d (a::l) =
        if ¬ d ∣ a ∧ d ≤ a then largeOffCount d l+1 else largeOffCount d l := by
      unfold largeOffCount
      simp [List.filter_cons]
      split <;> simp_all
    rw [ht]
    constructor
    · split <;> split <;> omega
    · rintro ⟨x,hx,hxo,hxl⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · split <;> omega
      · have := h2 ⟨x,hx,hxo,hxl⟩
        split <;> split <;> omega

theorem restricted_degree {c f : Word} {u v : List Nat} {σ : Int} {p d : Nat}
    {γ : Fin (c.length+1) → Int} (h : Candidate c f u v σ)
    (hp : Profile (fieldA c f) (fieldB c f) p d γ) (H : Uniform c u v d)
    {l : List Nat} (ht : Term c u v l) : largeOffCount d l ≤ 2 := by
  have he := (off_grid_classification h hp).1 _ ht
  obtain ⟨hu,hv⟩ := large_off_bound (l:=l) (d:=d)
  by_cases h3 : offCount d l = 3
  · have := hv (small_index h hp H ht h3)
    omega
  · omega

end Tom41.Paths
