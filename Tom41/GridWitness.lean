import Tom41.Paths

/-!
# Detecting a common residue grid by adjacent permutations

Once every surviving determinant term lies on the grid, only the diagonal
and the adjacent transpositions are needed. In those terms one can
successively peel off a strict minimum or maximum. This proves that the
terms really survive, even with repeated hook lengths.
-/
namespace Tom41.Witness
open Cut Descent Paths Sumset

def Rigid (u v : List Nat) : Prop :=
  ∀ t, t.Perm v → (indices u t).Perm (indices u v) → t = v

theorem member {u v : List Nat} {k : Nat} (h : k ∈ indices u v) :
    ∃ x ∈ u, ∃ y ∈ v, k = x+y+1 := by
  induction u generalizing v with
  | nil => simp [indices] at h
  | cons x u ih =>
    cases v with
    | nil => simp [indices] at h
    | cons y v =>
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨x,by simp,y,by simp,rfl⟩
      obtain ⟨a,ha,b,hb,h⟩ := ih h
      exact ⟨a,by simp [ha],b,by simp [hb],h⟩

theorem peel {x y : Nat} {u v : List Nat} (r : Rigid u v)
    (h : ∀ a ∈ u, ∀ b ∈ y :: v, a+b+1 ≠ x+y+1) :
    Rigid (x::u) (y::v) := by
  intro t ht he
  match t with
  | [] => simp at ht
  | z :: t =>
    have hm : x+y+1 ∈ indices (x::u) (z::t) := he.mem_iff.mpr (by simp [indices])
    rcases List.mem_cons.mp hm with h₀|h₀
    · have e : z = y := by change x+y+1 = x+z+1 at h₀; omega
      subst z
      exact congrArg (List.cons y) (r t ht.cons_inv he.cons_inv)
    · obtain ⟨a,ha,b,hb,eq⟩ := member h₀
      exact False.elim (h a ha b (ht.mem_iff.mp (List.mem_cons_of_mem z hb)) eq.symm)

theorem rigid_diag {u v : List Nat} (hu : u.Pairwise (· < ·)) (hv : v.Pairwise (· < ·))
    (hl : u.length = v.length) : Rigid u v := by
  induction u generalizing v with
  | nil =>
    intro t ht _
    have := ht.length_eq
    simp at hl
    have hv0 := List.length_eq_zero_iff.mp hl.symm; subst v
    simpa using ht
  | cons x u ih =>
    cases v with
    | nil => simp at hl
    | cons y v =>
      obtain ⟨hx,hu⟩ := List.pairwise_cons.mp hu
      obtain ⟨hy,hv⟩ := List.pairwise_cons.mp hv
      apply peel (ih hu hv (Nat.succ.inj hl))
      intro a ha b hb
      have := hx _ ha
      rcases List.mem_cons.mp hb with rfl|hm
      · omega
      have := hy _ hm
      omega

theorem rigid_pair {x x' y y' : Nat} (hx : x < x') (hy : y < y') :
    Rigid [x',x] [y,y'] := by
  intro t ht he
  match t with
  | [] | [_] | _::_::_::_ => have := ht.length_eq; simp at this
  | [a,b] =>
    have h : a = y ∨ a = y' := by simpa using ht.mem_iff.mp (by simp : a ∈ [a,b])
    rcases h with rfl|rfl
    · have := ht.cons_inv
      simp at this
      rw [this]
    · have e := (ht.trans (List.Perm.swap _ _ _)).cons_inv
      simp at e
      subst b
      have h := he.mem_iff.mp (by simp [indices] : x'+a+1 ∈ indices [x',x] [a,y])
      simp [indices] at h
      omega

theorem rigid_cross_rev {x x' y y' : Nat} {u v : List Nat}
    (hu : (u ++ [x',x]).Pairwise (· > ·)) (hv : (v ++ [y',y]).Pairwise (· > ·))
    (hl : u.length = v.length) :
    Rigid (u ++ [x',x]) (v ++ [y,y']) := by
  induction u generalizing v with
  | nil =>
    simp at hl
    have hv0 := List.length_eq_zero_iff.mp hl.symm; subst v
    apply rigid_pair <;> simp_all
  | cons a u ih =>
    cases v with
    | nil => simp at hl
    | cons b v =>
      obtain ⟨ha,hu⟩ := List.pairwise_cons.mp hu
      obtain ⟨hb,hv⟩ := List.pairwise_cons.mp hv
      apply peel (ih hu hv (Nat.succ.inj hl))
      intro k hk j hj
      have := ha _ hk
      rcases List.mem_cons.mp hj with rfl|hm
      · omega
      have := hb j (by simpa [or_comm,or_left_comm,or_assoc] using hm)
      omega

theorem rigid_cross {x x' y y' : Nat} {u v : List Nat}
    (hu : (x::x'::u).Pairwise (· < ·)) (hv : (y::y'::v).Pairwise (· < ·))
    (hl : u.length = v.length) :
    Rigid (x::x'::u) (y'::y::v) := by
  have a := (List.pairwise_reverse (R:=fun a b : Nat => a > b)).mpr hu
  have b := (List.pairwise_reverse (R:=fun a b : Nat => a > b)).mpr hv
  have r : Rigid (x::x'::u).reverse (y'::y::v).reverse := by
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at a b ⊢
    exact rigid_cross_rev a b (by simpa)
  intro t ht he
  have l : (x::x'::u).length = (y'::y::v).length := by simp [hl]
  have k := (List.reverse_perm _).trans (he.trans (List.reverse_perm _).symm)
  unfold indices at k
  rw [List.reverse_zipWith (l.trans ht.length_eq.symm),List.reverse_zipWith l] at k
  exact List.reverse_inj.mp (r t.reverse ((List.reverse_perm _).trans
    (ht.trans (List.reverse_perm _).symm)) k)

structure Hit (v p : List Nat) (s : Int) : Prop where
  ne : s ≠ 0
  occurs : (s,p) ∈ signed v
  sign : ∀ t, (t,p) ∈ signed v → t = s

theorem Hit.cons {v p : List Nat} {s : Int} (h : Hit v p s)
    {y : Nat} (hy : y ∉ v) : Hit (y::v) (y::p) s := by
  refine ⟨h.ne,?_,?_⟩
  · rw [signed]
    exact List.mem_flatMap.mpr ⟨(s,p),h.occurs,List.mem_map.mpr ⟨0,by simp,by simp⟩⟩
  · intro t ht
    rw [signed] at ht
    obtain ⟨⟨r,a⟩,hr,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨i,hi,e⟩ := List.mem_map.mp ht
    cases i with
    | zero =>
      simp at e
      obtain ⟨rfl,rfl⟩ := e
      exact h.sign _ hr
    | succ i =>
      cases a with
      | nil => simp at hi
      | cons z a =>
        have hq := signed_perm hr
        simp at e
        exact False.elim (hy (hq.mem_iff.mp (by simp [e.2.1])))

theorem hit_diag {v : List Nat} (hv : v.Pairwise (· < ·)) : Hit v v 1 := by
  induction v with
  | nil => exact ⟨by decide,by simp [signed],by simp [signed]⟩
  | cons y v ih =>
    obtain ⟨hy,hv⟩ := List.pairwise_cons.mp hv
    exact (ih hv).cons (fun e => Nat.lt_irrefl _ (hy _ e))

theorem hit_cross {y z : Nat} {v : List Nat} (hv : (y::z::v).Pairwise (· < ·)) :
    Hit (y::z::v) (z::y::v) (-1) := by
  obtain ⟨hy,hv⟩ := List.pairwise_cons.mp hv
  have h := hit_diag hv
  refine ⟨by decide,?_,?_⟩
  · rw [signed]
    exact List.mem_flatMap.mpr ⟨(1,z::v),h.occurs,List.mem_map.mpr ⟨1,by simp,by simp⟩⟩
  · intro t ht
    rw [signed] at ht
    obtain ⟨⟨r,a⟩,hr,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨i,hi,e⟩ := List.mem_map.mp ht
    have hz := hy z (by simp)
    have hq := signed_perm hr
    have hn : y ∉ a := fun hm => Nat.lt_irrefl _ (hy _ (hq.mem_iff.mp hm))
    match i,a with
    | 0,_ => simp at e; omega
    | _+1,[] | _+2,[_] => simp at hi <;> omega
    | 1,b::l =>
      simp at e
      obtain ⟨e₁,rfl,rfl⟩ := e
      have := h.sign r hr
      omega
    | _+2,_::c::_ =>
      simp at e
      exact False.elim (hn (by simp [e.2.2.1]))

theorem survives {u v p : List Nat} {s : Int} (h : Hit v p s) (hr : Rigid u p) :
    det u v (indices u p) ≠ 0 := by
  let a := indices u p
  have m : mult a a ≠ 0 := by
    obtain ⟨r,hr'⟩ := signed_identity a
    apply (sum_fixed_sign (F:=fun z : Int × List Nat => if z.2 = a then 1 else 0)
      (s:=1) (by decide) (signed a) (by intro z _;split <;> simp)).mpr
    exact ⟨(r,a),hr',by simp⟩
  let F := fun z : Int × List Nat => z.1 * mult a (indices u z.2)
  have hs := Int.mul_ne_zero h.ne m
  have hf (z : Int × List Nat) (hz : z ∈ signed v) :
      F z = 0 ∨ F z = s * mult a a := by
    by_cases e : mult a (indices u z.2) = 0
    · exact Or.inl (by simp [F,e])
    obtain ⟨w,hw,he⟩ := sum_nonzero e
    have hw' : w.2 = indices u z.2 := by split at he <;> simp_all only [ne_eq,not_true_eq_false]
    have ht : z.2.Perm p := (signed_perm hz).trans (signed_perm h.occurs).symm
    have eq := hr z.2 ht (hw' ▸ signed_perm hw : (indices u z.2).Perm a)
    have ht' : z.1 = s := h.sign z.1 (eq ▸ hz : (z.1,p) ∈ signed v)
    right
    simp [F,ht',eq,a]
  exact (sum_fixed_sign hs (signed v) hf).mpr ⟨(s,p),h.occurs,hs⟩

def Detect (u v : List Nat) (d : Nat) : Prop :=
  ∀ p s, Hit v p s → Rigid u p → ∀ k ∈ indices u p, d ∣ k

theorem Detect.tail {x y d : Nat} {u v : List Nat} (hd : Detect (x::u) (y::v) d)
    (hu : (x::u).Pairwise (· < ·)) (hv : (y::v).Pairwise (· < ·)) : Detect u v d := by
  obtain ⟨hx,_⟩ := List.pairwise_cons.mp hu
  obtain ⟨hy,_⟩ := List.pairwise_cons.mp hv
  intro p s h hr k hk
  have hs := h.cons (fun e => Nat.lt_irrefl _ (hy y e))
  refine hd (y::p) s hs (peel hr ?_) k (List.mem_cons_of_mem _ hk)
  intro a ha b hb
  have := hx _ ha
  rcases List.mem_cons.mp hb with rfl|hm
  · omega
  have := hy _ ((signed_perm h.occurs).mem_iff.mp hm)
  omega

theorem bridge {d x y z t : Nat} (a : d ∣ x+y+1) (b : d ∣ z+y+1)
    (c : d ∣ z+t+1) : d ∣ x+t+1 := by
  have h := Nat.dvd_add a c
  rw [show x+y+1+(z+t+1) = z+y+1+(x+t+1) by omega] at h
  exact (Nat.dvd_add_iff_right b).mpr h

theorem Detect.grid {u v : List Nat} {d : Nat} (h : Detect u v d)
    (hu : u.Pairwise (· < ·)) (hv : v.Pairwise (· < ·))
    (hl : u.length = v.length) : Grid d u v := by
  induction u generalizing v with
  | nil => simp [Grid]
  | cons x u ih =>
    cases v with
    | nil => simp at hl
    | cons y v =>
      have h₀ := h _ _ (hit_diag hv) (rigid_diag hu hv hl)
        (x+y+1) (by simp [indices])
      have ht := ih (h.tail hu hv) (List.pairwise_cons.mp hu).2
        (List.pairwise_cons.mp hv).2 (Nat.succ.inj hl)
      match u,v with
      | [],[] =>
        intro i hi j hj
        simp at hi hj
        rwa [hi,hj]
      | [],_::_ | _::_,[] => simp at hl
      | z::u,t::v =>
        have hm := h _ _ (hit_cross hv) (rigid_cross hu hv (by simpa using hl))
        have ha := hm (x+t+1) (by simp [indices])
        have hb := hm (z+y+1) (by simp [indices])
        have hz := ht z (by simp) t (by simp)
        intro i hi j hj
        rcases List.mem_cons.mp hi with rfl|hi <;> rcases List.mem_cons.mp hj with rfl|hj
        · exact h₀
        · exact bridge ha hz (ht z (by simp) j hj)
        · exact bridge (ht i hi t (by simp)) hz hb
        · exact ht i hi j hj

theorem index_data {u v : List Nat} (hl : u.length = v.length) :
    (indices u v).length = u.length ∧ (indices u v).sum = u.sum + v.sum + u.length ∧
    ∀ x ∈ indices u v, 0 < x := by
  induction u generalizing v with
  | nil => have e := List.length_eq_zero_iff.mp hl.symm; simp [e,indices]
  | cons x u ih =>
    match v with
    | [] => simp at hl
    | y::v =>
      obtain ⟨hl,hs,hp⟩ := ih (Nat.succ.inj hl)
      change ((x+y+1) :: indices u v).length = _ ∧ ((x+y+1) :: indices u v).sum = _ ∧
        ∀ k ∈ (x+y+1) :: indices u v, _
      simp only [List.length_cons,List.sum_cons,hl,hs,true_and]
      refine ⟨by omega,?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl|hm
      · omega
      exact hp k hm

theorem grid_of_terms {c f : Word} {u v : List Nat} {σ : Int} {d : Nat}
    (h : Candidate c f u v σ) (hz : ∀ a, Term c u v a → offCount d a = 0) : Grid d u v := by
  refine Detect.grid ?_ h.arms h.legs h.square
  intro p s hs hr k hk
  have ht : p.Perm v := signed_perm hs.occurs
  obtain ⟨hl,hw,hp⟩ := index_data (h.square.trans ht.length_eq.symm)
  have hn : indices u p ≠ [] := by
    intro e
    simp [e] at hk
  have hw' : c.length+1 = (indices u p).sum := by
    rw [h.weight,(index_data h.square).2.1,hw,perm_sum ht]
  have e := hz _ ⟨⟨hn,hp⟩,hw',hl,survives hs hr⟩
  exact Classical.byContradiction fun hk' =>
    (Nat.ne_of_gt ((offCount_pos_iff d _).mpr ⟨k,hk,hk'⟩)) e

end Tom41.Witness
