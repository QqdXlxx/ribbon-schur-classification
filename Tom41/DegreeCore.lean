import Tom41.Residues
import Tom41.GridWitness

/-!
# The partial-degree argument by matchings

For the degree threshold in §5 it suffices to exhibit a monomial whose
permutation contributions all have the same sign. All indices, including
repeated ones, use the labelled coefficient of `Descent.det`.
-/
namespace Tom41.Degree
open Cut Descent Sumset Paths Witness

abbrev Row := List Nat
abbrev Inc (l : Row) := l.Pairwise (· < ·)

/-- If a monomial has more than one representation they may still have
a common sign. -/
structure Protected (u v p : Row) (s : Int) : Prop where
  ne : s ≠ 0
  occurs : (s,p) ∈ signed v
  common : ∀ r t, (r,t) ∈ signed v → (indices u t).Perm (indices u p) → r = s

theorem Protected.perm {u v p : Row} {s : Int} (h : Protected u v p s) : p.Perm v :=
  signed_perm h.occurs

theorem Protected.survives {u v p : Row} {s : Int} (h : Protected u v p s) :
    det u v (indices u p) ≠ 0 := by
  let a := indices u p
  have m : mult a a ≠ 0 := by
    obtain ⟨r,hr'⟩ := signed_identity a
    apply (sum_fixed_sign (F:=fun z : Int × Row => if z.2 = a then 1 else 0)
      (s:=1) (by decide) (signed a) (by intro z _;split <;> simp)).mpr
    exact ⟨(r,a),hr',by simp⟩
  let F := fun z : Int × Row => z.1 * mult a (indices u z.2)
  have hs := Int.mul_ne_zero h.ne m
  have hf (z : Int × Row) (hz : z ∈ signed v) :
      F z = 0 ∨ F z = s * mult a a := by
    by_cases e : mult a (indices u z.2) = 0
    · exact Or.inl (by simp [F,e])
    obtain ⟨w,hw,he⟩ := sum_nonzero e
    have hw' : w.2 = indices u z.2 := by split at he <;> simp_all only [ne_eq,not_true_eq_false]
    have eq : (indices u z.2).Perm a := hw' ▸ signed_perm hw
    have ht' := h.common z.1 z.2 hz eq
    right
    unfold F
    rw [ht']
    change s * sumSigned (single (indices u z.2)) a = s * sumSigned (single a) a
    rw [single_perm eq a]
  exact (sum_fixed_sign hs (signed v) hf).mpr ⟨(s,p),h.occurs,hs⟩

theorem Protected.term {c : Word} {u v p : Row} {s : Int} (h : Protected u v p s)
    (hu : 0 < u.length) (hl : u.length = v.length) (hw : c.length+1 = (indices u v).sum) :
    Term c u v (indices u p) := by
  obtain ⟨hl',hw',hv⟩ := index_data (hl.trans h.perm.length_eq.symm)
  exact ⟨⟨by intro he;rw [he] at hl';simp at hl';omega,hv⟩,
    by rw [hw,hw',(index_data hl).2.1,perm_sum h.perm],hl',h.survives⟩

theorem Protected.peel {x y : Nat} {u v p : Row} {r : Int}
    (h : Protected u v p r) (hu : Inc (x::u)) (hv : Inc (y::v)) :
    Protected (x::u) (y::v) (y::p) r := by
  obtain ⟨hx,_⟩ := List.pairwise_cons.mp hu
  obtain ⟨hy,_⟩ := List.pairwise_cons.mp hv
  refine ⟨h.ne,?_,?_⟩
  · rw [signed]
    exact List.mem_flatMap.mpr ⟨(r,p),h.occurs,List.mem_map.mpr ⟨0,by simp,by simp⟩⟩
  · intro t q ht he
    rw [signed] at ht
    obtain ⟨⟨z,a⟩,ha,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp ht
    have hp : a.Perm v := signed_perm ha
    match i,a with
    | 0,a =>
      simp at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact h.common _ _ ha he.cons_inv
    | _+1,[] => simp at hi
    | k+1,b::a =>
      simp at eq
      obtain ⟨_,rfl⟩ := eq
      have hm : x+y+1 ∈ indices (x::u) (b::a.insertIdx k y) := he.mem_iff.mpr (by simp [indices])
      have hb := hy b (hp.mem_iff.mp (by simp))
      rcases List.mem_cons.mp hm with h0|h0
      · change x+y+1 = x+b+1 at h0;omega
      obtain ⟨i,hi',j,hj,hh⟩ := member h0
      have hi'' := hx _ hi'
      have hk : k ≤ a.length := by simp at hi;omega
      rcases List.mem_cons.mp ((List.perm_insertIdx y a hk).mem_iff.mp hj) with rfl|hj'
      · omega
      have := hy _ (hp.mem_iff.mp (List.mem_cons_of_mem _ hj'))
      omega

theorem hit_insert {y : Nat} {a v : Row} {s : Int} (h : Hit v a s)
    (hy : y ∉ v) (k : Nat) (hk : k ≤ a.length) :
    Hit (y::v) (a.insertIdx k y) (s * (-1)^k) := by
  have hinj : ∀ (b : Row) (j : Nat), y ∉ a → y ∉ b →
      k ≤ a.length → j ≤ b.length → a.insertIdx k y = b.insertIdx j y → a = b ∧ k = j := by
    clear hk h
    induction a generalizing k with
    | nil =>
      intro b j _ hy hk hj he
      have : k = 0 := by simp at hk;omega
      subst k
      cases j with
      | zero => simp at he;exact ⟨he.symm,rfl⟩
      | succ j =>
        cases b with
        | nil => simp at hj
        | cons x b => simp at he;exact False.elim (hy (by simp [he.1]))
    | cons x a ih =>
      intro b j ha hb hk hj he
      match k,j,b with
      | 0,0,_ => simp at he;exact ⟨he,rfl⟩
      | 0,j+1,[] => simp at hj
      | 0,j+1,z::b => simp at he;exact False.elim (hb (by simp [he.1]))
      | k+1,0,b => simp at he;exact False.elim (ha (by simp [he.1]))
      | k+1,j+1,[] => simp at hj
      | k+1,j+1,z::b =>
        simp at he
        obtain ⟨rfl,he⟩ := he
        obtain ⟨rfl,rfl⟩ := ih _ _ _ (fun hm => ha (List.mem_cons_of_mem _ hm))
          (fun hm => hb (List.mem_cons_of_mem _ hm)) (Nat.le_of_succ_le_succ hk)
          (Nat.le_of_succ_le_succ hj) he
        exact ⟨rfl,rfl⟩
  have hs : (-1 : Int)^k ≠ 0 := by
    clear hk hinj
    induction k with
    | zero => decide
    | succ k ih => rw [Int.pow_succ];exact Int.mul_ne_zero ih (by decide)
  refine ⟨Int.mul_ne_zero h.ne hs,?_,?_⟩
  · rw [signed]
    exact List.mem_flatMap.mpr ⟨(s,a),h.occurs,List.mem_map.mpr ⟨k,List.mem_range.mpr (Nat.lt_succ_of_le hk),by simp⟩⟩
  · intro t ht
    rw [signed] at ht
    obtain ⟨⟨z,b⟩,hb,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp ht
    have h1 : a.Perm v := signed_perm h.occurs
    have h2 : b.Perm v := signed_perm hb
    simp at eq
    obtain ⟨rfl,rfl⟩ := hinj b j (mt h1.mem_iff.mp hy) (mt h2.mem_iff.mp hy)
      hk (Nat.le_of_lt_succ (List.mem_range.mp hj)) eq.2.symm
    rw [← eq.1,h.sign z hb]

theorem hit_perm {v p : Row} (hv : Inc v) (hp : p.Perm v) : ∃ s, Hit v p s := by
  induction v generalizing p with
  | nil =>
    have : p = [] := by simpa using hp
    subst p;exact ⟨1,hit_diag hv⟩
  | cons y v ih =>
    obtain ⟨hy,hv⟩ := List.pairwise_cons.mp hv
    obtain ⟨a,b,hab⟩ := List.append_of_mem (hp.mem_iff.mpr (by simp : y ∈ y::v))
    subst p
    have hperm : (a++b).Perm v := (List.perm_middle.symm.trans hp).cons_inv
    obtain ⟨s,ha⟩ := ih hv hperm
    have ht := hit_insert ha (y:=y) (fun he => Nat.lt_irrefl _ (hy _ he))
      a.length (by simp)
    rw [ins_split _ _ _ (by simp),List.take_left,List.drop_left] at ht
    exact ⟨_,ht⟩

theorem protected_of_rigid {u v p : Row} (hv : Inc v) (h : p.Perm v) (hr : Rigid u p) :
    ∃ s, Protected u v p s := by
  obtain ⟨s,hs⟩ := hit_perm hv h
  refine ⟨s,hs.ne,hs.occurs,?_⟩
  intro r t ht he
  have h' : t.Perm v := signed_perm ht
  have eq := hr t (h'.trans h.symm) he
  exact hs.sign r (eq ▸ ht)

/-- Every surviving term comes from at least one actual permutation. -/
theorem term_perm {c : Word} {u v a : Row} (h : Term c u v a) :
    ∃ t, t.Perm v ∧ (indices u t).Perm a := by
  obtain ⟨p,hp,he⟩ := sum_nonzero h.2.2.2
  have ha : mult a (indices u p.2) ≠ 0 := by
    intro e
    rw [e,Int.mul_zero] at he
    contradiction
  obtain ⟨q,hq,hq'⟩ := sum_nonzero ha
  have heq : q.2 = indices u p.2 := by split at hq' <;> simp_all only [ne_eq,not_true_eq_false]
  exact ⟨p.2,signed_perm hp,heq ▸ signed_perm hq⟩

/-- Row and column colours agree exactly at grid indices. -/
def row (d x : Nat) := x % d
def col (d y : Nat) := d - 1 - y % d

theorem grid_eq {d x y : Nat} (hd : 0 < d) : d ∣ x+y+1 ↔ row d x = col d y := by
  have hx := Nat.mod_add_div x d
  have hy := Nat.mod_add_div y d
  have := Nat.mod_lt y hd
  unfold row col
  constructor
  · intro h
    have he := grid_index hd h
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at he
    omega
  · intro h
    exact ⟨x/d+y/d+1,by rw [Nat.mul_add,Nat.mul_add,Nat.mul_one];omega⟩

def usual (f : Nat → Nat) (a : Nat) (u : Row) := u.filter (fun x => f x == a)
def rare (f : Nat → Nat) (a : Nat) (u : Row) := u.filter (fun x => f x != a)
def cost (d a : Nat) (u v : Row) :=
  (rare (row d) a u).length + (rare (col d) a v).length

theorem usual_rare (f : Nat → Nat) (a : Nat) (u : Row) :
    (usual f a u ++ rare f a u).Perm u := by
  exact List.filter_append_perm (fun x => f x == a) u

theorem cost_perm {u u' v v' : Row} (d a : Nat) (hu : u.Perm u') (hv : v.Perm v') :
    cost d a u v = cost d a u' v' := by
  unfold cost rare
  rw [(hu.filter _).length_eq,(hv.filter _).length_eq]

theorem cost_cons (d a x y : Nat) (u v : Row) :
    cost d a (x::u) (y::v) = cost d a u v +
      (if row d x = a then 0 else 1) + (if col d y = a then 0 else 1) := by
  by_cases hx : row d x = a <;> by_cases hy : col d y = a <;>
    simp [cost,rare,hx,hy] <;> omega

theorem off_cons (d x : Nat) (l : Row) :
    offCount d (x::l) = offCount d l + if d ∣ x then 0 else 1 := by
  have h := degree_balance d (x::l)
  have := degree_balance d l
  by_cases he : d ∣ x <;> simp [gridCount,he] at * <;> omega

theorem large_perm {a b : Row} (d : Nat) (h : a.Perm b) :
    largeOffCount d a = largeOffCount d b := (h.filter _).length_eq

theorem residues_perm {a b : Row} (d : Nat) (h : a.Perm b) :
    (residues d a).Perm (residues d b) := (h.map _).filter _

def Touched (d a : Nat) (m : List (Nat × Nat)) :=
  ∀ e ∈ m, row d e.1 = a ∨ col d e.2 = a

theorem cost_bound {d : Nat} (hd : 0 < d) (a : Nat) {u v : Row} (hl : u.length = v.length) :
    offCount d (indices u v) ≤ cost d a u v ∧
    (offCount d (indices u v) = cost d a u v ↔ Touched d a (u.zip v)) := by
  induction u generalizing v with
  | nil =>
    have he := List.length_eq_zero_iff.mp hl.symm
    simp [he,cost,rare,offCount,gridCount,indices,Touched]
  | cons x u ih =>
    cases v with
    | nil => simp at hl
    | cons y v =>
      obtain ⟨hle,he⟩ := ih (Nat.succ.inj hl)
      have ht : Touched d a ((x::u).zip (y::v)) ↔
          (row d x = a ∨ col d y = a) ∧ Touched d a (u.zip v) := by
        simp [Touched]
      change offCount d ((x+y+1)::indices u v) ≤ _ ∧
        (offCount d ((x+y+1)::indices u v) = _ ↔ _)
      rw [ht,← he,cost_cons,off_cons]
      simp only [grid_eq hd]
      split <;> split <;> split <;> omega

theorem residues_of_equality {d : Nat} (hd : 0 < d) {a : Nat} {u v : Row}
    (hl : u.length = v.length) (ht : Touched d a (u.zip v)) :
    (residues d (indices u v)).Perm
      ((rare (row d) a u).map (fun x => (x+(d-1-a)+1)%d) ++
       (rare (col d) a v).map (fun y => (a+y+1)%d)) := by
  induction u generalizing v with
  | nil =>
    have he := List.length_eq_zero_iff.mp hl.symm
    simp [he,rare,indices,residues]
  | cons x u ih =>
    cases v with
    | nil => simp at hl
    | cons y v =>
      have h' := ht (x,y) (by simp)
      have hind := ih (Nat.succ.inj hl) (fun e he => ht e (by simp [he]))
      change (residues d ((x+y+1)::indices u v)).Perm _
      change row d x = a ∨ col d y = a at h'
      by_cases e : row d x = col d y
      · have hx : row d x = a := by omega
        have hy : col d y = a := by omega
        have hm := Nat.mod_eq_zero_of_dvd ((grid_eq hd).mpr e)
        simpa [rare,residues,hx,hy,hm] using hind
      · have hm : (x+y+1)%d ≠ 0 := mt Nat.dvd_iff_mod_eq_zero.mpr (mt (grid_eq hd).mp e)
        have hs : residues d ((x+y+1)::indices u v) =
            ((x+y+1)%d)::residues d (indices u v) := by simp [residues,hm]
        rw [hs]
        rcases h' with hx|hy
        · have hy : col d y ≠ a := by omega
          have he : (x+y+1)%d = (a+y+1)%d := by
            rw [← hx,row, Nat.add_assoc, Nat.add_assoc, Nat.mod_add_mod]
          simp [rare,hx,hy,Ne]
          rw [he]
          exact (List.Perm.cons _ hind).trans List.perm_middle.symm
        · have hx : row d x ≠ a := by omega
          have he : (x+y+1)%d = (x+(d-1-a)+1)%d := by
            have hi : d-1-a = y%d := by unfold col at hy;have := Nat.mod_lt y hd;omega
            rw [hi, Nat.add_right_comm x y,Nat.add_right_comm x (y%d),Nat.add_mod (x+1) y,
              Nat.add_mod (x+1) (y%d),Nat.mod_mod]
          simp [rare,hx,hy,Ne]
          rw [he]
          exact List.Perm.cons _ hind

theorem term_bound {c : Word} {u v l : Row} {d : Nat}
    (hd : 0 < d) (a : Nat) (hl : u.length = v.length) (ht : Term c u v l) :
    offCount d l ≤ cost d a u v := by
  obtain ⟨t,hv,hp⟩ := term_perm ht
  rw [← offCount_perm d hp,← cost_perm d a (.refl _) hv]
  exact (cost_bound hd a (hl.trans hv.length_eq.symm)).1

theorem top_residues {c : Word} {u v l : Row} {d a : Nat}
    (hd : 0 < d) (hl : u.length = v.length) (ht : Term c u v l)
    (hc : offCount d l = cost d a u v) :
    (residues d l).Perm
      ((rare (row d) a u).map (fun x => (x+(d-1-a)+1)%d) ++
       (rare (col d) a v).map (fun y => (a+y+1)%d)) := by
  obtain ⟨t,hv,hp⟩ := term_perm ht
  rw [← offCount_perm d hp,← cost_perm d a (.refl _) hv] at hc
  have he := hl.trans hv.length_eq.symm
  have hh := residues_of_equality hd he ((cost_bound hd a he).2.mp hc)
  exact (residues_perm d hp.symm).trans (hh.trans (.append (.refl _) ((hv.filter _).map _)))

theorem common_residues {c : Word} {u v : Row} {d a : Nat}
    (hd : 0 < d) (hl : u.length = v.length) (hc : cost d a u v = 3) :
    CommonResidues c u v d := by
  intro x y hx hy h1 h2
  exact (top_residues hd hl hx (h1.trans hc.symm)).trans
    (top_residues hd hl hy (h2.trans hc.symm)).symm

end Tom41.Degree
