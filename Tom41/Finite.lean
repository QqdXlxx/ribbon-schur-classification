import Tom41.Tableaux

/-!
# Exact finite criterion for an identity of unbounded series
A weakly increasing content word can be obtained from a packed word by
a strictly increasing change of alphabet on its support. At weight n > 0
there are 2^(n-1) packed words. No symmetry theorem is needed.
-/
namespace Tom41.Tableaux
open Diagram

theorem relabel_mem {f : Nat → Nat} {w s : Row} {t : Grid} {k : Diagram}
    (hi : IncreasingOn f w) (ht : t ∈ fillings k s w) :
    relabel f t ∈ fillings k s (w.map f) := by
  obtain ⟨⟨hs,hp⟩,hr,hc⟩ := ((fillings_spec k s w).2 t).mp ht
  apply ((fillings_spec k s _).2 _).mpr
  refine ⟨⟨(relabel_shape _ _).trans hs,?_⟩,relabel_valid ?_ hr hc⟩
  · rw [relabel_flat]; exact hp.map _
  · exact fun a ha b hb => hi a (hp.mem_iff.mp ha) b (hp.mem_iff.mp hb)

theorem embedding {f : Nat → Nat} {w : Row} (hi : IncreasingOn f w) :
    ∃ g : Nat → Nat, (∀ x ∈ w, g (f x) = x) ∧ IncreasingOn g (w.map f) := by
  classical
  let g := fun y => if h : ∃ x ∈ w, f x = y then h.choose else 0
  have inv : ∀ x ∈ w, g (f x) = x := by
    intro x hx
    have h : ∃ z ∈ w, f z = f x := ⟨x,hx,rfl⟩
    unfold g
    rw [dite_eq_left h]
    obtain ⟨hz,he⟩ := h.choose_spec
    rcases Nat.lt_trichotomy h.choose x with h' | h' | h'
    · have := hi _ hz _ hx h'; omega
    · exact h'
    · have := hi _ hx _ hz h'; omega
  refine ⟨g,inv,?_⟩
  intro a ha b hb hab
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
  rw [inv x hx, inv y hy]
  rcases Nat.lt_trichotomy x y with h | h | h
  · exact h
  · subst x; omega
  · have := hi _ hy _ hx h; omega

theorem coeff_map (k : Diagram) (s : Row) {w : Row} {f : Nat → Nat}
    (hi : IncreasingOn f w) : coeff k s (w.map f) = coeff k s w := by
  obtain ⟨g,inv,gi⟩ := embedding hi
  have hr : (w.map f).map g = w := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id w]
    exact List.map_congr_left inv
  have hd : ((fillings k s w).map (relabel f)).Nodup := by
    apply mapped_nodup (g := relabel g) (fillings_spec k s w).1
    intro t ht
    have p := (((fillings_spec k s w).2 t).mp ht).1.2
    exact relabel_cancel (fun x hx => inv x (p.mem_iff.mp hx))
  have he : (fillings k s (w.map f)).Perm ((fillings k s w).map (relabel f)) := by
    apply (List.perm_ext_iff_of_nodup (fillings_spec k s _).1 hd).mpr
    intro t
    rw [List.mem_map]
    constructor
    · intro ht
      have p := (((fillings_spec k s _).2 t).mp ht).1.2
      refine ⟨relabel g t,hr ▸ relabel_mem gi ht,relabel_cancel ?_⟩
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (p.mem_iff.mp hx)
      rw [inv y hy]
    · rintro ⟨u,hu,rfl⟩
      exact relabel_mem hi hu
  exact he.length_eq.trans (List.length_map _)

def packed : Nat → List Row
  | 0 => [[]]
  | 1 => [[0]]
  | n+2 => (packed (n+1)).flatMap fun w => [0 :: w, 0 :: w.map Nat.succ]

theorem packed_size (n : Nat) : (packed (n+1)).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [packed, Nat.pow_succ, ← ih]
    generalize packed (n+1) = p
    induction p with
    | nil => rfl
    | cons a t h => simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil,h]; omega

theorem pack_sorted {v : Row} (hs : v.Pairwise (· ≤ ·)) :
    ∃ u ∈ packed v.length, ∃ f : Nat → Nat, IncreasingOn f u ∧ u.map f = v ∧
      (∀ x xs, v = x::xs → f 0 = x) := by
  induction v with
  | nil => exact ⟨[],by simp [packed],id,by simp [IncreasingOn],rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨hx,hr⟩ := List.pairwise_cons.mp hs
    cases xs with
    | nil => exact ⟨[0],by simp [packed],fun _ => x,by simp [IncreasingOn],rfl,by simp⟩
    | cons y ys =>
      obtain ⟨u,hu,f,hf,he,hzero⟩ := ih hr
      have hf0 := hzero y ys rfl
      have hxy := hx y (by simp)
      simp only [List.length_cons] at hu ⊢
      rw [packed]
      by_cases h : x = y
      · have h0 : 0 ∈ u := by
          rcases u with _ | ⟨a,t⟩
          · simp at he
          by_cases ha : a = 0
          · simp [ha]
          -- The first letter of every nonempty packed word is zero.
          have aux : ∀ n : Nat, ∀ z ∈ packed (n+1), 0 ∈ z := by
            intro n
            cases n with
            | zero => simp [packed]
            | succ n =>
              intro z hz
              rw [packed] at hz
              obtain ⟨_,_,hz⟩ := List.mem_flatMap.mp hz
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
              rcases hz with rfl | rfl <;> simp
          exact aux _ _ hu
        refine ⟨0::u,List.mem_flatMap.mpr ⟨u,hu,by simp⟩,f,?_,by simp [he,h,hf0],by simp [hf0,h]⟩
        intro i hi j hj
        exact hf i (by grind) j (by grind)
      · let g : Nat → Nat := fun i => match i with
          | 0 => x
          | j+1 => f j
        refine ⟨0 :: u.map Nat.succ,List.mem_flatMap.mpr ⟨u,hu,by simp⟩,g,?_,?_,by simp [g]⟩
        · intro i hi j hj hij
          cases j with
          | zero => omega
          | succ j =>
            simp at hj
            cases i with
            | zero =>
              have hfj := List.mem_map_of_mem (f:=f) hj
              rw [he] at hfj
              have hy := (List.pairwise_cons.mp hr).1
              change x < f j
              rcases List.mem_cons.mp hfj with heq | hm
              · omega
              · have := hy _ hm; omega
            | succ i =>
              simp at hi
              exact hf i hi j hj (Nat.lt_of_succ_lt_succ hij)
        · rw [List.map_cons,List.map_map]
          exact congrArg (x :: ·) he

theorem pack_any (v : Row) :
    ∃ u ∈ packed v.length, ∀ k s, coeff k s v = coeff k s u := by
  let le := fun a b : Nat => decide (a ≤ b)
  have pp := List.mergeSort_perm v le
  have hs : (v.mergeSort le).Pairwise (· ≤ ·) := by
    have h := List.pairwise_mergeSort (le:=le)
      (by simp [le]; omega) (by simp [le]; omega) v
    simpa [le] using h
  obtain ⟨u,hu,f,hf,he,_⟩ := pack_sorted hs
  rw [pp.length_eq] at hu
  refine ⟨u,hu,fun k s => ?_⟩
  rw [← coeff_perm k s pp,← he,coeff_map k s hf]

/-- Executable for fixed shapes. The general theorem below checks the
unbounded identity, not just a truncation or a sample of its coefficients. -/
def checkNear (α β ν : Row) : Bool :=
  (packed ν.sum).all fun w => decide (coeff ribbon α w = coeff ribbon β w + coeff straight ν w)

theorem criterion {α β ν : Row} (ha : α.sum = ν.sum) (hb : β.sum = ν.sum) :
    Near α β ν ↔ checkNear α β ν = true := by
  simp only [checkNear, List.all_eq_true, decide_eq_true_eq]
  constructor
  · exact fun h w _ => h w
  intro h w
  by_cases hw : w.length = ν.sum
  · obtain ⟨u,hu,he⟩ := pack_any w
    rw [hw] at hu
    rw [he,he,he]
    exact h u hu
  · rw [homogeneous ribbon α w (by omega),homogeneous ribbon β w (by omega),
        homogeneous straight ν w hw]

theorem tom_criterion (α β ν : Row) :
    TomNear α β ν ↔ α.sum = ν.sum ∧ β.sum = ν.sum ∧ checkNear α β ν = true := by
  rw [near_iff]
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := equal_weights h
    exact ⟨ha,hb,(criterion ha hb).mp h⟩
  · rintro ⟨ha,hb,h⟩
    exact (criterion ha hb).mpr h

end Tom41.Tableaux
