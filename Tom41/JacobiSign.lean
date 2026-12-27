import Tom41.Jacobi

/-! # Signs in the column enumeration

For strictly decreasing initial columns, each permutation occurs once.
Swapping adjacent starts negates its sign.
-/
namespace Tom41.Jacobi
open Tableaux Descent

theorem nodup_flat {X Y : Type} {xs : List X} {f : X → List Y}
    (hx : xs.Nodup) (hf : ∀ x ∈ xs, (f x).Nodup)
    (hu : ∀ x ∈ xs, ∀ y ∈ xs, ∀ z ∈ f x, z ∈ f y → x = y) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨h₁,h₂⟩ := List.nodup_cons.mp hx
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨hf _ (by simp),ih h₂ (fun x h => hf x (by simp [h]))
      (fun x h y g => hu x (by simp [h]) y (by simp [g])),?_⟩
    intro z hz z' hz' he
    subst z'
    obtain ⟨y,hy,hzy⟩ := List.mem_flatMap.mp hz'
    have := hu a (by simp) y (by simp [hy]) z hz hzy
    exact h₁ (this.symm ▸ hy)

theorem insert_back (t : Row) (x i : Nat) (hx : x ∉ t) (hi : i ≤ t.length) :
    (t.insertIdx i x).idxOf x = i ∧ (t.insertIdx i x).erase x = t := by
  induction t generalizing i with
  | nil =>
    have : i = 0 := by simpa using hi
    subst i; simp
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.mem_cons,not_or] at hx
      rcases ih i hx.2 (by simpa using hi) with ⟨h₁,h₂⟩
      simp [List.idxOf_cons,Ne.symm hx.1,h₁,h₂]

theorem signed_unique {v : Row} (hv : v.Nodup) : (signed v).Nodup := by
  induction v with
  | nil => simp [signed]
  | cons x v ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hv
    have undo (p : Int × Row) (hp : p ∈ signed v) (i : Nat) (hi : i ∈ List.range (p.2.length+1)) :=
      insert_back p.2 x i (fun h => hx ((signed_perm hp).subset h))
        (Nat.le_of_lt_succ (List.mem_range.mp hi))
    rw [signed]
    apply nodup_flat (ih ht)
    · intro p hp
      exact mapped_nodup (g:=fun q => q.2.idxOf x) List.nodup_range (fun i hi => (undo p hp i hi).1)
    · intro p hp q hq z hz hz'
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
      obtain ⟨j,hj,he⟩ := List.mem_map.mp hz'
      have e := congrArg Prod.snd he
      change q.2.insertIdx j x = p.2.insertIdx i x at e
      have ij : i = j := (undo p hp i hi).1.symm.trans
        ((congrArg (fun s : Row => s.idxOf x) e.symm).trans (undo q hq j hj).1)
      subst j
      apply Prod.ext
      · have et : q.1 * (-1)^i = p.1 * (-1)^i := congrArg Prod.fst he
        exact Int.eq_of_mul_eq_mul_right (Int.pow_ne_zero (by decide)) et.symm
      · exact (undo p hp i hi).2.symm.trans
          ((congrArg (fun s : Row => s.erase x) e.symm).trans (undo q hq i hj).2)

private theorem insert_at (p q : Row) (x : Nat) :
    (p ++ q).insertIdx p.length x = p ++ x :: q := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [ih]

theorem signed_complete {v s : Row} (p : s.Perm v) : ∃ ε, (ε,s) ∈ signed v := by
  induction v generalizing s with
  | nil => simp at p; simp [p,signed]
  | cons x v ih =>
    obtain ⟨a,b,rfl⟩ := List.append_of_mem (p.symm.subset (by simp : x ∈ x::v))
    obtain ⟨ε,hε⟩ := ih (List.perm_middle.symm.trans p).cons_inv
    rw [signed]
    refine ⟨ε * (-1)^a.length,List.mem_flatMap.mpr ⟨_,hε,List.mem_map.mpr
      ⟨a.length,List.mem_range.mpr (by simp; omega),?_⟩⟩⟩
    simp [insert_at]

def inv : Row → Nat
  | [] => 0
  | x :: t => inv t + (t.filter (fun z => x < z)).length

private theorem inv_insert {x i : Nat} {t : Row} (hx : ∀ y ∈ t, x > y)
    (hi : i ≤ t.length) : inv (t.insertIdx i x) = inv t + i := by
  induction i generalizing t with
  | zero =>
    have hz : t.filter (fun z => x < z) = [] := by
      rw [List.filter_eq_nil_iff]
      intro y hy
      have := hx y hy
      simp; omega
    simp [inv,hz]
  | succ i ih =>
    cases t with
    | nil => simp at hi
    | cons a t =>
      have h := hx a (by simp)
      have hp : i ≤ t.length := by simpa using hi
      have he := ((List.perm_insertIdx x t hp).filter (fun z => a < z)).length_eq
      simp only [List.filter_cons,decide_eq_true_eq,h,ite_true,List.length_cons] at he
      rw [List.insertIdx_succ_cons,inv,inv,ih (fun y hy => hx y (by simp [hy])) hp,he]
      omega

theorem signed_value {v s : Row} {ε : Int} (hv : v.Pairwise (· > ·))
    (hp : (ε,s) ∈ signed v) : ε = (-1 : Int)^inv s := by
  induction v generalizing s ε with
  | nil => simp [signed] at hp; simp [hp,inv]
  | cons x v ih =>
    rcases List.pairwise_cons.mp hv with ⟨hx,ht⟩
    rw [signed] at hp
    obtain ⟨⟨e,t⟩,he,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨i,hi,hs⟩ := List.mem_map.mp hp
    cases hs
    have htx : ∀ y ∈ t, x > y := fun y hy => hx y ((signed_perm he).subset hy)
    rw [inv_insert htx (Nat.le_of_lt_succ (List.mem_range.mp hi)),Int.pow_add,ih ht he]

theorem signed_spec {v s : Row} {ε : Int} (hv : v.Pairwise (· > ·)) :
    (ε,s) ∈ signed v ↔ s.Perm v ∧ ε = (-1 : Int)^inv s := by
  constructor
  · intro h; exact ⟨signed_perm h,signed_value hv h⟩
  rintro ⟨hp,hε⟩
  obtain ⟨e,he⟩ := signed_complete hp
  rw [hε,← signed_value hv he]
  exact he

theorem inv_desc {v : Row} (hv : v.Pairwise (· > ·)) : inv v = 0 := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    obtain ⟨hx,ht⟩ := List.pairwise_cons.mp hv
    have h : v.filter (fun y => x < y) = [] := by
      rw [List.filter_eq_nil_iff]
      intro y hy
      have := hx y hy
      simp; omega
    simp [inv,h,ih ht]

theorem inv_swap (p q : Row) {x y : Nat} (hn : x ≠ y) :
    (-1:Int)^inv (p ++ y :: x :: q) = -((-1:Int)^inv (p ++ x :: y :: q)) := by
  induction p with
  | nil =>
    simp only [List.nil_append,inv,List.filter_cons,decide_eq_true_eq]
    rcases Nat.lt_or_gt_of_ne hn with h|h
    · simp only [h,ite_true,ite_false,show ¬y < x by omega,List.length_cons]
      rw [show inv q + (q.filter (fun z => y < z)).length +
        ((q.filter (fun z => x < z)).length + 1) =
        inv q + (q.filter (fun z => x < z)).length + (q.filter (fun z => y < z)).length + 1 by omega,
        Int.pow_succ]
      simp
    · simp only [h,ite_true,ite_false,show ¬x < y by omega,List.length_cons]
      rw [show inv q + (q.filter (fun z => x < z)).length +
        ((q.filter (fun z => y < z)).length + 1) =
        inv q + (q.filter (fun z => y < z)).length + (q.filter (fun z => x < z)).length + 1 by omega,
        Int.pow_succ]
      simp
  | cons a p ih =>
    have e := (((List.Perm.swap x y q).append_left p).filter (fun z => a < z)).length_eq
    rw [List.cons_append,List.cons_append,inv,inv,Int.pow_add,Int.pow_add,ih,e,Int.neg_mul]

end Tom41.Jacobi
