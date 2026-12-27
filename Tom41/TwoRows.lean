import Tom41.Tableaux

/-!
# Two weakly increasing rows and the first violation

Until the first column with xᵢ ≥ yᵢ, keep both entries in their rows.
At this column keep yᵢ in the second row and exchange the remaining two
tails, including xᵢ in the tail moved to the second row. The exhaustion
of x before y counts as a violation at the next position.

This is a local reflection proof for the two-row coefficient calculation.
All lemmas operate on lists, before any choices of a multiplicity vector.
-/

namespace Tom41.Tableaux

/-- The empty second row clause totalizes the function outside the
domain of the reflection principle. -/
def reflection : Row → Row → Row × Row
  | x, [] => (x, [])
  | [], b :: y => (y, [b])
  | a :: x, b :: y =>
    if a < b then
      let z := reflection x y
      (a :: z.1, b :: z.2)
    else (y, b :: a :: x)

private theorem stop_reflection (x : Row) (b : Nat) (y : Row)
    (hb : ∀ i ∈ x, b ≤ i) :
    reflection x (b :: y) = (y, b :: x) := by
  cases x with
  | nil => rfl
  | cons a x =>
    have hn := Nat.not_lt.mpr (hb a (by simp))
    simp [reflection, hn]

private theorem bad_at_start (x : Row) (b : Nat) (y : Row)
    (hb : ∀ i ∈ x, b ≤ i) :
    (b :: y).length > x.length ∨ ltZip x (b :: y) = false := by
  cases x with
  | nil => simp
  | cons a x =>
    have hn := Nat.not_lt.mpr (hb a (by simp))
    simp [ltZip, hn]

private theorem reflection_second_head (x : Row) (b : Nat) (y : Row) :
    ∃ t, (reflection x (b :: y)).2 = b :: t := by
  cases x with
  | nil => exact ⟨[],rfl⟩
  | cons a x =>
    by_cases h : a < b
    · exact ⟨(reflection x y).2, by simp [reflection, h]⟩
    · exact ⟨a :: x, by simp [reflection, h]⟩

private theorem second_lower_bound (x y : Row) (b : Nat)
    (h : y.length > x.length ∨ ltZip x y = false)
    (hy : ∀ i ∈ y, b ≤ i)
    (hs : (reflection x y).2.Pairwise (· ≤ ·)) :
    ∀ i ∈ (reflection x y).2, b ≤ i := by
  cases y with
  | nil => cases x <;> simp [ltZip] at h
  | cons d y =>
    have hbd := hy d (by simp)
    obtain ⟨t, ht⟩ := reflection_second_head x d y
    rw [ht] at hs ⊢
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hbd
    · exact Nat.le_trans hbd ((List.pairwise_cons.mp hs).1 i hi)

/-- The reflection is an involution on the set of bad row pairs. It
preserves weak increase and the multiset of entries, and exchanges
lengths with a shift of one. -/
theorem reflection_spec (x y : Row) (hx : x.Pairwise (· ≤ ·)) (hy : y.Pairwise (· ≤ ·))
    (h : y.length > x.length ∨ ltZip x y = false) :
    let p := (reflection x y).1
    let q := (reflection x y).2
    p.Pairwise (· ≤ ·) ∧ q.Pairwise (· ≤ ·) ∧
    p.length + 1 = y.length ∧ q.length = x.length + 1 ∧
    (q.length > p.length ∨ ltZip p q = false) ∧
    (p ++ q).Perm (x ++ y) ∧ reflection p q = (x,y) := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simp [ltZip] at h
    | cons b y =>
      obtain ⟨hb, hs⟩ := List.pairwise_cons.mp hy
      exact ⟨hs, by simp [reflection], rfl, rfl, bad_at_start y b [] hb,
        by
          change (y ++ [b]).Perm (b :: y)
          have hp := List.perm_middle (a := b) (l₁ := y) (l₂ := [])
          rw [List.append_nil] at hp
          exact hp,
        stop_reflection y b [] hb⟩
  | cons a x ih =>
    cases y with
    | nil => simp [ltZip] at h
    | cons b y =>
      obtain ⟨hb, ht⟩ := List.pairwise_cons.mp hy
      by_cases hab : a < b
      · obtain ⟨ha, hs⟩ := List.pairwise_cons.mp hx
        have htail : y.length > x.length ∨ ltZip x y = false := by
          simpa [ltZip, hab] using h
        obtain ⟨hp,hq,lp,lq,bad,perm,inv⟩ := ih y hs ht htail
        let p := (reflection x y).1
        let q := (reflection x y).2
        have pp : ∀ i ∈ p, a ≤ i := by
          intro i hi
          have hi' : i ∈ x ++ y := perm.mem_iff.mp (List.mem_append_left q hi)
          rcases List.mem_append.mp hi' with hi | hi
          · exact ha i hi
          · exact Nat.le_trans (Nat.le_of_lt hab) (hb i hi)
        have qq := second_lower_bound x y b htail hb hq
        have e : reflection (a :: x) (b :: y) = (a :: p, b :: q) := by
          simp [reflection, hab, p, q]
        rw [e]
        refine ⟨List.pairwise_cons.mpr ⟨pp,hp⟩, List.pairwise_cons.mpr ⟨qq,hq⟩,
          congrArg Nat.succ lp, congrArg Nat.succ lq, ?_, ?_, ?_⟩
        · simpa [ltZip, hab, p, q] using bad
        · exact List.Perm.cons a
            (List.perm_middle.trans ((List.Perm.cons b perm).trans List.perm_middle.symm))
        · change reflection (a :: p) (b :: q) = _
          have e' : reflection p q = (x,y) := inv
          simp [reflection, hab, e']
      · have hall : ∀ i ∈ a :: x, b ≤ i := by
          intro i hi
          rcases List.mem_cons.mp hi with rfl | hi
          · exact Nat.le_of_not_lt hab
          · exact Nat.le_trans (Nat.le_of_not_lt hab) ((List.pairwise_cons.mp hx).1 i hi)
        rw [stop_reflection _ _ _ hall]
        exact ⟨ht, List.pairwise_cons.mpr ⟨hall,hx⟩, rfl, rfl, bad_at_start y b (a :: x) hb,
          List.perm_middle.trans
            ((List.Perm.cons b List.perm_append_comm).trans List.perm_middle.symm),
          stop_reflection y b (a :: x) hb⟩

end Tom41.Tableaux
