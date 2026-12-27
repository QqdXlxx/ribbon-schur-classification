import Tom41.Main

/-!
# Proposition 9.1. The classification for distinct end letters

For a composition with at least two parts, the first cut-word letter
records whether the first part is a singleton. The last letter does
the same for the last part. Independent reversal preserves the test.
-/
namespace Tom41
open Cut Tableaux

private theorem first_part {s : Row} (h : 2 ≤ s.length) :
    first (word s) = decide (s.headD 0 ≤ 1) := by
  match s with
  | [] | [_] => simp at h
  | 0::_::_ | 1::_::_ => rfl
  | (n+2)::_::_ => simp [word,List.replicate_succ,first]

private theorem distinguish {α s : Row} (e : first (word α) ≠ last (word α))
    (m : α=s ∨ α=s.reverse) (h : 2 ≤ s.length)
    (he : s.headD 0 ≤ 1 ↔ s.reverse.headD 0 ≤ 1) : False := by
  have hh : first (word s) = last (word s) := by
    rw [last,←word_reverse,first_part h,first_part (by simpa)]
    simp only [he]
  rcases m with rfl | rfl
  · exact e hh
  · exact e (by rw [word_reverse,last,List.reverse_reverse];exact hh.symm)

private theorem singleton_ends {α s : Row} {a b : Nat}
    (e : first (word α) ≠ last (word α))
    (m : α=ones a ++ s ++ ones b ∨ α=(ones a ++ s ++ ones b).reverse)
    (ha : 0<a) (hb : 0<b) : False := by
  apply distinguish e m (by simp [ones];omega)
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      rw [List.reverse_append,Families.rev_ones]
      simp only [ones,List.replicate_succ,List.cons_append]
      rfl

private theorem long_ends {α s : Row} {a b : Nat}
    (e : first (word α) ≠ last (word α))
    (m : α=[a] ++ s ++ [b] ∨ α=([a] ++ s ++ [b]).reverse)
    (ha : 2≤a) (hb : 2≤b) : False := by
  apply distinguish e m (by simp)
  rw [List.reverse_append]
  change a ≤ 1 ↔ b ≤ 1
  omega

/-- Proposition 9.1 of the manuscript, with independent reversal
and the original order of the two ribbon functions. -/
theorem distinct_ends_table {A B C D : Nat} {α β : Row}
    (hp : BParams A B C D) (ha : Composition α) (hb : Composition β)
    (hs : α.sum = (BShape A B C D).sum) (ht : β.sum = (BShape A B C D).sum)
    (ea : first (word α) ≠ last (word α)) (eb : first (word β) ≠ last (word β)) :
    TomNear α β (BShape A B C D) ↔
    let d := D-C-1
    (d = 0 ∧ Matches α β (ones C ++ [A,B] ++ ones (C-1) ++ [2] ++ ones d)
      (ones C ++ [B,A] ++ ones (C-1) ++ [2] ++ ones d)) ∨
    (A = B+1 ∧ Matches α β ([A-B,B] ++ ones (C-1) ++ [2] ++ ones (D-1) ++ [B])
      ([A-B,B] ++ ones (D-1) ++ [2] ++ ones (C-1) ++ [B])) ∨
    (B = 3 ∧ C = 1 ∧ D = 2 ∧ Matches α β [2,A,1,2,1] [2,1,2,A,1]) ∨
    (A = 3 ∧ B = 2 ∧ C = 2 ∧ Matches α β ([2,3] ++ ones (d+2) ++ [2,1])
      ([2] ++ ones (d+2) ++ [2,3,1])) := by
  rw [theoremB A B C D α β hp ha hb hs ht]
  obtain ⟨hB,hA,hC,hD⟩ := hp
  constructor
  · rintro (h|h|h|h|h)
    · exact (singleton_ends ea h.1 (by omega) hC).elim
    · have he := h.2
      rw [List.append_assoc [B] _ [2],List.append_assoc [B] _ (ones (C-1))] at he
      exact (long_ends eb he hB (by omega)).elim
    · refine Or.inl ⟨?_,h⟩
      by_cases hd : D-C-1=0
      · exact hd
      have he := h.1
      rw [List.append_assoc (ones C) [A,B],List.append_assoc (ones C) _ [2]] at he
      exact (singleton_ends ea he hC (by omega)).elim
    · refine Or.inr (Or.inl ⟨?_,h⟩)
      by_cases heq : A=B+1
      · exact heq
      have he := h.2
      rw [show [A-B,B]=[A-B]++[B] by rfl,List.append_assoc [A-B] [B],
        List.append_assoc [A-B] _ [2],List.append_assoc [A-B] _ (ones (C-1))] at he
      exact (long_ends eb he (by omega) hB).elim
    · exact Or.inr (Or.inr h)
  · rintro (⟨_,h⟩|⟨_,h⟩|h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))

end Tom41
