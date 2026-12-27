import Tom41.Schur
import Tom41.Degree

namespace Tom41
open Tableaux

theorem degreeStep : DegreeStep := Degree.degree_step

theorem theoremA : TheoremA TomNear := by
  intro α β ν hα hβ hν he
  exact upper_bound (leading_comparison initialSchur) (post_period (exclude_triple degreeStep))
    α β ν hα hβ hν ((near_iff _ _ _).mp he)

theorem target_iff_third_two : Target ↔
    ∀ α β ν, Legal α β ν → 3 ≤ second ν → third ν = 2 → TomNear α β ν → CasesB α β ν := by
  rw [target_iff_remaining_shapes]
  constructor
  · intro h α β ν hl hs ht he
    exact h α β ν hl hs (by omega) he
  · intro h α β ν hl hs ht he
    have := theoremA _ _ _ hl.left hl.right hl.shape he
    exact h α β ν hl hs (by omega) he

theorem reduce_one : BRemaining → Target := reduce_two degreeStep

end Tom41
