import Tom41.Finite
import Tom41.TwoRowClass
import Tom41.Reversal

/-!
# The target, special cases and a conditional reduction

Progress.lean proves the first two tables and gives a reduction without a
global ω hypothesis. Main.lean supplies the unconditional classification.
-/
namespace Tom41
open Tableaux

/-- Tom, Conjecture 4.1, arXiv:1810.00533v2, p. 22, under §2.1. -/
def Target : Prop := Conjecture41 TomNear

/-- Transport the positive-tableau statement through the two coefficient bijections. -/
theorem target_iff : Target ↔ Conjecture41 Near := by
  unfold Target Conjecture41
  simp only [near_iff]

theorem reduction (h31 : Theorem31 Near) (hω : OmegaInvariant Near)
    (hA : TheoremA Near) (hB : TheoremB Near) : Target :=
  target_iff.mpr (combine_using_transposition Near h31 hω no_self hA hB)

theorem reduction_iff (h31 : Theorem31 Near) (hω : OmegaInvariant Near)
    (hA : TheoremA Near) (hB : TheoremB Near)
    {α β ν : Row} (h : Legal α β ν) :
    TomNear α β ν ↔ TomCases α β ν :=
  (near_iff _ _ _).trans (classify_iff Near h31 (corollary32_of_theorem31 h31 hω no_self)
    hA hB α β ν h)

/-- This formulation uses only the as-yet unclassified lengths. -/
theorem target_iff_long :
    Target ↔ ∀ α β ν, Legal α β ν → 3 ≤ α.length → Near α β ν → TomCases α β ν := by
  constructor
  · intro he α β ν hl _ h
    exact target_iff.mp he α β ν hl h
  · intro he α β ν hl h
    by_cases hh : α.length ≤ 2
    · exact conjecture41_at_most_two hl hh h
    · exact he α β ν hl (by omega) ((near_iff _ _ _).mp h)

/-- Reversal is independent on the two sides. -/
theorem tom_reversals {α β ν α' β' : Row} (hα : Composition α) (hβ : Composition β)
    (hm : Matches α' β' α β) : TomNear α' β' ν ↔ TomNear α β ν := by
  rw [near_iff,near_iff]
  exact near_reversals hα hβ hm.1 hm.2

/-- The order of subtraction cannot be exchanged. -/
theorem ordered_difference {α β ν ν' : Row} (h : TomNear α β ν) : ¬TomNear β α ν' := by
  intro e
  have p := (near_iff _ _ _).mp h (canonical ν 0).flatten
  have q := (near_iff _ _ _).mp e (canonical ν 0).flatten
  have := nonzero .straight ν
  omega

end Tom41
