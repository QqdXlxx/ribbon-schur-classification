import Tom41.Progress
import Tom41.Initial
import Tom41.JacobiProof

namespace Tom41

/-- From semistandard tableaux to the lowest homogeneous component in the h-basis. -/
theorem initialSchur : Leading.InitialSchur :=
  Initial.initial_of_jacobi Jacobi.represents

theorem reduce_two (step : DegreeStep) (hb : BRemaining) : Target :=
  reduce_remaining initialSchur step hb

end Tom41
