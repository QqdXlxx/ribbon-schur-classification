import Tom41.Leading

/-!
# Jacobi–Trudi with labelled columns

The starts n−1, …, 0 are permuted with sign, one for each end
νᵢ + n − i. A negative displacement is forbidden, while a displacement
of zero contributes the unit and is omitted from the h-index.
-/

namespace Tom41.Jacobi
open Tableaux Tableaux.HIndep Descent Leading

def starts (ν : Row) := (List.range ν.length).reverse
def ends (ν : Row) := ν.zipWith (· + ·) (starts ν)
def entries (e s : Row) := e.zipWith (· - ·) s
def allowed (e s : Row) : Bool := (e.zipWith (fun x y => decide (y ≤ x)) s).all id
def expansion (ν : Row) : Leading.Expansion :=
  ((Descent.signed (starts ν)).filter (fun p => allowed (ends ν) p.2)).map
    (fun p => (Tableaux.HIndep.trim (entries (ends ν) p.2),p.1))

end Tom41.Jacobi
