import Tom41
import Lean

/-!
# Statements checked against the paper

Run `lake build`, then `lake env lean -DwarningAsError=true Check.lean`.
Each example checks the type of an existing proof. No proof of an
intermediate mathematical result is supplied as a hypothesis.
-/
open Tom41 Tom41.Tableaux

-- Theorem A. Missing parts are zero.
example : ∀ α β ν, Composition α → Composition β → Partition ν →
    TomNear α β ν → ν[2]?.getD 0 ≤ 2 := theoremA

-- Theorem B and Table 1. The row counts need not be assumed equal.
example (A B C D : Nat) (α β : List Nat)
    (hB : 2 ≤ B) (hA : B < A) (hC : 1 ≤ C) (hD : C < D)
    (ha : Composition α) (hb : Composition β)
    (sa : α.sum = (BShape A B C D).sum) (sb : β.sum = (BShape A B C D).sum) :
    TomNear α β ([A, B+1] ++ twos C ++ ones (D-C-1)) ↔ BRows α β A B C D :=
  theoremB A B C D α β ⟨hB,hA,hC,hD⟩ ha hb sa sb

-- Tom's two earlier tables, including the transpose boundary at c = 1.
example : ∀ α β ν, Legal α β ν → third ν ≤ 1 →
    (TomNear α β ν ↔ Cases31 α β ν) := tom31
example : ∀ α β ν, Legal α β ν → second ν ≤ 2 →
    (TomNear α β ν ↔ Cases32Extended α β ν) := tom32_extended

-- Conjecture 4.1, followed by the classification in both directions.
example : ∀ α β ν, Legal α β ν → TomNear α β ν → TomCases α β ν := conjecture41

example (α β ν : List Nat)
    (ha : ∀ n ∈ α, 0 < n) (hb : ∀ n ∈ β, 0 < n)
    (hs : ∀ n ∈ ν, 0 < n) (ho : ν.Pairwise (· ≥ ·))
    (hl : α.length = β.length) (sa : α.sum = ν.sum) (sb : β.sum = ν.sum)
    (hn : α ≠ List.replicate α.length 1) :
    (∀ w, (tomCoeff .ribbon α w : Int) - tomCoeff .ribbon β w =
      tomCoeff .straight ν w) ↔ Cases31 α β ν ∨ Cases32 α β ν ∨ CasesB α β ν :=
  classification ⟨ha,hb,⟨hs,ho⟩,hl,sa,sb,hn⟩

example {α β ν} (h : Legal α β ν) :
    Columns.NearAll α β ν ↔ TomCases α β ν := classification_all_columns h

-- Fail on any additional axiom in the transitive dependencies of these proofs.
open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Tom41.theoremA, ``Tom41.theoremB, ``Tom41.distinct_ends_table,
               ``Tom41.tom31, ``Tom41.tom32_extended, ``Tom41.Tableaux.boundary_witness,
               ``Tom41.conjecture41, ``Tom41.classification, ``Tom41.classification_all_columns] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "{name} depends on an unexpected axiom: {ax}"
    logInfo m!"{name}: {axioms}"
