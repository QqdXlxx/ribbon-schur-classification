import Tom41.Pairs
import Tom41.TwoRows
import Tom41.Transpose

/-!
# A family of actual Tom near-equalities

Tom (3.1) and (3.2), d = 0. We reprove the identities by reflecting
the first failed column of two weakly increasing rows. The ribbon
corrections are identical single rows and cancel.
-/
namespace Tom41.Tableaux
open Diagram

def move (z : Pair) := reflection z.1 z.2

theorem two_row_complement {a b : Nat} (hb : 0 < b) (hab : b ≤ a) (w : Row) :
    (rejected straight a b w).length = (pairs (b-1) (a+1) w).length := by
  apply same_count (List.Pairwise.filter _ (pairs_spec _ _ _).1)
    (pairs_spec _ _ _).1 move move
  · rintro ⟨x,y⟩ h
    obtain ⟨gm,hf⟩ := List.mem_filter.mp h
    obtain ⟨_,_,hp,hx,hy⟩ := ((pairs_spec _ _ _).2 _).mp gm
    have hx' : x.length = a := (((pairs_spec _ _ _).2 _).mp gm).1
    have hy' : y.length = b := (((pairs_spec _ _ _).2 _).mp gm).2.1
    obtain ⟨hs,ht,h1,h2,_,hperm,hinv⟩ :=
      reflection_spec x y hx hy (Or.inr (by simpa [passes,offset] using hf))
    refine ⟨((pairs_spec _ _ _).2 _).mpr ?_,hinv⟩
    exact ⟨by simp only [move]; omega,h2.trans (congrArg Nat.succ hx'),hperm.trans hp,hs,ht⟩
  · rintro ⟨x,y⟩ h
    have g := ((pairs_spec _ _ _).2 _).mp h
    have hx' : x.length = b-1 := g.1
    have hy' : y.length = a+1 := g.2.1
    obtain ⟨hs,ht,h1,h2,hfail,hperm,hinv⟩ :=
      reflection_spec x y g.2.2.2.1 g.2.2.2.2 (Or.inl (by omega))
    have hs' : (reflection x y).1.length = a := by omega
    have ht' : (reflection x y).2.length = b := by omega
    refine ⟨List.mem_filter.mpr ⟨((pairs_spec _ _ _).2 _).mpr ?_,?_⟩,hinv⟩
    · exact ⟨hs',ht',hperm.trans g.2.2.1,hs,ht⟩
    · have he := hfail.resolve_left (by omega)
      simpa [passes,offset,move] using he

theorem two_row_identity {a b : Nat} (hb : 2 ≤ b) (hab : b ≤ a) :
    Near [b,a] [b-1,a+1] [a,b] := by
  intro w
  have h := pairs_split straight a b w
  rw [two_row_complement (by omega) hab, pairs_swap a b,
    product_two_rows (by omega) (by omega), product_two_rows (by omega) (by omega),
    show b-1+(a+1) = b+a by omega] at h
  omega

theorem tom_two_rows {a b : Nat} (hb : 2 ≤ b) (hab : b ≤ a) :
    TomNear [b,a] [b-1,a+1] [a,b] := (near_iff _ _ _).mpr (two_row_identity hb hab)

theorem tom_two_rows_oriented {a b : Nat} (hb : 2 ≤ b) (hab : b ≤ a)
    {α β : Row} (hm : Matches α β [b,a] [b-1,a+1]) :
    TomNear α β [a,b] := by
  apply (near_iff _ _ _).mpr
  intro w
  have hf := two_row_identity hb hab w
  have hl := reverse_two_rows (a:=a) (b:=b) (by omega) (by omega) w
  have hr := reverse_two_rows (a:=a+1) (b:=b-1) (by omega) (by omega) w
  rcases hm with ⟨rfl|rfl,rfl|rfl⟩ <;> simp only [List.reverse_cons,List.reverse_nil,
    List.nil_append,List.cons_append,hl,hr,hf]

/-- The printed c=1 boundary witness, now including the identity in infinitely
many variables and a verification that the conjecture still covers it. -/
theorem boundary_witness :
    Legal [2,2] [1,3] [2,2] ∧ TomNear [2,2] [1,3] [2,2] ∧
    TomCases [2,2] [1,3] [2,2] ∧ ¬ Cases32 [2,2] [1,3] [2,2] :=
  ⟨literal_boundary_gap.1, tom_two_rows (a:=2) (b:=2) (by decide) (by decide),
    Or.inl literal_boundary_gap.2.1, literal_boundary_gap.2.2.2⟩

end Tom41.Tableaux
