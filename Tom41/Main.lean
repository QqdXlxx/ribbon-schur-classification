import Tom41.Upper
import Tom41.AlignRows
import Tom41.Lengths
import Tom41.AtFinal

/-!
# Tom's Conjecture 4.1 on near-equal ribbon Schur functions

The two orientations in the necessity argument are discharged separately.
The result uses the positive-tableau definition and has no auxiliary
proof parameters. The converse is included for the same ordered pairs.
-/
namespace Tom41
open Cut Tableaux

theorem mixed_rows {A B C D : Nat} {α β : Row}
    (hp : BParams A B C D) (va : Valid α) (vb : Valid β) (hl : α.length = β.length)
    (he : TomNear α β (BShape A B C D)) (hm : Depth.MixedData α β A B C D) :
    BRows α β A B C D := by
  obtain ⟨w,f,k,m⟩ := hm
  obtain ⟨hw,hi,hj,hr,hc⟩ := Lengths.mixed hp m va vb hl he
  rcases Mixed.first_prefixes hp m va vb he with ⟨hk,s,t,ew,ef⟩|⟨_,hB,s,t,U,V,ew,ef,eu,ev⟩
  · exact (At.at_rows hp m va vb hw hi hj hr hc hk ew ef).2
  · exact Prefix.before_rows hp m va vb hw hi hj hr hB ew ef eu ev

theorem six_exhaustive : BRemaining := by
  intro A B C D α β hp ha hb hs ht hl hr _ b _ _ runs orient he
  have hn : 0 < (BShape A B C D).sum := by simp [BShape]; omega
  have va : Valid α := ⟨fun h => by simp [h] at hs; omega,ha⟩
  have vb : Valid β := ⟨fun h => by simp [h] at ht; omega,hb⟩
  cases b
  · exact Align.zero_rows hp va vb hr hl (runs rfl)
  · exact mixed_rows hp va vb hl ((near_iff _ _ _).mpr he) (orient rfl)

theorem theoremB : TheoremB TomNear := by
  intro A B C D α β hp ha hb hs ht
  exact (near_iff _ _ _).trans (third_table six_exhaustive A B C D α β hp ha hb hs ht)

/-- Tom, Conjecture 4.1, in the original order of the ribbons. -/
theorem conjecture41 : Target := reduce_one six_exhaustive

theorem classification {α β ν : Row} (h : Legal α β ν) :
    TomNear α β ν ↔ TomCases α β ν :=
  ⟨conjecture41 α β ν h, all_cases_sufficient h⟩

theorem conjecture41_all_columns : Conjecture41 Columns.NearAll :=
  target_all_columns.mpr conjecture41

theorem classification_all_columns {α β ν : Row} (h : Legal α β ν) :
    Columns.NearAll α β ν ↔ TomCases α β ν :=
  (Columns.near_iff h.left h.right h.shape).trans (classification h)

end Tom41
