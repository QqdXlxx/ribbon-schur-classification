import Tom41.Columns
import Tom41.Residues
import Tom41.OrderOne
import Tom41.OrderTwo
import Tom41.SameRows
import Tom41.Leading
import Tom41.Depth
import Tom41.Distinct
import Tom41.Endpoints
import Tom41.Conjugation
import Tom41.RankTwo
import Tom41.DifferentEnds
import Tom41.Paths

/-!
# From the remaining necessity results to Tom's original conjecture

The reverse implication is unconditional and applies to tables of arbitrary size.
The premises of the reduction below are discharged in the root module. No global omega identity is needed.
-/
namespace Tom41
open Tableaux Families Cut

/-- Absolute coordinates and all pairs of rows in each column
give exactly the same target as the adjacent-row presentation. -/
theorem target_all_columns : Conjecture41 Columns.NearAll ↔ Target := Columns.conjecture_iff

theorem rankTwoFormula : RankTwoFormula := Giambelli.rank_two

/-- Tom, Theorem 3.6. -/
theorem theorem36 {α β ν : Row} (hα : Composition α) (hβ : Composition β)
    (hm : Cases31 α β ν) : TomNear α β ν :=
  tom36 rankTwoFormula hα hβ hm

/-- All three tables imply the desired coefficient identity, for every content. -/
theorem all_cases_sufficient {α β ν : Row} (h : Legal α β ν)
    (hm : TomCases α β ν) : TomNear α β ν :=
  all_tables_sufficient rankTwoFormula h hm

theorem corollary32_reduced (h31 : Theorem31 Near) : Corollary32Extended Near :=
  second_table rankTwoFormula h31

/-- Tom's equal-row branch on all positive parameters. -/
theorem equal_rows {α β : Row} {a b d : Nat} (h : Legal α β ([a,b] ++ ones d))
    (t : TomNear α β ([a,b] ++ ones d)) (ha : b ≤ a) (hb : 2 ≤ b) (hp : α.Perm β) :
    Rows31 α β a b d := by
  by_cases h2 : b = 2
  · subst b; exact t.rows31_two h
  obtain ⟨hx,hy⟩ := SameRows.end_options h t ha (by omega) hp
  rcases hy with ⟨p,hβ⟩ | ⟨p,hβ⟩
  · exact OrderOne.rows31 h t ha (by omega) hp hx p hβ
  · by_cases hab : a = b
    · subst a
      rw [Nat.sub_self] at p
      exact OrderOne.rows31 h t ha (by omega) hp hx p hβ
    exact OrderTwo.rows31 h t (by omega) (by omega) hp hx p hβ

theorem first_table : Theorem31 Near := by
  intro α β ν h hthird
  refine ⟨fun he => ?_,fun m => (near_iff _ _ _).mp (theorem36 h.left h.right m)⟩
  have t := (near_iff _ _ _).mpr he
  by_cases hp : α.Perm β
  · obtain ⟨a,b,d,hb,ha,rfl⟩ := he.shape31 h hthird
    exact ⟨a,b,d,hb,ha,rfl,equal_rows h t ha hb hp⟩
  · exact t.cases31_of_distinct h hthird hp

/-- Tom's first table in positive tableau semantics. -/
theorem tom31 : Theorem31 TomNear := by
  intro α β ν h hthird
  exact (near_iff _ _ _).trans (first_table _ _ _ h hthird)

/-- The transposed table including the three c = 1 boundary specializations. -/
theorem tom32_extended : Corollary32Extended TomNear := by
  intro α β ν h hsecond
  exact (near_iff _ _ _).trans (corollary32_reduced first_table _ _ _ h hsecond)

/-- The conjectural classification holds in full in the two known ranges. -/
theorem known_range {α β ν : Row} (h : Legal α β ν)
    (hr : third ν ≤ 1 ∨ second ν ≤ 2) :
    TomNear α β ν ↔ TomCases α β ν := by
  refine ⟨fun he => ?_,all_cases_sufficient h⟩
  rcases hr with h₃|h₂
  · exact Or.inl ((tom31 _ _ _ h h₃).mp he)
  rcases (tom32_extended _ _ _ h h₂).mp he with m|m
  · exact Or.inr (Or.inl m)
  exact Or.inl m.cases31

theorem all_columns_known {α β ν : Row} (h : Legal α β ν)
    (hr : third ν ≤ 1 ∨ second ν ≤ 2) :
    Columns.NearAll α β ν ↔ TomCases α β ν :=
  (Columns.near_iff h.left h.right h.shape).trans (known_range h hr)

theorem target_iff_remaining_shapes : Target ↔
    ∀ α β ν, Legal α β ν → 3 ≤ second ν → 2 ≤ third ν → TomNear α β ν → CasesB α β ν := by
  constructor
  · intro ht α β ν h h₂ h₃ he
    rcases ht α β ν h he with m|m|m
    · have := m.third_le; omega
    · have := m.second_eq; omega
    exact m
  · intro hr α β ν h he
    by_cases hk : third ν ≤ 1 ∨ second ν ≤ 2
    · exact (known_range h hk).mp he
    exact Or.inr (Or.inr (hr α β ν h (by omega) (by omega) he))

/-- Lowest homogeneous part for Durfee rank at least 3. -/
def LeadingComparison : Prop :=
  ∀ α β ν : Row, Composition α → Composition β → Partition ν →
    α.sum = ν.sum → β.sum = ν.sum → Near α β ν → 3 ≤ third ν →
      ∃ u v σ, Descent.Candidate (word β) (word α) u v σ

theorem leading_comparison (hs : Leading.InitialSchur) : LeadingComparison := by
  intro α β ν ha hb hp ea eb h h₃
  have hn : ν ≠ [] := by intro e; simp [e,third] at h₃
  have hv : 0 < ν.sum := by
    cases ν with
    | nil => contradiction
    | cons x xs =>
      have := hp.1 x (by simp)
      rw [List.sum_cons]; omega
  have va : Valid α := ⟨fun e => by simp [e] at ea; omega,ha⟩
  have vb : Valid β := ⟨fun e => by simp [e] at eb; omega,hb⟩
  exact Leading.to_candidate hs va vb hp ((near_iff _ _ _).mpr h) h₃

/-- After the path classification, only terms with exactly three
off-grid factors have to be ruled out. -/
def NoOffTriple : Prop :=
  ∀ c f u v σ p d γ, Descent.Candidate c f u v σ →
    Sumset.Profile (Sumset.fieldA c f) (Sumset.fieldB c f) p d γ →
      ¬ ∃ a, Paths.Term c u v a ∧ Paths.offCount d a = 3

/-- The determinant input remaining from §5. No Schur functions, paths,
or candidate identity enter the statement. The word c supplies only N.
At degree three in the off-grid variables, show that all extremal terms
have the same residue multiset and at least one uses only large off-grid
indices. These are the two consequences of the rank argument we need. -/
def DegreeStep : Prop :=
  ∀ (c : Word) (u v : Row) (d : Nat), 3 ≤ d → d ∣ c.length+1 →
    4 ≤ u.length → u.length = v.length → u.Pairwise (· < ·) → v.Pairwise (· < ·) →
    c.length+1 = (Descent.indices u v).sum →
    (∀ a, Paths.Term c u v a → Paths.offCount d a ≤ 3) →
    (∃ a, Paths.Term c u v a ∧ Paths.offCount d a = 3) →
      Paths.CommonResidues c u v d ∧
      ∃ a, Paths.Term c u v a ∧ 3 ≤ Paths.largeOffCount d a

theorem exclude_triple (step : DegreeStep) : NoOffTriple := by
  intro c f u v σ p d γ h hp triple
  obtain ⟨common,a,ha,hl⟩ :=
    step c u v d hp.d_bound (Nat.dvd_trans hp.d_div hp.p_div) h.rank_four h.square
      h.arms h.legs h.weight (Paths.off_grid_classification h hp).1 triple
  have := Paths.restricted_degree h hp common.uniform ha
  omega

theorem post_period (ht : NoOffTriple) : Sumset.PostPeriodGrid := by
  intro c f u v σ p d γ h hp
  exact Witness.grid_of_terms h
    ((Paths.off_grid_classification h hp).2.2 (ht c f u v σ p d γ h hp))

theorem upper_bound (lead : LeadingComparison) (grid : Sumset.PostPeriodGrid) :
    TheoremA Near := by
  intro α β ν ha hb hν he
  by_cases hs : third ν ≤ 2
  · exact hs
  obtain ⟨hα,hβ⟩ := equal_weights he
  obtain ⟨u,v,σ,h⟩ := lead α β ν ha hb hν hα hβ he (by omega)
  exact False.elim (Sumset.exclude grid _ _ u v σ h)

theorem Matches.pull {α β γ δ x y : Row} (h : Matches γ δ α β)
    (m : Matches γ δ x y) : Matches α β x y := by
  have aux {a b c : Row} (q : b = a ∨ b = a.reverse) (r : b = c ∨ b = c.reverse) :
      a = c ∨ a = c.reverse := by
    rcases q with rfl|e
    · exact r
    rw [e] at r
    rcases r with e'|e'
    · right; rw [← e',List.reverse_reverse]
    · left; simpa only [List.reverse_reverse] using congrArg List.reverse e'
  exact ⟨aux h.1 m.1,aux h.2 m.2⟩

theorem BRows.pull {α β γ δ : Row} {A B C D : Nat} (h : Matches γ δ α β)
    (m : BRows γ δ A B C D) : BRows α β A B C D := by
  rcases m with m|m|m|m|⟨p,q,r,m⟩|⟨p,q,r,m⟩
  · exact Or.inl (h.pull m)
  · exact Or.inr (Or.inl (h.pull m))
  · exact Or.inr (Or.inr (Or.inl (h.pull m)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (h.pull m))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p,q,r,h.pull m⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p,q,r,h.pull m⟩))))

/-- Information on the two long runs in the common-zero case. -/
def RunData (α β : Row) (A B C D : Nat) : Prop :=
  ∃ w f, Endpoints.Ordered α β (Endpoints.reference A B D C) w f ∧
    Endpoints.Comparison w f (Endpoints.reference A B D C) (Endpoints.reference A B C D) ∧
    Endpoints.Oriented w A B D C ∧ Endpoints.Oriented f A B C D

/-- Necessity after normalization. At b = false both pairs of runs are localized. -/
def BRemaining : Prop :=
  ∀ A B C D α β, BParams A B C D → Composition α → Composition β →
    α.sum = (BShape A B C D).sum → β.sum = (BShape A B C D).sum →
    α.length = β.length → Tableaux.Ends.Same α β →
    Tableaux.Ends.Same (transpose α) (transpose β) →
    ∀ b, Cut.Ends (word α) b false → Cut.Ends (word β) b false →
    (b = false → RunData α β A B C D) →
    (b = true → Depth.MixedData α β A B C D) →
    Near α β (BShape A B C D) → BRows α β A B C D

theorem oriented_table (hb : BRemaining) {A B C D : Nat} {α β : Row}
    (hp : BParams A B C D) (va : Valid α) (vb : Valid β)
    (b : Bool) (ea : Cut.Ends (word α) b false) (eb : Cut.Ends (word β) b false)
    (he : TomNear α β (BShape A B C D))
    (hm : b = true → Depth.MixedData α β A B C D) : BRows α β A B C D := by
  have h := (near_iff _ _ _).mp he
  obtain ⟨haS,hbS⟩ := equal_weights h
  have hlen := rank_two_row_count rankTwoFormula va vb hp.2.1
    (Nat.le_trans (by decide) hp.1) hp.2.2.2 h
  obtain ⟨hr,hc⟩ := he.end_pairs hp va.2 vb.2
  have runs : b = false → RunData α β A B C D := by
    rintro rfl
    exact Endpoints.reflection_orbits he hp va.2 vb.2 ea eb
  apply hb A B C D α β hp va.2 vb.2 haS hbS hlen hr _ b ea eb runs hm h
  rcases hc with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact Or.inl ⟨h₂,h₁⟩
  · exact Or.inr ⟨h₂,h₁⟩

theorem pull_dual {A B C D : Nat} {α β : Row} (hp : BParams A B C D)
    (va : Valid α) (vb : Valid β)
    (m : BRows (transpose α) (transpose β) (D+1) (C+1) (B-1) (A-1)) :
    BRows α β A B C D := by
  have u := m.mapTranspose hp.dual
  have hA := hp.2.1
  have hB := hp.1
  simpa only [transpose_transpose va,transpose_transpose vb,Nat.add_sub_cancel,
    Nat.sub_add_cancel (by omega : 1 ≤ A),Nat.sub_add_cancel (by omega : 1 ≤ B)] using u

theorem mixed_table (hb : BRemaining) {A B C D : Nat} {α β : Row}
    (hp : BParams A B C D) (va : Valid α) (vb : Valid β)
    (ea : Cut.Ends (word α) true false) (eb : Cut.Ends (word β) true false)
    (he : TomNear α β (BShape A B C D)) : BRows α β A B C D := by
  rcases Depth.mixed_or_transpose he hp va vb ea eb with h|h
  · exact oriented_table hb hp va vb true ea eb he (fun _ => h)
  · have t := (omegaB hp va vb).mp he
    rw [conjugate_B hp] at t
    exact pull_dual hp va vb (oriented_table hb hp.dual (transpose_valid _) (transpose_valid _)
      true (by simpa using Depth.dual_mixed ea) (by simpa using Depth.dual_mixed eb) t (fun _ => h))

theorem third_table (hb : BRemaining) : TheoremB Near := by
  intro A B C D α β hp hα hβ hαs hβs
  refine ⟨fun he => ?_,fun m => (near_iff _ _ _).mp (Giambelli.six_families hp hα hβ m)⟩
  have hn : 0 < (BShape A B C D).sum := by simp [BShape]; omega
  have va : Valid α := ⟨fun h => by simp [h] at hαs; omega,hα⟩
  have vb : Valid β := ⟨fun h => by simp [h] at hβs; omega,hβ⟩
  have t := (near_iff _ _ _).mpr he
  rcases t.endpoint_cases hp hα hβ with ⟨w,f,hw,hf,p,q⟩|⟨p,q⟩|⟨p,q⟩
  · have m : Matches (decode w) (decode f) α β := by
      constructor
      · rcases hw with rfl|rfl <;> simp [decode_reverse,decode_word va]
      · rcases hf with rfl|rfl <;> simp [decode_reverse,decode_word vb]
    exact BRows.pull m (mixed_table hb hp (decode_valid _) (decode_valid _)
      (by simpa using p) (by simpa using q) ((tom_reversals hα hβ m).mpr t))
  · exact oriented_table hb hp va vb false p q t (by simp)
  · have tt := (omegaB hp va vb).mp t
    rw [conjugate_B hp] at tt
    have m := oriented_table hb hp.dual (transpose_valid _) (transpose_valid _) false
      (by simpa using p) (by simpa using q) tt (by simp)
    exact pull_dual hp va vb m

theorem reduce_remaining (lead : Leading.InitialSchur) (step : DegreeStep)
    (hb : BRemaining) : Target :=
  target_iff.mpr (combine Near first_table (corollary32_reduced first_table)
    (upper_bound (leading_comparison lead) (post_period (exclude_triple step))) (third_table hb))

end Tom41
