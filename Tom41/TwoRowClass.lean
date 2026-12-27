import Tom41.TwoRowSchur
import Tom41.Support
/-!
# Necessity, with no restriction on ν, for two-row ribbons
Order the two rows independently by reversal. The two-row identity
implies that a step from i to i+1 adds a nonzero straight series.
The largest multiplicity of the least letter identifies the first step.
A binary content forces the target to have at most two rows.
-/
namespace Tom41.Tableaux
open Diagram

def R (n i : Nat) (w : Row) := coeff ribbon [i,n-i] w

theorem step_R {n i : Nat} (hi : 0 < i) (h : 2*(i+1) ≤ n) (w : Row) :
    R n (i+1) w = R n i w + coeff straight [n-(i+1),i+1] w := by
  have e := two_row_identity (b:=i+1) (a:=n-(i+1)) (by omega) (by omega) w
  rw [show n-(i+1)+1=n-i by omega,show i+1-1=i by omega] at e
  exact e

theorem steps_R {n i j : Nat} (hi : 0 < i) (hij : i ≤ j) (h : 2*j ≤ n) (w : Row) :
    R n i w ≤ R n j w ∧ (n-(i+1) < w.count 0 → R n i w = R n j w) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i = j+1
    · subst i; exact ⟨Nat.le_refl _, fun _ => rfl⟩
    obtain ⟨hle,heq⟩ := ih (by omega) (by omega)
    rw [step_R (by omega) h]
    refine ⟨by omega,?_⟩
    intro hw
    have hz : coeff straight [n-(j+1),j+1] w = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hp
      have sh : Partition [n-(j+1),j+1] := by
        simp [Partition,Composition,List.pairwise_cons]; omega
      have he' := (support_bounds sh hp).1
      simp at he'
      omega
    rw [hz,Nat.add_zero,heq hw]

theorem strict_R {n i j : Nat} (hi : 0 < i) (hij : i < j) (h : 2*j ≤ n) :
    R n i (canonical [n-(i+1),i+1] 0).flatten <
    R n j (canonical [n-(i+1),i+1] 0).flatten := by
  have p := nonzero straight [n-(i+1),i+1]
  have he := step_R (n:=n) hi (by omega) (canonical [n-(i+1),i+1] 0).flatten
  have he' := (steps_R (i:=i+1) (by omega) hij h (canonical [n-(i+1),i+1] 0).flatten).1
  omega

theorem ordered_class {n i j : Nat} {ν : Row} (hs : Partition ν) (hn : ν.sum = n)
    (hj : 0 < j) (hj' : 2*j ≤ n) (hi : 0 < i) (hi' : 2*i ≤ n)
    (he : ∀ w, R n i w = R n j w + coeff straight ν w) :
    i = j+1 ∧ ν = [n-(j+1),j+1] := by
  have hp := nonzero straight ν
  have heν := he (canonical ν 0).flatten
  have hji : j < i := by
    apply Nat.lt_of_not_ge
    intro hl
    have := (steps_R hi hl hj' (canonical ν 0).flatten).1
    omega
  have bound : ν.headD 0 ≤ n-(j+1) := by
    apply Nat.le_of_not_gt
    intro hg
    have h := (steps_R hj (by omega : j ≤ i) hi' (canonical ν 0).flatten).2
      (by rw [canonical_head];exact hg)
    omega
  have hw : 0 < coeff straight ν (canonical [n-(j+1),j+1] 0).flatten := by
    have h := strict_R hj hji hi'
    have := he (canonical [n-(j+1),j+1] 0).flatten
    omega
  obtain ⟨low,hh⟩ := support_bounds hs hw
  rw [canonical_head] at low
  have hl : ν.length ≤ 2 := hh 2 (by
    intro x hx
    simp [canonical,List.mem_replicate] at hx
    omega)
  have hν : ν = [n-(j+1),j+1] := by
    match ν with
    | [] | [_] | [_,_] | _::_::_::_ =>
      simp at bound low hn hl ⊢
      all_goals omega
  refine ⟨?_,hν⟩
  subst ν
  apply Nat.le_antisymm _ hji
  apply Nat.le_of_not_gt
  intro hj1
  have h := strict_R (i:=j+1) (by omega) hj1 hi'
  rw [step_R (n:=n) hj (by omega), he] at h
  exact Nat.lt_irrefl _ h

def EitherOrder (u : Row) (n i : Nat) : Prop :=
  u = [i,n-i] ∨ u = [n-i,i]

theorem normalize_pair {u : Row} {n : Nat} (hu : Composition u)
    (hs : u.sum = n) (hl : u.length = 2) :
    ∃ i, 0 < i ∧ 2*i ≤ n ∧ EitherOrder u n i ∧ ∀ w, coeff ribbon u w = R n i w := by
  match u with
  | [] | [_] | _::_::_::_ => simp at hl
  | [a,b] =>
    have ha := hu a (by simp)
    have hb := hu b (by simp)
    simp at hs
    by_cases h : a ≤ b
    · refine ⟨a,ha,by omega,Or.inl ?_,?_⟩
      · rw [show n-a=b by omega]
      · intro w; unfold R; rw [show n-a=b by omega]
    · refine ⟨b,hb,by omega,Or.inr ?_,?_⟩
      · rw [show n-b=a by omega]
      · intro w; unfold R; rw [show n-b=a by omega]; exact reverse_two_rows ha hb w

/-- Complete unconditional classification for R = 2, all weights. -/
theorem two_row_classification {α β ν : Row} (h : Legal α β ν) (hl : α.length = 2) :
    TomNear α β ν ↔ ∃ a b : Nat, 2 ≤ b ∧ b ≤ a ∧ ν = [a,b] ∧
      Matches α β [b,a] [b-1,a+1] := by
  constructor
  · intro e
    obtain ⟨i,hi,hii,ma,ea⟩ := normalize_pair h.left h.left_size hl
    obtain ⟨j,hj,hjj,mb,eb⟩ := normalize_pair h.right h.right_size (h.len_eq.symm.trans hl)
    have he := (near_iff _ _ _).mp e
    have hr : ∀ w, R ν.sum i w = R ν.sum j w + coeff straight ν w := by
      intro w; rw [← ea, ← eb]; exact he w
    obtain ⟨rfl',hs⟩ := ordered_class h.shape rfl hj hjj hi hii hr
    subst i
    refine ⟨ν.sum-(j+1),j+1,by omega,by omega,hs,ma,?_⟩
    rw [show j+1-1=j by omega,show ν.sum-(j+1)+1=ν.sum-j by omega]
    exact mb
  · rintro ⟨a,b,hb,hab,rfl,hm⟩
    exact tom_two_rows_oriented hb hab hm

theorem conjecture41_at_most_two {α β ν : Row} (h : Legal α β ν)
    (hl : α.length ≤ 2) (e : TomNear α β ν) : TomCases α β ν := by
  have hh := h.two_rows (fun he => by
    subst β; exact no_self _ _ ((near_iff _ _ _).mp e))
  obtain ⟨a,b,hb,hab,hν,hm⟩ := (two_row_classification h (by omega)).mp e
  exact Or.inl ⟨a,b,0,hb,hab,hν,Or.inl hm⟩

end Tom41.Tableaux
