import Tom41.PrefixRuns

/-! # Words with three maximal runs of each letter -/
namespace Tom41.Prefix
open Cut Depth Tom41.Mixed

variable {w f s t : Word} {i j k l n m r : Nat}

def three (i j k l n m : Nat) : Word := O i ++ Z j ++ O k ++ Z l ++ O n ++ Z m

theorem runs_three (i : Nat) (hj : 0 < j) (hk : 0 < k)
    (hl : 0 < l) (hn : 0 < n) (hm : 0 < m) :
    runs (three i j k l n m) = [j,l,m] := by
  rw [three,runs_mid _ _ hn,runs_mid _ _ hk,runs_pre,runs_z hj,runs_z hl,runs_z hm]
  rfl

theorem bit_three (e : w = three i j k l n m) (hr : 0 < r)
    (hr' : r ≤ i+j+k+l+n+m) :
    bit w r = 1 ↔ r ≤ i ∨ i+j < r ∧ r ≤ i+j+k ∨ i+j+k+l < r ∧ r ≤ i+j+k+l+n := by
  unfold three at e
  by_cases hr₁ : r ≤ i
  · have h := bit_block (w:=w) (c:=true) (i:=r) (n:=i) (s:=[]) (t:=Z j++O k++Z l++O n++Z m)
      (by rw [e];simp [List.append_assoc]) hr (by simpa)
    exact iff_of_true h (by omega)
  by_cases hr₂ : r ≤ i+j
  · have h := bit_block (w:=w) (c:=false) (i:=r) (n:=j) (s:=O i) (t:=O k++Z l++O n++Z m)
      (by rw [e];simp [List.append_assoc]) (by simp [O];omega) (by simpa [O])
    rw [h];simp;omega
  by_cases hr₃ : r ≤ i+j+k
  · have h := bit_block (w:=w) (c:=true) (i:=r) (n:=k) (s:=O i++Z j) (t:=Z l++O n++Z m)
      (by rw [e];simp [List.append_assoc]) (by simp [O,Z];omega) (by simpa [O,Z])
    exact iff_of_true h (by omega)
  by_cases hr₄ : r ≤ i+j+k+l
  · have h := bit_block (w:=w) (c:=false) (i:=r) (n:=l) (s:=O i++Z j++O k) (t:=O n++Z m)
      (by rw [e];simp [List.append_assoc]) (by simp [O,Z];omega) (by simp [O,Z];omega)
    rw [h];simp;omega
  by_cases hr₅ : r ≤ i+j+k+l+n
  · have h := bit_block (w:=w) (c:=true) (i:=r) (n:=n) (s:=O i++Z j++O k++Z l) (t:=Z m)
      e (by simp [O,Z];omega) (by simp [O,Z];omega)
    exact iff_of_true h (by omega)
  · have h := bit_block (w:=w) (c:=false) (i:=r) (n:=m) (s:=O i++Z j++O k++Z l++O n) (t:=[])
      (by rw [e,List.append_nil]) (by simp [O,Z];omega) (by simp [O,Z];omega)
    rw [h];simp;omega

theorem fall_three (e : w = three i j k l n m)
    (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hn : 0 < n) (_hm : 0 < m)
    (hr : 0 < r) (hr' : r < i+j+k+l+n+m) :
    fall w r = if r=i ∨ r=i+j+k ∨ r=i+j+k+l+n then 1 else 0 := by
  have h₁ := bit_three e hr (by omega)
  have h₂ := bit_three (r:=r+1) e (by omega) hr'
  rw [fall]
  rcases bit_bool w r with h|h <;> rcases bit_bool w (r+1) with g|g <;>
    rw [h,g] <;> split <;> omega

theorem left_run (e : w=O i ++ Z j ++ s) (hs : true ∈ s) :
    ∃ t, w=O i ++ Z (j+runLength false s) ++ true::t := by
  have h := run_spec (b:=false) hs
  change s=Z (runLength false s) ++ true::next false s at h
  exact ⟨next false s,by
    rw [e,List.append_assoc,List.append_assoc,show Z (j+runLength false s)=
      Z j ++ Z (runLength false s) from List.replicate_append_replicate.symm,List.append_assoc,←h]⟩

theorem right_run (e : w.reverse=Z j ++ O i ++ s) (hs : false ∈ s) :
    ∃ t, w=(t++[false]) ++ (O (i+runLength true s) ++ Z j) := by
  have h := run_spec (b:=true) hs
  change s=O (runLength true s) ++ false::next true s at h
  refine ⟨(next true s).reverse,?_⟩
  have hw : w.reverse=Z j ++ O (i+runLength true s) ++ false::next true s := by
    rw [e,List.append_assoc,List.append_assoc,show O (i+runLength true s)=
      O i ++ O (runLength true s) from List.replicate_append_replicate.symm,List.append_assoc,←h]
  simpa only [O,Z,List.reverse_reverse,List.reverse_append,List.reverse_replicate,List.reverse_cons] using
    congrArg List.reverse hw

theorem recover_three (e : w=O i ++ Z j ++ true::s)
    (e' : w=(t++[false]) ++ (O n ++ Z m))
    (h : w.length=i+j+k+l+n+m) (hj : 0 < j) (hk : 0 < k)
    (hl : 0 < l) (hn : 0 < n) (hm : 0 < m)
    (hr : (runs w).Perm [j,l,m]) :
    w=three i j k l n m := by
  obtain ⟨z,hz⟩ := join e e' (by simp [O,Z];omega)
  have hℓ := congrArg List.length hz
  simp only [O,Z,List.length_append,List.length_replicate] at hℓ
  have hzp : 0 < z.length := by omega
  have h₁ : z ++ (O n ++ Z m) = true::s := by
    rw [List.append_assoc (O i ++ Z j)] at hz
    exact (List.append_right_inj _).mp (hz.symm.trans e)
  have h₂ : z.reverse ++ (O i ++ Z j).reverse = false::t.reverse := by
    have he := (List.append_left_inj _).mp (hz.symm.trans e')
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.singleton_append] using congrArg List.reverse he
  have hzt : 0 < runLength true z := by
    cases z with
    | nil => simp at hzp
    | cons c z => rw [List.cons_append,List.cons.injEq] at h₁;rw [h₁.1,run_cons];omega
  have hzf : 0 < runLength false z.reverse := by
    have hℓ' : 0 < z.reverse.length := by simpa
    generalize z.reverse=u at *
    cases u with
    | nil => simp at hℓ'
    | cons c u => rw [List.cons_append,List.cons.injEq] at h₂;rw [h₂.1,run_cons];omega
  rw [hz,←List.append_assoc,runs_mid _ _ hn,runs_cons hzt,runs_pre,runs_z hj,runs_z hm] at hr
  change (j::(runs z ++ [m])).Perm (j::([l]++[m])) at hr
  have hz' := ((List.perm_append_right_iff _).mp hr.cons_inv).eq_singleton
  obtain ⟨a,b,hab⟩ := only_run hz'
  have hb : b=0 := by
    rw [hab,List.reverse_append,List.reverse_replicate] at hzf
    have hh := prefix_right hzf
    rw [run_rep] at hh
    omega
  subst b
  rw [show O 0=[] by rfl,List.append_nil] at hab
  rw [hab,List.length_append,List.length_replicate,List.length_replicate] at hℓ
  rw [hz,hab,show a=k by omega,three]
  simp only [List.append_assoc]

end Tom41.Prefix
