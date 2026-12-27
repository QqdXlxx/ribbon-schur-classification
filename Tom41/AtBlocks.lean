import Tom41.AtAxis
import Tom41.AtPath

namespace Tom41.At
open Cut Depth Prefix Tom41.Mixed

variable {w f S T Q : Word} {B C b i j g : Nat}

theorem solid {c : Bool} {u : Word} (h : u.count (!c)=0) :
    u=List.replicate (u.count c) c := by
  have e : (!c) ∉ u := by intro t;have := List.count_pos_iff.mpr t;omega
  have v : u.count c = u.length := by
    have := word_total u
    cases c <;> simp at h ⊢ <;> omega
  rw [v];exact all_of_none e

theorem starts_all (h : S.count true ≤ runLength true S) :
    S=O (S.count true) ++ Z (S.count false) := by
  obtain ⟨u,e⟩ := head_of_run h
  have g := congrArg (List.count true) e
  have r := congrArg (List.count false) e
  simp [List.count_replicate] at g r
  have t := solid (c:=false) (u:=u) (by simp;omega)
  unfold O Z
  rw [r,←t];exact e

theorem starts_all' (h : T.count false ≤ runLength false T) :
    T=Z (T.count false) ++ O (T.count true) := by
  obtain ⟨u,e⟩ := head_of_run h
  have g := congrArg (List.count true) e
  have r := congrArg (List.count false) e
  simp [List.count_replicate] at g r
  have t := solid (c:=true) (u:=u) (by simp;omega)
  unfold O Z
  rw [g,←t];exact e

theorem split_zeros (h : true ∈ Q) :
    ∃ u, Q=Z (runLength false Q) ++ u ++ Z (runLength false Q.reverse) := by
  have e := run_spec (b:=false) h
  change Q=Z (runLength false Q) ++ true::next false Q at e
  let v := (next false Q).reverse
  have er : Q.reverse=v++true::Z (runLength false Q) := by
    conv => lhs; rw [e]
    simp [v,Z,List.append_assoc]
  by_cases t : true ∈ v
  · have r := run_spec (b:=false) t
    change v=Z (runLength false v) ++ true::next false v at r
    have ht : runLength false Q.reverse=runLength false v := by rw [er,run_append t]
    refine ⟨true::(true::next false v).reverse,?_⟩
    have eq : next false Q = (true::next false v).reverse ++ Z (runLength false v) := by
      simpa [Z,v] using congrArg List.reverse r
    rw [ht,List.append_assoc,List.cons_append,←eq];exact e
  have r := all_of_none (b:=false) t
  have ht : runLength false Q.reverse=v.length := by rw [er,r,List.length_replicate];exact run_fixed false _ _
  have eq : next false Q = Z v.length := by simpa [Z,v] using congrArg List.reverse r
  refine ⟨[true],?_⟩
  rw [ht,List.append_assoc,List.singleton_append,←eq];exact e

theorem zero_ends (h : true ∈ Q) :
    runLength false Q + runLength false Q.reverse ≤ Q.count false ∧
    (runLength false Q + runLength false Q.reverse = Q.count false →
      Q=Z (runLength false Q) ++ O (Q.count true) ++ Z (runLength false Q.reverse)) := by
  obtain ⟨u,hu⟩ := split_zeros h
  have g := congrArg (List.count true) hu
  have r := congrArg (List.count false) hu
  simp [Z,List.count_replicate] at g r
  refine ⟨by omega,fun he => ?_⟩
  have t := solid (c:=true) (u:=u) (by simp;omega)
  unfold O
  rw [g,←t];exact hu

theorem le_total {l : List Nat} (h : i∈l) : i≤l.sum := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with rfl|e
    · omega
    · have := ih e;omega

theorem runs_piece (ew : w=preL C (B-1) ++ S ++ Q.reverse)
    (ef : f=preL C (B-1) ++ T ++ Q.reverse) (hr : (decode w).Perm (decode f))
    (hB : 2 ≤ B) (hs : 0 < runLength true S) (hT : true ∈ T) (hQ : true ∈ Q)
    (hg : runLength false Q.reverse=g) :
    ((B-1)::runs (S++Z g)).Perm ((B-1+runLength false T)::runs (next false T++Z g)) := by
  have e := run_spec (b:=false) hT
  change T=Z (runLength false T) ++ true::next false T at e
  have u := run_spec (b:=false) (w:=Q.reverse) (by simpa)
  rw [hg] at u
  change Q.reverse=Z g ++ true::next false Q.reverse at u
  have p := runs_perm hr
  rw [ew,ef,u,←List.append_assoc,←List.append_assoc (preL C (B-1) ++ T),
    runs_split,runs_split,List.perm_append_right_iff] at p
  unfold preL at p
  have ht : 0<runLength true (S++Z g) := by
    obtain ⟨t,et⟩ := head_of_run (n:=1) hs
    rw [et,List.append_assoc,run_rep];omega
  rw [List.append_assoc _ S (Z g),runs_cons ht, runs_pre,runs_z (by omega : 0<B-1)] at p
  conv at p => rhs;rw [e,←List.append_assoc,List.append_assoc (List.replicate C true),
    List.replicate_append_replicate,List.append_assoc _ _ (Z g),List.cons_append,
    runs_split,runs_pre,runs_z (by omega : 0<B-1+runLength false T)]
  exact p

theorem bound_run (h : true ∈ S) (hm : i ∈ runs (S++Z g)) :
    i = runLength false S.reverse + g ∨ i + runLength false S.reverse ≤ S.count false := by
  have e := run_spec (b:=false) (w:=S.reverse) (by simpa)
  change S.reverse=Z (runLength false S.reverse) ++ true::next false S.reverse at e
  have hu := congrArg (List.count false) e
  simp [Z] at hu
  have h' : i ∈ runs (S++Z g).reverse := by rw [runs_rev];simpa
  unfold Z at h' e
  rw [List.reverse_append,e,←List.append_assoc,List.reverse_replicate,
    List.replicate_append_replicate,runs_split,List.mem_append] at h'
  rcases h' with t|t
  · by_cases ht : g+runLength false S.reverse=0
    · simp [ht,show runs []=[] by rfl] at t
    rw [runs_z (by omega),List.mem_singleton] at t;omega
  have v := le_total t
  rw [runs_total] at v;omega

theorem trailing (ew : w=preL C (B-1) ++ (O i ++ Z j) ++ Q.reverse)
    (ef : f=preL C (B-1) ++ T ++ Q.reverse) (hr : (decode w).Perm (decode f))
    (hB : 2 ≤ B) (hi : 0<i) (hj : 0<j) (hT : 0<runLength true T.reverse)
    (hQ : true∈Q) (hg : runLength false Q.reverse=g) (gp : 0<g) : g=B-1 := by
  have u := run_spec (b:=false) (w:=Q.reverse) (by simpa)
  rw [hg] at u
  change Q.reverse=Z g ++ true::next false Q.reverse at u
  have p := runs_perm hr
  rw [ew,ef,u,←List.append_assoc,←List.append_assoc (preL C (B-1) ++ T),
    runs_split,runs_split,List.perm_append_right_iff] at p
  have ht : 0 < runLength true (preL C (B-1) ++ T).reverse := by
    rw [List.reverse_append]
    obtain ⟨v,ev⟩ := head_of_run (n:=1) hT
    rw [ev,List.append_assoc,run_rep];omega
  rw [runs_snoc ht,runs_z gp] at p
  have mem := p.mem_iff.mpr (show g ∈ runs (preL C (B-1) ++ T) ++ [g] by simp)
  unfold preL Z at mem
  rw [←List.append_assoc,List.append_assoc _ _ (List.replicate g false),
      List.replicate_append_replicate,runs_mid _ _ hi,runs_pre,runs_z (by omega),
      runs_z (by omega)] at mem
  simp at mem;omega

theorem r_eq (h : S.count true ≤ runLength true S) (hs : 0 < S.count true) :
    runLength false S.reverse = S.count false := by
  have h₁ := starts_all h
  conv => lhs;rw [h₁,List.reverse_append,List.reverse_replicate,List.reverse_replicate]
  apply run_start
  · rfl
  rw [show (!false)=true by decide]
  simpa [runLength] using hs
end Tom41.At
