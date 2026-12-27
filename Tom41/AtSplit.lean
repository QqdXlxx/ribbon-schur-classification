import Tom41.AtRun
import Tom41.AtAxis
import Tom41.AtPath
import Tom41.AtFamily

/-! Strip the longest common suffix at the first disagreement B+C.
The two remaining words have identical letter counts, and the first
different reversed letters determine which terminal zero run is nonempty. -/
namespace Tom41.At
open Cut Depth Prefix Endpoints Tableaux Tom41.Mixed

private theorem next_bit (Q X Y : Word) (h : X ≠ []) :
    bit (Q ++ X ++ Y) (Q.length+1) = if first X then 1 else 0 := by
  rw [List.append_assoc,bit,ite_eq_right (by omega),
    List.getElem?_append_right (by omega),show Q.length+1-1-Q.length=0 by omega]
  cases X with
  | nil => contradiction
  | cons b xs => cases b <;> rfl

private theorem opposite_runs {X Y : Word} (hx : X ≠ []) (hy : Y ≠ [])
    (hne : first X ≠ first Y) :
    runLength false X = 0 ∧ 0 < runLength false Y ∨
    runLength false Y = 0 ∧ 0 < runLength false X := by
  have h := run_pos_iff false X
  have g := run_pos_iff false Y
  cases a : first X <;> cases b : first Y <;> grind

theorem split {α β : Row} {A B C D k : Nat} {w f s t : Word}
    (hp : BParams A B C D) (m : Depth.Mixed α β A B C D w f k)
    (hw : w.count true=f.count true) (hi : w.count true<B+C+D) (hj : D<w.count true)
    (hk : k=B+C) (ew : w=preL C (B-1) ++ true::s) (ef : f=preL C (B-1) ++ false::t) :
    ∃ S T Q : Word, w=preL C (B-1) ++ S ++ Q.reverse ∧
      f=preL C (B-1) ++ T ++ Q.reverse ∧
      S.count true=T.count true ∧ S.count false=T.count false ∧
      D-C≤runLength true S ∧ 0<runLength false T ∧ false ∈ S ∧ true ∈ T ∧
      first S.reverse≠first T.reverse ∧ B+C≤Q.length ∧ B-1≤Q.count false ∧ C≤Q.count true ∧
      Options (runLength false T) (q w) (A-B) (Q.count false-(B-1)) (Q.count true-C)
        (runLength false S.reverse) (runLength false T.reverse) := by
  have h := left_of hp m
  have same (i : Nat) (hi : 0<i) (hi' : i≤B+C) :
      bit w.reverse i=bit f.reverse i := by
    by_cases he : i=B+C
    · exact he.symm ▸ m.bit_rev
    exact Classical.byContradiction (fun hn => m.first i hi (by omega) (Or.inr hn))
  have len : (true::s).length=(false::t).length := by
    have e := m.comparison.fw
    simp only [ew,ef,List.length_append] at e
    omega
  obtain ⟨Q,S,T,es,et,ns,nt,ne⟩ := trim len (by simp)
  have es' : w=preL C (B-1) ++ S ++ Q.reverse := by simp only [ew,es,List.append_assoc]
  have et' : f=preL C (B-1) ++ T ++ Q.reverse := by simp only [ef,et,List.append_assoc]
  have hs : 0<runLength true S :=
    (run_pos_iff _ _).mpr ⟨ns,by rw [←first_append Q.reverse ns,←es];rfl⟩
  have ht : 0<runLength false T :=
    (run_pos_iff _ _).mpr ⟨nt,by rw [←first_append Q.reverse nt,←et];rfl⟩
  have ct : S.count true=T.count true := by
    have e := hw
    rw [es',et'] at e
    simp only [List.count_append] at e
    omega
  have cf : S.count false=T.count false := by
    rw [es,et,List.length_append,List.length_append] at len
    have := word_total S
    have := word_total T
    omega
  have ms : false ∈ S := by
    rw [←List.count_pos_iff,cf]
    exact Nat.lt_of_lt_of_le ht (run_bound _ _)
  have mt : true ∈ T := by
    rw [←List.count_pos_iff,←ct]
    exact Nat.lt_of_lt_of_le hs (run_bound _ _)
  have run := long_run h ew ef same
  rw [es,run_append (b:=true) ms] at run
  have nrs : S.reverse≠[] := by simpa
  have nrt : T.reverse≠[] := by simpa
  have ql : B+C≤Q.length := by
    by_cases ge : B+C≤Q.length
    · exact ge
    have e := same (Q.length+1) (by omega) (by omega)
    simp only [es',et',List.reverse_append,List.reverse_reverse,List.append_assoc] at e
    rw [←List.append_assoc Q S.reverse,←List.append_assoc Q T.reverse,
      next_bit _ _ _ nrs,next_bit _ _ _ nrt] at e
    cases a : first S.reverse <;> cases b : first T.reverse <;> grind
  obtain ⟨qf,qt,g⟩ := axis h.toFrame hw hi hj es' et' hs ht ms mt ne
  refine ⟨S,T,Q,es',et',ct,cf,run,ht,ms,mt,ne,ql,qf,qt,?_⟩
  apply possibilities ht m.q_pos _ (opposite_runs nrs nrt ne)
  · intro x hx
    simp only [g x hx,show Q.count true-C=0 ↔ Q.count true=C by omega]
  · have := word_total Q
    have := hp.1
    omega

end Tom41.At
