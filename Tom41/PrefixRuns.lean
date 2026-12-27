import Tom41.PrefixProbe

/-! # Extracting and reassembling maximal runs from row partitions -/
namespace Tom41.Prefix
open Cut Depth

variable {w f s t u v : Word} {i j n : Nat}

def runs (w : Word) : List Nat :=
  ((decode w).filter (1 < ·)).map Nat.pred

theorem runs_perm (h : (decode w).Perm (decode f)) : (runs w).Perm (runs f) :=
  (h.filter _).map _

theorem runs_split (w f : Word) :
    runs (w ++ true::f) = runs w ++ runs f := by
  have he : decode (w++true::f) = decode w ++ decode f := by
    have hv : Valid (decode w ++ decode f) :=
      ⟨by simp [(decode_valid w).1],by
        intro n hn
        rcases List.mem_append.mp hn with e|e
        · exact (decode_valid w).2 _ e
        · exact (decode_valid f).2 _ e⟩
    rw [←decode_word hv,word_append (decode_valid w).1 (decode_valid f).1,word_decode,word_decode]
  simp only [runs,he,List.filter_append,List.map_append]

theorem runs_pre (i : Nat) (w : Word) : runs (O i ++ w) = runs w := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show O (i+1)=true::O i from List.replicate_succ,List.cons_append]
    simpa only [List.nil_append,show runs []=[] by rfl,ih] using (runs_split [] (O i ++ w))

theorem runs_mid (w f : Word) (hi : 0 < i) :
    runs (w ++ O i ++ f) = runs w ++ runs f := by
  cases i with
  | zero => omega
  | succ i =>
    rw [List.append_assoc,show O (i+1)=true::O i from List.replicate_succ,
      List.cons_append,runs_split,runs_pre]

theorem runs_z (hi : 0 < i) : runs (Z i) = [i] := by
  have h := decode_zeros (w:=[]) (a:=1) (r:=[]) rfl i
  rw [List.append_nil,Nat.add_comm] at h
  simp [runs,Z,h,hi]

theorem runs_rev (w : Word) : runs w.reverse = (runs w).reverse := by
  simp only [runs,decode_reverse,List.filter_reverse,List.map_reverse]

theorem runs_cons {t : Word} (ht : 0 < runLength true t) (s : Word) :
    runs (s++t) = runs s ++ runs t := by
  obtain ⟨u,hu⟩ := head_of_run (n:=1) ht
  rw [hu,runs_pre]
  exact runs_split s u

theorem runs_snoc {s : Word} (hs : 0 < runLength true s.reverse) (t : Word) :
    runs (s++t) = runs s ++ runs t := by
  apply List.reverse_inj.mp
  rw [←runs_rev,List.reverse_append,runs_cons hs,runs_rev,runs_rev,List.reverse_append]

theorem all_of_none {b : Bool} (h : (!b) ∉ w) : w = List.replicate w.length b :=
  List.eq_replicate_of_mem (by intro a ha;cases a <;> cases b <;> simp_all)

theorem runs_total (w : Word) : (runs w).sum = w.count false := by
  induction hlen : w.length using Nat.strongRecOn generalizing w with
  | ind k ih =>
    by_cases h : true ∈ w
    · have he := run_spec (b:=false) h
      change w = Z (runLength false w) ++ true::next false w at he
      have hl := congrArg List.length he
      simp only [Z,List.length_append,List.length_cons,List.length_replicate] at hl
      have hh := ih (next false w).length (by omega) (next false w) rfl
      conv => lhs; rw [he,runs_split,List.sum_append,hh]
      conv => rhs; rw [he]
      cases hm : runLength false w with
      | zero => simp [Z,show runs []=[] by rfl]
      | succ r => rw [runs_z (by omega)];simp [Z]
    · have e := all_of_none (b:=false) h
      change w=Z w.length at e
      rw [e]
      cases w.length with
      | zero => rfl
      | succ n => rw [runs_z (by omega)];simp [Z]

theorem only_run (h : runs w = [i]) : ∃ a b, w = O a ++ Z i ++ O b := by
  have he : false ∈ w := by
    by_cases hm : false ∈ w
    · exact hm
    have e := all_of_none (b:=true) hm
    change w = O w.length at e
    have : runs w = [] := by
      rw [e,←List.append_nil (O w.length),runs_pre]
      rfl
    simp [h] at this
  have ew := run_spec (b:=true) he
  change w=O (runLength true w) ++ false::next true w at ew
  rw [ew,runs_pre] at h
  let t := false::next true w
  have ht : 0 < runLength false t := by unfold t;rw [run_cons];omega
  change runs t = [i] at h
  refine ⟨runLength true w,?_,?_⟩
  · exact (t.length-i)
  rw [List.append_assoc]
  refine ew.trans (congrArg (O (runLength true w) ++ ·) ?_)
  change t=Z i ++ O (t.length-i)
  by_cases hh : true ∈ t
  · have et := run_spec (b:=false) hh
    change t=Z (runLength false t) ++ true::next false t at et
    rw [et,runs_split,runs_z ht] at h
    simp only [List.cons_append,List.nil_append,List.cons.injEq] at h
    have hs := runs_total (next false t)
    rw [h.2,List.sum_nil] at hs
    have hz := all_of_none (b:=true) (w:=next false t) (by
      intro hem;have := List.count_pos_iff.mpr hem;change 0 < List.count false _ at this;omega)
    have hl := congrArg List.length et
    simp only [Z,List.length_append,List.length_replicate,List.length_cons] at hl
    change next false t = O (next false t).length at hz
    rw [show t.length-i=(next false t).length+1 by omega,show O ((next false t).length+1) =
      true::O (next false t).length from List.replicate_succ,←hz,←h.1]
    exact et
  · have hz := all_of_none (b:=false) hh
    rw [hz,runs_z (by have := run_bound false t;have := List.count_le_length (a:=false) (l:=t);omega)] at h
    simp only [List.cons.injEq,and_true] at h
    rw [←h,Nat.sub_self,show O 0=[] by rfl,List.append_nil]
    exact hz

theorem join (ew : w=s++u) (ef : w=v++t) (h : s.length + t.length ≤ w.length) :
    ∃ m, w=s++m++t := by
  rcases List.append_eq_append_iff.mp (ew.symm.trans ef) with ⟨m,hm,_⟩|⟨m,hm,_⟩
  · exact ⟨m,by rw [ef,hm]⟩
  · have h' := congrArg List.length ef
    rw [hm,List.length_append] at h
    rw [List.length_append] at h'
    have he : m=[] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨[],by rw [hm,he,List.append_nil,List.append_nil,ef]⟩

end Tom41.Prefix
