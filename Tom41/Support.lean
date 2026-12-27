import Tom41.Tableaux
import Tom41.Classification

/-! # Support of a straight tableau series
The top letter is indexed by zero in the coefficient algorithm. It can
occur at most as often as there are boxes in the first row. -/
namespace Tom41.Tableaux
open Diagram

theorem row_index_le {t : Grid} (hs : Partition (t.map List.length))
    (hc : ColStrict straight t) {i j x : Nat} {r : Row}
    (hr : t[i]? = some r) (hx : r[j]? = some x) : i ≤ x := by
  induction i generalizing r x with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    obtain ⟨hi,hr'⟩ := List.getElem?_eq_some_iff.mp hr
    have h : i < t.length := by omega
    have hle := List.pairwise_iff_getElem.mp hs.2 i (i+1)
      (by simpa using h) (by simpa using hi) (by omega)
    simp only [List.getElem_map,hr'] at hle
    have hj := (List.getElem?_eq_some_iff.mp hx).choose
    have hj' : j < t[i].length := by omega
    have hu := List.getElem?_eq_getElem h
    have hy := List.getElem?_eq_getElem hj'
    have hlt := hc i _ _ hu hr j _ _ hy (by simpa [offset] using hx)
    exact Nat.lt_of_le_of_lt (ih hu hy) hlt

theorem support_bounds {ν w : Row} (hs : Partition ν) (h : 0 < coeff straight ν w) :
    w.count 0 ≤ ν.headD 0 ∧ (∀ n, (∀ x ∈ w, x < n) → ν.length ≤ n) := by
  obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp h)
  obtain ⟨⟨rfl,hp⟩,_,hc⟩ := ((fillings_spec _ _ _).2 t).mp ht
  constructor
  · rw [← hp.count_eq 0]
    cases t with
    | nil => simp
    | cons u us =>
      have hn : 0 ∉ us.flatten := by
        intro hmem
        obtain ⟨r,hr,hx⟩ := List.mem_flatten.mp hmem
        obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hr
        obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hx
        have := row_index_le (i:=i+1) hs hc (by simpa using hi) hj
        omega
      simp only [List.flatten_cons, List.count_append, List.count_eq_zero_of_not_mem hn,
        Nat.add_zero, List.map_cons, List.headD_cons]
      exact List.count_le_length
  · intro n hn
    rw [List.length_map]
    apply Nat.le_of_not_gt
    intro hh
    have hr := List.getElem?_eq_getElem hh
    have hw := hs.1 _ (List.mem_map_of_mem (f:=List.length) (List.mem_of_getElem? hr))
    have hx := List.getElem?_eq_getElem hw
    have hlo := row_index_le hs hc hr hx
    have hhi := hn _ (hp.mem_iff.mp (List.mem_flatten.mpr
      ⟨_,List.mem_of_getElem? hr,List.mem_of_getElem? hx⟩))
    exact Nat.not_lt.mpr hlo hhi

theorem canonical_head (ν : Row) : (canonical ν 0).flatten.count 0 = ν.headD 0 := by
  have tail (s : Row) (i : Nat) (h : 0 < i) : (canonical s i).flatten.count 0 = 0 := by
    induction s generalizing i with
    | nil => rfl
    | cons n ns ih =>
      simp [canonical,List.count_replicate,ih _ (Nat.succ_pos _),Nat.ne_of_gt h]
  cases ν with
  | nil => rfl
  | cons n ns =>
    rw [canonical,List.flatten_cons,List.count_append,List.count_replicate_self,tail ns 1 (by decide)]
    rfl

end Tom41.Tableaux
