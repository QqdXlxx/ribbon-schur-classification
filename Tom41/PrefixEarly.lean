import Tom41.PrefixPaths

/-! # M11. A difference one place before the critical depth -/
namespace Tom41.Prefix
open Cut Depth Tom41.Mixed

variable {w f s t U V : Word} {A B C D a b q₀ X Y : Nat}

theorem run_start (b : Bool) {s t : Word} {n : Nat}
    (e : s = List.replicate n b ++ t) (h : 0 < runLength (!b) t) :
    runLength b s = n := by
  cases t with
  | nil => simp [runLength] at h
  | cons c t =>
    have hc : c=(!b) := by cases c <;> cases b <;> simp_all [runLength]
    rw [e,hc,run_fixed]

theorem run_rep (b : Bool) (n : Nat) (s : Word) :
    runLength b (List.replicate n b ++ s) = n + runLength b s := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,List.cons_append,run_cons,ih]; omega

theorem head_of_run {b : Bool} {s : Word} {n : Nat} (h : n ≤ runLength b s) :
    ∃ t, s = List.replicate n b ++ t := by
  induction n generalizing s with
  | zero => exact ⟨s,rfl⟩
  | succ n ih =>
    cases s with
    | nil => simp [runLength] at h
    | cons c s =>
      by_cases hc : c=b
      · subst c
        rw [run_cons] at h
        obtain ⟨t,ht⟩ := ih (s:=s) (by omega)
        exact ⟨t,by rw [ht,List.replicate_succ,List.cons_append]⟩
      · rw [run_empty (by exact hc)] at h; omega

theorem front_jet (y : Int) (C q : Nat) (t : Word) (hq : 0 < q)
    (ht : 0 < runLength false t) :
    Jet (fun x => P x y 1 (O C ++ Z q ++ t)) (geometric y (C+1)) (y^C) := by
  cases q with
  | zero => omega
  | succ q =>
    have ht' : runLength true (Z q ++ t) = 0 :=
      prefix_right (by rw [run_rep]; omega)
    rw [List.append_assoc,show Z (q+1) = false :: Z q from List.replicate_succ,List.cons_append]
    have hh := after_ones y C (Z q ++ t)
    rw [ht',show geometric y (0+1) = 1 by simp [geometric],Int.mul_one] at hh
    exact hh

theorem back_jet (y : Int) (C q : Nat) (U : Word) (hq : 0 < q)
    (hU : 0 < runLength false U) :
    Jet (fun x => P x y 1 (Z q ++ O C ++ U)) 1
      (if q=1 then geometric y (C+1) else 1) := by
  cases q with
  | zero => omega
  | succ q =>
    have hh := after_ones y 0 (Z q ++ O C ++ U)
    rw [show O 0 = [] from rfl,List.nil_append,show geometric y (0+1) = 1 by simp [geometric],
      Int.pow_zero,Int.one_mul] at hh
    rw [show Z (q+1) = false :: Z q from List.replicate_succ,List.cons_append,List.cons_append]
    have ht' : runLength true (Z q ++ O C ++ U) = if q+1=1 then C else 0 := by
      cases q with
      | zero => simp only [Z,List.replicate_zero,List.nil_append,run_rep,prefix_right hU,
          Nat.add_zero,ite_true]
      | succ q =>
        rw [ite_eq_right (by omega)]
        apply prefix_right
        rw [List.append_assoc,run_rep]; omega
    rw [ht'] at hh
    split <;> rename_i h
    · simpa only [ite_eq_left h] using hh
    · simpa only [ite_eq_right h,show geometric y (0+1) = 1 by simp [geometric]] using hh

structure Early (w f s t U V : Word) (q C : Nat) : Prop where
  ew : w=O C ++ Z q ++ s
  ef : f=O C ++ Z q ++ t
  eu : w.reverse=Z q ++ O C ++ U
  ev : f.reverse=Z q ++ O C ++ V
  hs : 2 ≤ runLength true s
  ht : 2 ≤ runLength false t
  hu : 2 ≤ runLength false U
  hv : runLength true V = 1
  hq : 0 < q
  hc : 0 < C

namespace Early

variable (e : Early w f s t U V q₀ C)
include e

theorem pf : p f = C := by
  apply run_start (t:=Z q₀ ++ t) _ (by rw [e.ef,List.append_assoc])
  change 0 < runLength false _
  rw [run_rep]
  have := e.hq; omega

theorem qw : q w = q₀ := by
  apply run_start (t:=O C ++ U) _ (by rw [e.eu,List.append_assoc])
  change 0 < runLength true _
  rw [run_rep]
  have := e.hc; omega

theorem axes (h : Path w f s t U V a b 1 0 0 X Y)
    (ha : 0 < a) (hb : 0 < b) (hX : 0 < X) (hY : 0 < Y) :
    runLength true s = C+1 ∧
    ∃ m, (q₀=1 ∧ runLength false t=m ∨ runLength false t=2 ∧ q₀+1=m) ∧
      (runLength false U=m ∧ a=m ∨ runLength false U=m+1 ∧ a+1=m) := by
  have hs := e.hs
  have ht := e.ht
  have hu := e.hu
  have hv := e.hv
  have hc := e.hc
  have hq := e.hq
  constructor
  · have hy := axis_y h (by omega) (by omega) (by rw [e.qw]; omega) ha hX 1 (by decide)
    simp [hv,prefix_right (show 0 < runLength false U by omega),e.pf,geom_one] at hy
    omega
  · apply early_axis ht hq hu
    intro x hx
    have hex := axis_x h (by omega) (by omega) (by rw [e.pf];omega) hb hY x hx
    rw [e.qw,prefix_left (show 0 < runLength true V by omega),geometric.eq_1] at hex
    simpa [Int.add_comm,Int.pow_one] using hex

theorem column (h : Path w f s t U V a b 1 0 0 X Y)
    (ha : 0 < a) (hb : 0 < b) (hX : 0 < X) (hY : 0 < Y)
    (hw : w.count true = f.count true) (hℓ : f.length=w.length)
    (y : Int) (hy : y ≠ 0) :
    geometric y (beforeSecond true s) - y^C + geometric y (C+1) *
      ((if q₀=1 then geometric y (C+1) else 1) - geometric y (beforeSecond true V))
      = geometric y b := by
  have hr := (e.axes h ha hb hX hY).1
  have ht := e.ht
  have hu := e.hu
  have hk : w.count false = f.count false := by
    have := word_total w
    have := word_total f
    omega
  have hfs : false ∈ s := by
    simp only [e.ew,e.ef,List.count_append] at hk
    have := run_bound false t
    apply List.count_pos_iff.mp
    omega
  have hfv : false ∈ V := by
    have hh : w.reverse.count false = f.reverse.count false := by simpa using hk
    simp only [e.eu,e.ev,List.count_append] at hh
    have := run_bound false U
    apply List.count_pos_iff.mp
    omega
  have js := col_jet y hfs ht
  have jv := col_jet y hfv hu
  have jf := front_jet y C q₀ t e.hq (by omega)
  have jw := back_jet y C q₀ U e.hq (by omega)
  rw [←e.ef] at jf
  rw [←e.eu] at jw
  rw [hr] at js
  rw [e.hv,show geometric y 1 = 1 by simp [geometric]] at jv
  have he (x : Int) (hx : x ≠ 0) := h x y hx hy
  simp only [Int.pow_zero,Int.one_mul,Int.pow_one] at he
  have hh := ((js.mul jw).sub (jv.mul jf)).eq
    (((((Jet.const y).sub Jet.var).mul Jet.var).mul (Jet.geom ha)).mul
      (Jet.const (geometric y b)) |>.mul
        ((Jet.const 1).sub ((Jet.pow X).mul (Jet.const (y^Y))))) he
  have ee := hh.2
  simp only [ite_eq_right (show X≠0 by omega),Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero,
    Int.mul_one,Int.sub_zero] at ee
  apply Int.eq_of_mul_eq_mul_left hy
  grind (splits := 0) only

theorem parameters (h : Frame w f A B C D) (hw : w.count true = f.count true)
    (hi : w.count true < B+C+D) (hj : D < w.count true) (hq : q₀+2=B) :
    runLength true s = C+1 ∧
    (D-C = C ∨ q₀ = 1 ∧ D-C = 2*C+1 ∧ beforeSecond true s=C+1) ∧
    ∃ m, (q₀=1 ∧ runLength false t=m ∨ runLength false t=2 ∧ q₀+1=m) ∧
      (runLength false U=m ∧ A-B=m ∨ runLength false U=m+1 ∧ A-B+1=m) := by
  obtain ⟨hB,hA,hC,hD⟩ := h.par
  have hp := path (I:=B+C+D-w.count true) (J:=w.count true-D) (c:=1) (l:=0) (j:=0)
    h hw (by omega) (by omega) e.ew e.ef e.eu e.ev
    (by simp [O,Z,List.count_replicate];omega) (by simp [O,Z,List.count_replicate]) (by simp [O,Z,List.count_replicate]) (by simp [O,Z,List.count_replicate])
  obtain ⟨hr,hm⟩ := e.axes hp (by omega) (by omega) (by omega) (by omega)
  have hv := e.hv
  have hh := early_column (t:=beforeSecond true s) (r:=beforeSecond true V)
    (by unfold beforeSecond;omega) (by unfold beforeSecond;omega) hC
    (e.column hp (by omega) (by omega) (by omega) (by omega) hw h.cmp.fw)
  exact ⟨hr,by omega,hm⟩

end Early
end Tom41.Prefix
