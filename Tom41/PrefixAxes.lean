import Tom41.PrefixSeries

/-! # The first two rows and columns of a path difference -/
namespace Tom41.Prefix
open Cut Depth

abbrev O (n : Nat) := List.replicate n true
abbrev Z (n : Nat) := List.replicate n false

def next (b : Bool) (w : Word) := (w.dropWhile (· == b)).tail

def beforeSecond (b : Bool) (w : Word) := runLength b w + runLength b (next b w)

theorem run_cons (b : Bool) (w : Word) : runLength b (b::w) = runLength b w + 1 := by
  simp [runLength]

theorem run_spec {b : Bool} {w : Word} (hw : (!b) ∈ w) :
    w = List.replicate (runLength b w) b ++ (!b) :: next b w := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    by_cases h : a = b
    · subst a
      have hw' : (!b) ∈ w := by cases b <;> simpa using hw
      rw [run_cons,List.replicate_succ,List.cons_append]
      have e : next b (b::w) = next b w := by simp [next]
      rw [e]
      exact congrArg (b :: ·) (ih hw')
    · cases a <;> cases b <;> simp_all [next,runLength]

theorem run_fixed (b : Bool) (n : Nat) (t : Word) :
    runLength b (List.replicate n b ++ (!b) :: t) = n := by
  induction n with
  | zero => cases b <;> rfl
  | succ n ih => rw [List.replicate_succ,List.cons_append,run_cons,ih]

theorem run_bound (b : Bool) (w : Word) : runLength b w ≤ w.count b := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons a w ih =>
    by_cases h : a = b
    · subst a; rw [run_cons,List.count_cons_self];omega
    · rw [run_empty (w:=a::w) h]
      exact Nat.zero_le _

theorem first_two (b : Bool) (w : Word) :
    2 ≤ runLength b (b::b::w) := by rw [run_cons,run_cons];omega

theorem p_zeros (x y : Int) (n : Nat) (t : Word) :
    P x y 1 (Z n ++ t) = geometric x n + x^n * P x y 1 t := by
  induction n with
  | zero => simp [Z,geometric]
  | succ n ih =>
    rw [show Z (n+1) = false :: Z n from List.replicate_succ,List.cons_append,P,ih,geometric,
      Int.pow_succ,Int.one_pow]
    simp only [letter,Bool.false_eq_true,ite_false]
    grind

theorem p_ones (x y : Int) (n : Nat) (t : Word) :
    P x y 1 (O n ++ t) = geometric y n + y^n * P x y 1 t := by
  induction n with
  | zero => simp [O,geometric]
  | succ n ih =>
    rw [show O (n+1) = true :: O n from List.replicate_succ,List.cons_append,P,ih,geometric,
      Int.pow_succ,Int.one_pow]
    simp only [letter,ite_true]
    grind

theorem p_x (x : Int) (t : Word) :
    P x 0 1 t = geometric x (runLength false t+1) := by
  induction t with
  | nil => simp [runLength,P,geometric]
  | cons b t ih =>
    cases b with
    | false =>
      rw [run_cons,P,ih,geometric.eq_2 _ (runLength false t+1)]
      simp [letter,Int.one_pow]
    | true => simp [runLength,P,letter,Int.one_pow,geometric]

theorem p_y (y : Int) (t : Word) :
    P 0 y 1 t = geometric y (runLength true t+1) := by
  induction t with
  | nil => simp [runLength,P,geometric]
  | cons b t ih =>
    cases b with
    | true =>
      rw [run_cons,P,ih,geometric.eq_2 _ (runLength true t+1)]
      simp [letter,Int.one_pow]
    | false => simp [runLength,P,letter,Int.one_pow,geometric]

theorem jet_y (x : Int) (t : Word) :
    ∃ r, Jet (fun y => P x y 1 t) (P x 0 1 t) r := by
  induction t with
  | nil => exact ⟨0,Jet.const 1⟩
  | cons b t ih =>
    obtain ⟨r,hr⟩ := ih
    cases b with
    | true =>
      refine ⟨P x 0 1 t,?_⟩
      simpa [P,letter,Int.one_pow] using (Jet.const 1).add (Jet.var.mul hr)
    | false =>
      refine ⟨x*r,?_⟩
      simpa [P,letter,Int.one_pow] using (Jet.const 1).add ((Jet.const x).mul hr)

theorem jet_x (y : Int) (t : Word) :
    ∃ r, Jet (fun x => P x y 1 t) (P 0 y 1 t) r := by
  induction t with
  | nil => exact ⟨0,Jet.const 1⟩
  | cons b t ih =>
    obtain ⟨r,hr⟩ := ih
    cases b with
    | false =>
      refine ⟨P 0 y 1 t,?_⟩
      simpa [P,letter,Int.one_pow] using (Jet.const 1).add (Jet.var.mul hr)
    | true =>
      refine ⟨y*r,?_⟩
      simpa [P,letter,Int.one_pow] using (Jet.const 1).add ((Jet.const y).mul hr)

theorem geom_last (x : Int) (k : Nat) : geometric x (k+1) = geometric x k + x^k := by
  rw [geom_add x k 1]
  simp [geometric]

theorem after_zeros (x : Int) (n : Nat) (t : Word) :
    Jet (fun y => P x y 1 (Z n ++ true::t))
      (geometric x (n+1)) (x^n * geometric x (runLength false t+1)) := by
  obtain ⟨r,hr⟩ := jet_y x t
  rw [p_x] at hr
  simpa only [p_zeros,P,letter,ite_true,Int.one_pow,Int.mul_one,Int.zero_mul,Int.one_mul,
    Int.zero_add,Int.add_zero,geom_last] using
    (Jet.const (geometric x n)).add ((Jet.const (x^n)).mul ((Jet.const 1).add (Jet.var.mul hr)))

theorem after_ones (y : Int) (n : Nat) (t : Word) :
    Jet (fun x => P x y 1 (O n ++ false::t))
      (geometric y (n+1)) (y^n * geometric y (runLength true t+1)) := by
  obtain ⟨r,hr⟩ := jet_x y t
  rw [p_y] at hr
  simpa only [p_ones,P,letter,Bool.false_eq_true,ite_false,Int.one_pow,Int.mul_one,Int.zero_mul,
    Int.one_mul,Int.zero_add,Int.add_zero,geom_last] using
    (Jet.const (geometric y n)).add ((Jet.const (y^n)).mul ((Jet.const 1).add (Jet.var.mul hr)))

theorem row_jet (x : Int) {s t : Word} (hs : 2 ≤ runLength true s) (ht : true ∈ t) :
    Jet (fun y => P x y 1 s - P x y 1 t)
      (-x*geometric x (runLength false t))
      (geometric x (runLength false t) - x*geometric x (beforeSecond false t)) := by
  have h₁ : Jet (fun y => P x y 1 s) 1 1 := by
    match s with
    | true::true::t =>
      intro y
      refine ⟨P x y 1 t,?_⟩
      simp [P,letter,Int.one_pow]; grind
    | [] | [false] | [true] | false::_::_ | true::false::_ =>
      all_goals simp [runLength] at hs
  have h₂ := after_zeros x (runLength false t) (next false t)
  rw [show Z (runLength false t) ++ true::next false t = t from
    (run_spec (b:=false) ht).symm] at h₂
  have he := h₁.sub h₂
  rw [geometric,show 1 - (1 + x * geometric x (runLength false t)) =
        -x * geometric x (runLength false t) by grind] at he
  have hh (v d : Nat) :
      1 - x^v * geometric x (d+1) = geometric x v - x*geometric x (v+d) := by
    rw [geometric,geom_add]
    have := geom_sub x v
    grind
  rw [hh] at he
  exact he

theorem col_jet (y : Int) {s t : Word} (hs : false ∈ s) (ht : 2 ≤ runLength false t) :
    Jet (fun x => P x y 1 s - P x y 1 t)
      (y*geometric y (runLength true s))
      (y*geometric y (beforeSecond true s) - geometric y (runLength true s)) := by
  have h₁ : Jet (fun x => P x y 1 t) 1 1 := by
    match t with
    | false::false::t =>
      intro x
      refine ⟨P x y 1 t,?_⟩
      simp [P,letter,Int.one_pow]; grind
    | [] | [false] | [true] | true::_::_ | false::true::_ =>
      all_goals simp [runLength] at ht
  have h₂ := after_ones y (runLength true s) (next true s)
  rw [show O (runLength true s) ++ false::next true s = s from
    (run_spec (b:=true) hs).symm] at h₂
  have he := h₂.sub h₁
  rw [geometric,show 1 + y * geometric y (runLength true s) - 1 =
        y * geometric y (runLength true s) by grind] at he
  have hh (u d : Nat) :
      y^u * geometric y (d+1) - 1 = y*geometric y (u+d) - geometric y u := by
    rw [geometric,geom_add]
    have := geom_sub y u
    grind
  rw [hh] at he
  exact he

end Tom41.Prefix
