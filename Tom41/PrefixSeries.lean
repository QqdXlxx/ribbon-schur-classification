import Tom41.PrefixIdentity

/-!
# Reading coefficients from integer evaluations

An affine jet records two coefficients at one axis. For longer geometric
sums finite lists of monomials suffice. Divisibility at arbitrarily large
positive integers proves uniqueness in both representations.
-/
namespace Tom41.Prefix
open Cut Depth

private theorem divisible {n : Int} (h : ∀ t : Int, t ≠ 0 → t ∣ n) : n = 0 := by
  by_cases hn : n = 0
  · exact hn
  have ht := h ((n.natAbs+1 : Nat) : Int) (by omega)
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr ht)
  omega

def Jet (F : Int → Int) (a b : Int) : Prop :=
  ∀ t, ∃ r, F t = a + t*b + t*t*r

theorem Jet.const (a : Int) : Jet (fun _ => a) a 0 :=
  fun _ => ⟨0,by simp⟩

theorem Jet.var : Jet (fun t => t) 0 1 := fun _ => ⟨0,by simp⟩

theorem Jet.add {F G : Int → Int} {a b c d : Int} (f : Jet F a b) (g : Jet G c d) :
    Jet (fun t => F t + G t) (a+c) (b+d) := by
  intro t
  obtain ⟨r,hr⟩ := f t
  obtain ⟨s,hs⟩ := g t
  exact ⟨r+s,by grind⟩

theorem Jet.sub {F G : Int → Int} {a b c d : Int} (f : Jet F a b) (g : Jet G c d) :
    Jet (fun t => F t - G t) (a-c) (b-d) := by
  intro t
  obtain ⟨r,hr⟩ := f t
  obtain ⟨s,hs⟩ := g t
  exact ⟨r-s,by grind⟩

theorem Jet.mul {F G : Int → Int} {a b c d : Int} (f : Jet F a b) (g : Jet G c d) :
    Jet (fun t => F t * G t) (a*c) (a*d+b*c) := by
  intro t
  obtain ⟨r,hr⟩ := f t
  obtain ⟨s,hs⟩ := g t
  exact ⟨r*G t + (a+t*b)*s + b*d,by dsimp only; rw [hr,hs]; grind⟩

theorem Jet.eq {F G : Int → Int} {a b c d : Int} (f : Jet F a b) (g : Jet G c d)
    (h : ∀ t : Int, t ≠ 0 → F t = G t) : a = c ∧ b = d := by
  have e (t : Int) (ht : t ≠ 0) : ∃ u, a-c = t*(d-b+t*u) := by
    obtain ⟨r,hr⟩ := f t
    obtain ⟨s,hs⟩ := g t
    have := h t ht
    exact ⟨s-r,by grind⟩
  have ac : a-c = 0 := by
    apply divisible
    intro t ht
    obtain ⟨u,hu⟩ := e t ht
    exact ⟨_,hu⟩
  have bd : b-d = 0 := by
    apply divisible
    intro t ht
    obtain ⟨u,hu⟩ := e t ht
    rw [ac] at hu
    have := (Int.mul_eq_zero.mp hu.symm).resolve_left ht
    exact ⟨u,by omega⟩
  omega

theorem Jet.pow2 {k : Nat} (hk : 2 ≤ k) : Jet (fun t => t^k) 0 0 := by
  intro t
  refine ⟨t^(k-2),?_⟩
  dsimp only
  rw [show k = 2+(k-2) by omega,Int.pow_add]
  simp [Int.pow_succ]

theorem Jet.pow (k : Nat) :
    Jet (fun t => t^k) (if k=0 then 1 else 0) (if k=1 then 1 else 0) := by
  match k with
  | 0 => simpa using Jet.const 1
  | 1 => simpa [Int.pow_one] using Jet.var
  | n+2 => simpa using Jet.pow2 (k:=n+2) (by omega)

theorem Jet.geom {k : Nat} (hk : 0 < k) :
    Jet (fun t => geometric t k) 1 (if k=1 then 0 else 1) := by
  match k with
  | 0 => omega
  | 1 => simpa [geometric] using Jet.const 1
  | n+2 =>
    intro t
    refine ⟨geometric t n,?_⟩
    dsimp only
    rw [geometric,geometric,ite_eq_right (by omega)]
    grind

theorem geom_one (k : Nat) : geometric 1 k = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [geometric,ih,Int.natCast_succ];omega

theorem geom_sub (x : Int) (k : Nat) : (1-x)*geometric x k = 1-x^k := by
  induction k with
  | zero => simp [geometric]
  | succ k ih =>
    rw [geometric,Int.pow_succ]
    grind

theorem geom_add (x : Int) (a b : Nat) :
    geometric x (a+b) = geometric x a + x^a * geometric x b := by
  induction a with
  | zero => simp [geometric]
  | succ a ih =>
    rw [Nat.succ_add,geometric,ih,geometric.eq_2 x a,Int.pow_succ]
    grind

abbrev Seq := List Nat
def powerSum (s : Seq) (x : Int) := ((s.map (fun n => x^n)).sum : Int)

theorem power_cons (a : Nat) (s : Seq) (x : Int) :
    powerSum (a::s) x = x^a + powerSum s x := by simp [powerSum]

private theorem power_step (s : Seq) (x : Int) :
    powerSum s x = s.count 0 + x*powerSum ((s.filter (· ≠ 0)).map Nat.pred) x := by
  induction s with
  | nil => simp [powerSum]
  | cons a s ih =>
    cases a with
    | zero =>
      rw [power_cons,ih]
      simp [Int.natCast_add];omega
    | succ a =>
      rw [power_cons,ih]
      simp [Int.pow_succ,power_cons]
      grind

theorem power_unique {s t : Seq} (he : ∀ x : Int, x ≠ 0 → powerSum s x = powerSum t x)
    (i : Nat) : s.count i = t.count i := by
  induction i generalizing s t with
  | zero =>
    have h : (s.count 0 : Int) - t.count 0 = 0 := by
      apply divisible
      intro x hx
      have e := he x hx
      rw [power_step,power_step t] at e
      exact ⟨powerSum ((t.filter (· ≠ 0)).map Nat.pred) x -
        powerSum ((s.filter (· ≠ 0)).map Nat.pred) x,by grind⟩
    omega
  | succ i ih =>
    have h : (s.count 0 : Int) - t.count 0 = 0 := by
      apply divisible
      intro x hx
      have e := he x hx
      rw [power_step,power_step t] at e
      exact ⟨powerSum ((t.filter (· ≠ 0)).map Nat.pred) x -
        powerSum ((s.filter (· ≠ 0)).map Nat.pred) x,by grind⟩
    have hc (u : Seq) :
        ((u.filter (· ≠ 0)).map Nat.pred).count i = u.count (i+1) := by
      induction u with
      | nil => rfl
      | cons a u hu =>
        cases a <;> simp [List.count_cons] at hu ⊢ <;> exact hu
    rw [← hc s,← hc t]
    apply ih
    intro x hx
    have e := he x hx
    rw [power_step,power_step t] at e
    apply Int.eq_of_mul_eq_mul_left hx
    omega

end Tom41.Prefix
