import Tom41.PrefixAxes

/-! # Finite polynomial intervals in the two axis equations -/
namespace Tom41.Prefix
open Cut

def Series (F : Int → Int) (c : Nat → Nat) : Prop :=
  ∃ s, (∀ x, powerSum s x = F x) ∧ ∀ i, s.count i = c i

namespace Series

variable {F G : Int → Int} {c d : Nat → Nat}

theorem eq (hf : Series F c) (hg : Series G d) (h : ∀ x, x ≠ 0 → F x = G x)
    (i : Nat) : c i = d i := by
  obtain ⟨s,hs,hs'⟩ := hf
  obtain ⟨t,ht,ht'⟩ := hg
  rw [←hs',←ht']
  exact power_unique (fun x hx => by rw [hs,ht,h x hx]) i

theorem add (hf : Series F c) (hg : Series G d) :
    Series (fun x => F x + G x) (fun i => c i + d i) := by
  obtain ⟨s,hs,hs'⟩ := hf
  obtain ⟨t,ht,ht'⟩ := hg
  exact ⟨s++t,fun x => by simp [←hs,←ht,powerSum],fun i => by simp [hs',ht']⟩

theorem pow (m : Nat) :
    Series (fun x => x^m) (fun i => if m = i then 1 else 0) :=
  ⟨[m],fun x => by simp [powerSum],fun i => by simp [List.count_cons]⟩

theorem shift (hf : Series F c) (m : Nat) :
    Series (fun x => x^m * F x) (fun i => if m ≤ i then c (i-m) else 0) := by
  obtain ⟨s,hs,hs'⟩ := hf
  refine ⟨s.map (m+·),fun x => ?_,fun i => ?_⟩
  · dsimp only; rw [←hs]
    clear hs hs'
    induction s with
    | nil => simp [powerSum]
    | cons a s ih => rw [List.map_cons,power_cons,ih,power_cons,Int.pow_add,Int.mul_add]
  · dsimp only; rw [←hs']
    clear hs hs'
    induction s with
    | nil => simp
    | cons a s ih =>
      rw [List.map_cons,List.count_cons,List.count_cons,ih]
      simp only [beq_iff_eq]
      (repeat' split) <;> omega

theorem zero : Series (fun _ => 0) (fun _ => 0) := ⟨[],fun _ => rfl,fun _ => rfl⟩

theorem geom (k : Nat) :
    Series (fun x => geometric x k) (fun i => if i < k then 1 else 0) := by
  induction k with
  | zero => simpa [geometric] using zero
  | succ k ih =>
    simp only [geom_last]
    have he (i : Nat) : (if i < k then 1 else 0) + (if k=i then 1 else 0) =
        (if i < k+1 then 1 else 0) := by (repeat' split) <;> omega
    simpa only [he] using ih.add (pow k)

def overlap (m n i : Nat) := min (i+1) n - (i+1-m)

theorem rect (m n : Nat) :
    Series (fun x => geometric x m * geometric x n) (overlap m n) := by
  induction n with
  | zero => simpa [geometric,show overlap m 0 = fun _ => 0 by funext i; simp [overlap]] using zero
  | succ n ih =>
    have he : (fun i => overlap m n i + (if n ≤ i then if i-n < m then 1 else 0 else 0))
        = overlap m (n+1) := by
      funext i
      unfold overlap
      (repeat' split) <;> omega
    have hh := ih.add ((geom m).shift n)
    rw [he] at hh
    simpa only [geom_last,Int.mul_add,Int.mul_comm (geometric _ m) (_^n)] using hh

theorem step (m n : Nat) :
    Series (fun x => x^m * geometric x n) (fun i => if m ≤ i ∧ i < m+n then 1 else 0) := by
  have he (i : Nat) : (if m ≤ i then if i-m < n then 1 else 0 else 0)
      = (if m ≤ i ∧ i < m+n then 1 else 0) := by (repeat' split) <;> omega
  simpa only [he] using (geom n).shift m

end Series

theorem interval_pair {a b c d : Nat}
    (h : ∀ x : Int, x ≠ 0 → geometric x a + geometric x b = geometric x c + geometric x d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have he (x : Int) (hx : x ≠ 0) : x^a+x^b=x^c+x^d := by
    have := congrArg ((1-x) * ·) (h x hx)
    simp only [Int.mul_add,geom_sub] at this
    omega
  have hm := ((Series.pow a).add (.pow b)).eq ((Series.pow c).add (.pow d)) he a
  have h1 := h 1 (by decide)
  simp only [geom_one] at h1
  (repeat' split at hm) <;> omega

/-- M11. The two possible lengths of the right zero run. -/
theorem early_axis {v q r a : Nat} (hv : 2 ≤ v) (hq : 0 < q) (hr : 2 ≤ r)
    (h : ∀ x : Int, x ≠ 0 →
      geometric x v * geometric x (q+1) = geometric x r + x * geometric x a) :
    ∃ m, (q=1 ∧ v=m ∨ v=2 ∧ q+1=m) ∧ (r=m ∧ a=m ∨ r=m+1 ∧ a+1=m) := by
  have e := (Series.rect v (q+1)).eq ((Series.geom r).add (.step 1 a))
    (fun x hx => by simp only [Int.pow_one,h x hx]) 2
  simp only [Series.overlap] at e
  have hmin : q=1 ∨ v=2 := by split at e <;> split at e <;> omega
  let m := max v (q+1)
  have hm : q=1 ∧ v=m ∨ v=2 ∧ q+1=m := by unfold m;omega
  have hm' : 2 ≤ m := by omega
  have h' (x : Int) (hx : x ≠ 0) :
      geometric x m + geometric x (m-1) = geometric x (r-1) + geometric x a := by
    have g := h x hx
    have em : geometric x v * geometric x (q+1) = geometric x 2 * geometric x m := by
      rcases hm with ⟨hq,hv⟩|⟨hv,hq⟩
      · rw [hv,hq,Int.mul_comm]
      · rw [hv,hq]
    rw [em,show geometric x 2 = 1+x by simp [geometric]] at g
    have er : geometric x r = 1+x*geometric x (r-1) := by
      conv => lhs; rw [show r=r-1+1 by omega,geometric]
    have en : geometric x m = 1+x*geometric x (m-1) := by
      conv => lhs; rw [show m=m-1+1 by omega,geometric]
    apply Int.eq_of_mul_eq_mul_left hx
    rw [Int.mul_add,Int.mul_add]
    rw [Int.add_mul,Int.one_mul,er,Int.add_assoc] at g
    omega
  have := interval_pair h'
  exact ⟨m,hm,by omega⟩


/-- M11, the first interior column. The sharpened exceptional case
also fixes the position of the second zero in the left suffix. -/
theorem early_column {t r b C q : Nat} (ht : C+1 ≤ t) (hr : 0 < r) (hc : 0 < C)
    (h : ∀ y : Int, y ≠ 0 →
      geometric y t - y^C + geometric y (C+1) *
       ((if q=1 then geometric y (C+1) else 1) - geometric y r) = geometric y b) :
    b = C ∨ q = 1 ∧ r = C ∧ b = 2*C+1 ∧ t=C+1 := by
  let R := if q=1 then C+1 else 1
  have h' (y : Int) (hy : y ≠ 0) :
      geometric y t + geometric y (C+1) * geometric y R =
        geometric y b + y^C + geometric y (C+1) * geometric y r := by
    have hg := h y hy
    have er : geometric y R = if q=1 then geometric y (C+1) else 1 := by
      unfold R
      split <;> simp [geometric]
    rw [er]
    rw [Int.mul_sub] at hg
    omega
  have e (i : Nat) := ((Series.geom t).add (.rect (C+1) R)).eq
    (((Series.geom b).add (.pow C)).add (.rect (C+1) r)) h' i
  simp only [Series.overlap] at e
  have ec := e C
  have ep := e (C-1)
  have er := e r
  have en := e (C+1)
  have h1 := h' 1 (by decide)
  simp only [geom_one,Int.one_pow] at h1
  by_cases hq : q=1
  · simp only [R,hq,ite_true] at ec ep er en h1
    by_cases hl : r < C
    · simp only [ite_eq_left (by omega : r < t), ite_eq_right (by omega : ¬C=r)] at er
      split at er <;> omega
    by_cases hrc : r=C
    · subst r
      simp only [ite_eq_right (by omega : ¬C=C+1)] at en
      have hh : t=C+1 := by (repeat' split at en) <;> omega
      refine Or.inr ⟨hq,rfl,?_,hh⟩
      simp only [Int.natCast_add,Int.natCast_one] at h1
      rw [Int.mul_add,Int.mul_one] at h1
      omega
    simp only [ite_eq_left (by omega : C < t), ite_eq_left (by omega : C-1<t),ite_eq_right (by omega : ¬C=C-1)
      ] at ec ep
    left
    split at ec <;> split at ep <;> omega
  · simp only [R,ite_eq_right hq] at ec ep
    simp only [ite_eq_left (by omega : C < t), ite_eq_left (by omega : C-1<t),ite_eq_right (by omega : ¬C=C-1),
      ite_true] at ec ep
    left
    split at ec <;> split at ep <;> omega

end Tom41.Prefix
