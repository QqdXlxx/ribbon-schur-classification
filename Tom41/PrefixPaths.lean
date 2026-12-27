import Tom41.PrefixIntervals
import Tom41.Mixed

/-! # Factoring the common prefixes in B4

We work with evaluations at nonzero integers. Comparing the lowest
coefficient on each axis suffices to factor the second prefix. This
avoids any appeal to divisibility in a multivariate polynomial ring.
-/
namespace Tom41.Prefix
open Cut Depth Tom41.Mixed

variable {w f s t U V p' Q : Word} {A B C D I J a b c d l j X Y : Nat}

/-- The unscaled suffix identity. U and V follow the common right
prefix in w' and f' respectively, with their order unchanged. -/
def Path (w f s t U V : Word) (a b c l j X Y : Nat) :=
  ∀ x y : Int, x ≠ 0 → y ≠ 0 →
    (P x y 1 s - P x y 1 t) * P x y 1 w.reverse -
    x^l * y^j * (P x y 1 V - P x y 1 U) * P x y 1 f =
    (y-x) * x^c * geometric x a * geometric y b * (1-x^X*y^Y)

theorem strip (x y : Int) (p s t : Word) :
    P x y 1 (p++s) - P x y 1 (p++t) =
      x^(p.count false)*y^(p.count true)*(P x y 1 s - P x y 1 t) := by
  rw [p_append,p_append,m_counts,Int.one_pow,Int.one_pow]
  grind

theorem unscaled (h : Frame w f A B C D)
    (hw : w.count true = f.count true) (hi : I + w.count true = B+C+D)
    (hj : J + D = w.count true)
    (ew : w=p'++s) (ef : f=p'++t) (eu : w.reverse=Q++U) (ev : f.reverse=Q++V)
    (x y : Int) :
    x^(p'.count false)*y^(p'.count true)*(P x y 1 s - P x y 1 t) * P x y 1 w.reverse -
    x^(Q.count false)*y^(Q.count true)*(P x y 1 V - P x y 1 U) * P x y 1 f =
    (y-x)*x^(B-1)*y^C*geometric x (A-B)*geometric y (D-C) *
      (1-x^(A-B+2*I)*y^(D-C+2*J)) := by
  have e₁ : P x y 1 w - P x y 1 f = _ :=
    show P x y 1 w - P x y 1 f = x^(p'.count false)*y^(p'.count true)*
      (P x y 1 s - P x y 1 t) by rw [ew,ef,strip]
  have e₂ : P x y 1 f.reverse - P x y 1 w.reverse = _ :=
    show P x y 1 f.reverse - P x y 1 w.reverse = x^(Q.count false)*y^(Q.count true)*
      (P x y 1 V - P x y 1 U) by rw [ev,eu,strip]
  rw [←e₁,←e₂,←product_difference h.cmp h.par hw hi hj]
  grind (splits := 0) only

theorem path (h : Frame w f A B C D)
    (hw : w.count true = f.count true) (hi : I + w.count true = B+C+D)
    (hj : J + D = w.count true)
    (ew : w=p'++s) (ef : f=p'++t) (eu : w.reverse=Q++U) (ev : f.reverse=Q++V)
    (hd : p'.count false + c = B-1) (hc : p'.count true = C)
    (hl : p'.count false + l = Q.count false) (hj' : C + j = Q.count true) :
    Path w f s t U V (A-B) (D-C) c l j (A-B+2*I) (D-C+2*J) := by
  intro x y hx hy
  have e := unscaled h hw hi hj ew ef eu ev x y
  rw [hc,←hd,←hl,←hj',Int.pow_add,Int.pow_add,Int.pow_add] at e
  apply Int.eq_of_mul_eq_mul_left
    (Int.mul_ne_zero (Int.pow_ne_zero hx (m:=p'.count false)) (Int.pow_ne_zero hy (m:=C)))
  grind (splits := 0) only

theorem geom_zero {k : Nat} (h : 0 < k) : geometric 0 k = 1 := by
  cases k with
  | zero => omega
  | succ k => simp [geometric]

theorem prefix_left {s : Word} (h : 0 < runLength true s) : runLength false s = 0 := by
  match s with
  | [] | false::_ => simp [runLength] at h
  | true::_ => rfl

theorem prefix_right {s : Word} (h : 0 < runLength false s) : runLength true s = 0 := by
  match s with
  | [] | true::_ => simp [runLength] at h
  | false::_ => rfl

theorem axis_x (h : Path w f s t U V a b c l j X Y)
    (hs : 0 < runLength true s) (_ht : 0 < runLength false t)
    (hf : 0 < p f) (hb : 0 < b) (hY : 0 < Y)
    (x : Int) (hx : x ≠ 0) :
    geometric x (runLength false t) * geometric x (q w+1) =
      x^c * geometric x a + x^l * (if j=0 then 1 else 0) *
        (geometric x (runLength false U) - geometric x (runLength false V)) := by
  obtain ⟨_,js⟩ := jet_y x s
  obtain ⟨_,jt⟩ := jet_y x t
  obtain ⟨_,ju⟩ := jet_y x U
  obtain ⟨_,jv⟩ := jet_y x V
  obtain ⟨_,jw⟩ := jet_y x w.reverse
  obtain ⟨_,jf⟩ := jet_y x f
  have e := (((js.sub jt).mul jw).sub ((((Jet.const (x^l)).mul (Jet.pow j)).mul
      (jv.sub ju)).mul jf)).eq
    ((((Jet.var.sub (.const x)).mul (.const (x^c))).mul (.const (geometric x a))).mul
      (.geom hb) |>.mul ((Jet.const 1).sub ((Jet.const (x^X)).mul (.pow Y))))
    (fun y hy => h x y hx hy)
  have ee := e.1
  simp only [p_x,prefix_left hs,prefix_left hf,geometric.eq_2,geometric.eq_1,
    ite_eq_right (show Y ≠ 0 by omega)] at ee
  clear e
  unfold q
  rw [geometric.eq_2 x (runLength false w.reverse)]
  apply Int.eq_of_mul_eq_mul_left hx
  grind (splits := 0) only

theorem axis_y (h : Path w f s t U V a b c l j X Y)
    (_hs : 0 < runLength true s) (ht : 0 < runLength false t)
    (hw : 0 < q w) (ha : 0 < a) (hX : 0 < X)
    (y : Int) (hy : y ≠ 0) :
    geometric y (runLength true s) =
      (if c=0 then 1 else 0) * geometric y b +
        (if l=0 then 1 else 0) * y^j *
        (geometric y (runLength true V) - geometric y (runLength true U)) *
        geometric y (p f+1) := by
  obtain ⟨_,js⟩ := jet_x y s
  obtain ⟨_,jt⟩ := jet_x y t
  obtain ⟨_,ju⟩ := jet_x y U
  obtain ⟨_,jv⟩ := jet_x y V
  obtain ⟨_,jw⟩ := jet_x y w.reverse
  obtain ⟨_,jf⟩ := jet_x y f
  have e := (((js.sub jt).mul jw).sub ((((Jet.pow l).mul (.const (y^j))).mul
      (jv.sub ju)).mul jf)).eq
    (((((Jet.const y).sub Jet.var).mul (.pow c)).mul (.geom ha)).mul
      (.const (geometric y b)) |>.mul ((Jet.const 1).sub ((Jet.pow X).mul (.const (y^Y)))))
    (fun x hx => h x y hx hy)
  have ee := e.1
  rw [p_y,p_y,p_y,p_y,p_y,p_y,prefix_right ht,prefix_right hw] at ee
  simp only [geometric.eq_2,geometric.eq_1,ite_eq_right (show X ≠ 0 by omega)] at ee
  clear e
  unfold p
  rw [geometric.eq_2 y (runLength true f)]
  apply Int.eq_of_mul_eq_mul_left hy
  grind (splits := 0) only

end Tom41.Prefix
