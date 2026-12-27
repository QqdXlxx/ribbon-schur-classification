import Tom41.First
import Tom41.PrefixThree

/-! The middle blocks after removing both maximal common ends. -/
namespace Tom41.At
open Cut Depth Prefix Tom41.Mixed

variable {w f s t Q u v S T : Word} {A B C D i j a b l r d : Nat}

theorem trim (hs : s.length=t.length) (hn : s≠t) :
    ∃ Q S T : Word, s=S++Q.reverse ∧ t=T++Q.reverse ∧
    S≠[] ∧ T≠[] ∧ first S.reverse≠first T.reverse := by
  suffices ∀ x y : Word, x.length=y.length → x≠y →
      ∃ Q u v : Word, x=Q++u ∧ y=Q++v ∧ u≠[] ∧ v≠[] ∧ first u≠first v by
    obtain ⟨Q,u,v,hu,hv,hs,ht,h⟩ := this s.reverse t.reverse (by simp [hs]) (by simpa)
    refine ⟨Q,u.reverse,v.reverse,?_,?_,by simpa,by simpa,by simpa⟩
    · simpa using congrArg List.reverse hu
    · simpa using congrArg List.reverse hv
  intro x
  induction x with
  | nil => intro y;cases y <;> simp
  | cons c x ih =>
    intro y h e
    cases y with
    | nil => simp at h
    | cons z y =>
      by_cases g : c=z
      · subst z
        obtain ⟨Q,u,v,hu,hv,hs,ht,f⟩ := ih y (by simpa using h) (by simpa using e)
        exact ⟨c::Q,u,v,by simp [hu],by simp [hv],hs,ht,f⟩
      exact ⟨[],c::x,z::y,rfl,rfl,by simp,by simp,g⟩

theorem run_pos_iff (c : Bool) (s : Word) :
    0<runLength c s ↔ s≠[] ∧ first s=c := by
  refine ⟨?_,fun h => run_positive h.1 h.2⟩
  intro e
  refine ⟨(by rintro rfl; cases e),?_⟩
  by_cases t : first s=c
  · exact t
  rw [run_empty t] at e;omega

def Options (v q a l j r d : Nat) :=
  (j>0 ∧ v=1 ∧ a=q+1) ∨
  (j=0 ∧ v=1 ∧ ((l=a ∧ 0<r ∧ d=0) ∨ (l=q+1 ∧ r=0 ∧ l+d=a))) ∨
  (j=0 ∧ 2≤v ∧ l=1 ∧ d=0 ∧ 0<r ∧ ((v+q=a+1 ∧ r=a) ∨ (v+q=a ∧ r+2=a)))

theorem possibilities {v q : Nat} (hv : 0<v) (hq : 0<q) (hl : 0<l+j)
    (hd : r=0 ∧ 0<d ∨ d=0 ∧ 0<r)
    (h : ∀ x : Int, x≠0 → geometric x v*geometric x (q+1) =
      geometric x a + x^l * (if j=0 then 1 else 0) * (geometric x r-geometric x d)) :
    Options v q a l j r d := by
  unfold Options
  by_cases hj : j=0
  · subst j
    simp only [ite_true,Int.mul_one] at h
    have g (x : Int) (hx : x≠0) :
        geometric x v*geometric x (q+1)+x^l*geometric x d = geometric x a+x^l*geometric x r := by
      rw [h x hx,Int.mul_sub];omega
    by_cases hu : v=1
    · subst v
      have t (x : Int) (hx : x≠0) :
          geometric x (q+1)+geometric x (l+d) = geometric x a+geometric x (l+r) := by
        have e := g x hx
        rw [show geometric x 1=1 by simp [geometric],Int.one_mul] at e
        rw [geom_add x l d,geom_add x l r];omega
      have := interval_pair t;omega
    have e := ((Series.rect v (q+1)).add (.step l d)).eq ((Series.geom a).add (.step l r)) g 1
    simp only [Series.overlap] at e
    have t : l=1 ∧ 0<r ∧ d=0 ∧ 2≤a := by (repeat' split at e) <;> omega
    have g' (x : Int) (hx : x≠0) :
        geometric x v*geometric x (q+1) = geometric x a+x*geometric x r := by
      simpa [t.1,t.2.2.1,Int.pow_one,geometric.eq_1] using h x hx
    obtain ⟨m,hm,em⟩ := early_axis (by omega : 2≤v) hq t.2.2.2 g'
    omega
  simp only [ite_eq_right hj,Int.mul_zero,Int.zero_mul,Int.add_zero] at h
  have e := (Series.rect v (q+1)).eq (.geom a) h 1
  simp only [Series.overlap] at e
  have : v=1 := by split at e <;> omega
  have t := h 1 (by decide)
  simp only [geom_one,this] at t
  simp at t;omega

end Tom41.At
