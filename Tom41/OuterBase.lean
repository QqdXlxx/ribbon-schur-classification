import Tom41.Align

/-!
# Exterior discrepancies after alignment

A local reproof of the exterior bound in §11. We use the cubic test at
the two exceptional central positions, together with the ordinary cubic
test on triples with one changed exterior bit. Each cell contains the
four actual bits and the corresponding four reference bits at a position
and its reflection.
-/
namespace Tom41.Outer
open Align Cut Endpoints

structure Frame where
  A : Nat
  B : Nat
  C : Nat
  D : Nat
  w : Word
  f : Word
  scene : Scene w f A B C D
  hw : Standard w B D C
  hf : Standard f B C D

structure Cell where
  w : Int
  f : Int
  l : Int
  r : Int
  u : Int
  v : Int
  p : Int
  q : Int

def Cell.flip (i : Cell) : Cell := ⟨i.l,i.r,i.w,i.f,i.p,i.q,i.u,i.v⟩

def cross (i j : Cell) :=
  i.w*j.l + i.l*j.w - i.f*j.r - i.r*j.f - (i.u*j.p+i.p*j.u-i.v*j.q-i.q*j.v)

def Tri (i j k : Cell) : Prop := cross i j + cross j k + cross k i = 0

def Bits (i : Cell) : Prop :=
  (0 ≤ i.w ∧ i.w ≤ 1) ∧ (0 ≤ i.f ∧ i.f ≤ 1) ∧
  (0 ≤ i.l ∧ i.l ≤ 1) ∧ (0 ≤ i.r ∧ i.r ≤ 1) ∧
  (0 ≤ i.u ∧ i.u ≤ 1) ∧ (0 ≤ i.v ∧ i.v ≤ 1) ∧
  (0 ≤ i.p ∧ i.p ≤ 1) ∧ (0 ≤ i.q ∧ i.q ≤ 1)

def Data (i : Cell) : Prop := Bits i ∧
  i.w ≥ i.u ∧ i.f ≥ i.v ∧ i.l ≥ i.p ∧ i.r ≥ i.q ∧
  i.w + i.l - i.f - i.r = i.u + i.p - i.v - i.q

def Plain (i : Cell) := i.u=0 ∧ i.v=0 ∧ i.p=0 ∧ i.q=0
def Base (i : Cell) := i.u=i.v ∧ i.p=i.q
def Plus (i : Cell) := Plain i ∧ i.w=1 ∧ i.f=0 ∧ i.l=0 ∧ i.r=1
def Minus (i : Cell) := Plain i ∧ i.w=0 ∧ i.f=1 ∧ i.l=1 ∧ i.r=0
def Left (i : Cell) := Plain i ∧ i.w=1 ∧ i.f=1 ∧ i.l=0 ∧ i.r=0
def Right (i : Cell) := Plain i ∧ i.w=0 ∧ i.f=0 ∧ i.l=1 ∧ i.r=1
def Idle (i : Cell) := Base i ∧ i.w=i.f ∧ i.l=i.r
def Mark (i : Cell) := Idle i ∧ i.w=1 ∧ i.l=0
def Swap (i : Cell) := Plus i ∨ Minus i

namespace Frame
variable (h : Frame)

abbrev N := h.A+h.B+h.C+h.D
abbrev H := h.B+h.C+h.D
abbrev Q := h.B+h.C
abbrev R := h.B+h.D
abbrev S := h.A+h.C
abbrev T := h.A+h.D
abbrev E := h.A-h.B
abbrev U := ref h.A h.B h.C h.D
abbrev V := ref h.A h.B h.D h.C

def cell (x : Nat) : Cell := ⟨bit h.w x,bit h.f x,bit h.w.reverse x,bit h.f.reverse x,
  bit h.U x,bit h.V x,bit h.U.reverse x,bit h.V.reverse x⟩

theorem params : 2 ≤ h.B ∧ h.B < h.A ∧ 1 ≤ h.C ∧ h.C < h.D := h.scene.par

theorem brange (w : Word) (x : Nat) : 0 ≤ bit w x ∧ bit w x ≤ 1 := by
  have := bit_bool w x
  omega

theorem arithmetic :
    2 ≤ h.B ∧ 1 ≤ h.C ∧ h.C < h.D ∧ h.B < h.A ∧ h.B+h.E=h.A ∧
    h.Q=h.B+h.C ∧ h.R=h.B+h.D ∧ h.S=h.A+h.C ∧ h.T=h.A+h.D ∧
    h.H=h.B+h.C+h.D ∧ h.N=h.A+h.B+h.C+h.D := by
  have := h.params
  unfold E Q R S T H N
  omega

theorem bits (x : Nat) : Bits (h.cell x) :=
  ⟨brange _ _,brange _ _,brange _ _,brange _ _,
    brange _ _,brange _ _,brange _ _,brange _ _⟩

theorem flip {x y : Nat} (hx : 0<x) (hy : 0<y) (hn : x+y=h.N) :
    (h.cell x).flip = h.cell y := by
  have aux {v : Word} (hv : v.length + 1 = h.N) :
      bit v.reverse x = bit v y ∧ bit v x = bit v.reverse y := by
    rw [bit_reverse v x hx (by omega),bit_reverse v y hy (by omega)]
    rw [hv,show h.N-x=y by omega,show h.N-y=x by omega]
    exact ⟨rfl,rfl⟩
  obtain ⟨e,f⟩ := aux h.scene.len
  obtain ⟨g,i⟩ := aux h.scene.len'
  obtain ⟨a,b⟩ := aux (v:=h.U) (by rw [h.scene.cmp.uw];exact h.scene.len)
  obtain ⟨c,d⟩ := aux (v:=h.V) (by rw [h.scene.cmp.vw];exact h.scene.len)
  simp only [cell,Cell.flip,e,f,g,i,a,b,c,d]

theorem tri {x y z : Nat} (hx : 0<x) (hy : 0<y) (hz : 0<z) (hs : x+y+z=h.N) :
    Tri (h.cell x) (h.cell y) (h.cell z) := by
  have hh := h.scene.cube hx hy hz hs
  unfold Align.tri Align.T at hh
  simp only [Tri,cross,cell,U,V]
  grind

theorem step {x y k : Nat} (hx : 0<x) (hy : 0<y) (hs : x+y=k) (hk : k<h.N) :
    Tri (h.cell x) (h.cell y) (h.cell k).flip := by
  rw [h.flip (y:=h.N-k) (by omega) (by omega) (by omega)]
  exact h.tri hx hy (by omega) (by omega)

theorem refs (x : Nat) :
    ((h.cell x).u = 1 ↔ h.B≤x ∧ x≤h.H ∧ x≠h.R) ∧
    ((h.cell x).v = 1 ↔ h.B≤x ∧ x≤h.H ∧ x≠h.Q) ∧
    ((h.cell x).p = 1 ↔ h.A≤x ∧ x≤h.A+h.C+h.D ∧ x≠h.S) ∧
    ((h.cell x).q = 1 ↔ h.A≤x ∧ x≤h.A+h.C+h.D ∧ x≠h.T) := by
  obtain ⟨hb,ha,_,_⟩ := h.params
  have hA : 2 ≤ h.A := by omega
  simp only [cell,U,V,ref,ref_reverse,ref_bit hb,ref_bit hA,H,Q,R,S,T]
  omega

theorem center {x : Nat} (hx : h.B≤x) (hy : x≤h.H) :
    (h.cell x).w=(h.cell x).u ∧ (h.cell x).f=(h.cell x).v := by
  have := h.arithmetic
  have h1 := h.refs x
  have h2 := h.bits x
  unfold Bits at h2
  have hw : (h.cell x).w=1 ↔ x≠h.R := by
    constructor
    · intro he e
      subst x
      have hh : (h.cell h.R).w=0 := h.hw.1.2.2
      omega
    · intro he
      by_cases ht : x < h.R
      · exact h.hw.1.1 x hx ht
      · exact h.hw.2.1 x (by omega) (by omega)
  have hf : (h.cell x).f=1 ↔ x≠h.Q := by
    constructor
    · intro he e
      subst x
      have hh : (h.cell h.Q).f=0 := h.hf.1.2.2
      omega
    · intro he
      by_cases ht : x < h.Q
      · exact h.hf.1.1 x hx ht
      · exact h.hf.2.1 x (by omega) (by omega)
  omega

theorem forward (x : Nat) : (h.cell x).w ≥ (h.cell x).u ∧ (h.cell x).f ≥ (h.cell x).v := by
  by_cases hi : h.B≤x ∧ x≤h.H
  · have := h.center hi.1 hi.2;omega
  · have := h.refs x
    have hh := h.bits x
    unfold Bits at hh
    omega

theorem data {x : Nat} (hx : 0<x) (hy : x<h.N) : Data (h.cell x) := by
  obtain ⟨a,b⟩ := h.forward x
  have hm := h.forward (h.N-x)
  rw [←h.flip hx (by omega) (by omega)] at hm
  simp only [Cell.flip] at hm
  refine ⟨h.bits x,a,b,hm.1,hm.2,?_⟩
  have hh := h.scene.E hx hy
  have he := h.refs x
  have hb := h.bits x
  obtain ⟨h1,h2,h3,h4⟩ := h.params
  unfold Bits at hb
  change (h.cell x).w + (h.cell x).l - ((h.cell x).f+(h.cell x).r) = _ at hh
  unfold atPos at hh
  unfold H Q R S T at he
  split at hh <;> split at hh <;> split at hh <;> split at hh <;> omega

theorem plain {x : Nat} (hx : x<h.B ∨ (h.H<x ∧ x<h.A)) : Plain (h.cell x) := by
  have := h.refs x
  have := h.arithmetic
  have hb := h.bits x
  unfold Plain
  unfold Bits at hb
  omega

theorem idle {x : Nat} (hx : 0<x) (hy : x<h.N)
    (hb : Base (h.cell x)) (he : (h.cell x).w=(h.cell x).f) : Idle (h.cell x) := by
  have hd := h.data hx hy
  unfold Data at hd
  unfold Idle
  unfold Base at hb ⊢
  omega

theorem swapped {x : Nat} (hx : 0<x) (hy : x<h.N) (hp : Plain (h.cell x))
    (he : (h.cell x).w≠(h.cell x).f) : Swap (h.cell x) := by
  have hd := h.data hx hy
  unfold Swap Plus Minus
  unfold Plain at hp ⊢
  unfold Data Bits at hd
  omega

end Frame

end Tom41.Outer
