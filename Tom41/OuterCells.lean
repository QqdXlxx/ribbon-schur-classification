import Tom41.OuterBase

/-!
# Local consequences of the cubic identity

Here Q denotes B+C and R denotes B+D. The statements in this file
involve only the cells in a single triple.
-/
namespace Tom41.Outer

def Qcell (x : Cell) : Prop :=
  x.w=1 ∧ x.f=0 ∧ x.u=1 ∧ x.v=0 ∧ x.l=x.r ∧ x.p=x.q

def Rcell (x : Cell) : Prop :=
  x.w=0 ∧ x.f=1 ∧ x.u=0 ∧ x.v=1 ∧ x.l-x.r=x.p-x.q ∧ x.p≤x.q

def Center (x : Cell) : Prop := x.w=x.u ∧ x.f=x.v

/-- A common reflected addition at a central site i forces the opposite
central exception at Q+i. The self-test at R handles the negative change. -/
theorem center_add {i q k : Cell} (hi : Center i) (hi' : i.l=1 ∧ i.r=1 ∧ i.p=0 ∧ i.q=0)
    (hr : (i.u=1 ∧ i.v=1) ∨ (i.u=1 ∧ i.v=0)) (hq : Qcell q)
    (dq : Data q) (dk : Data k) (ht : Tri i q k.flip) :
    k.p=0 ∧ k.q=1 := by
  obtain ⟨h1,h2⟩ := hi
  obtain ⟨h3,h4,h5,h6⟩ := hi'
  obtain ⟨q1,q2,q3,q4,q5,q6⟩ := hq
  have hh : q.r = 0 ∨ q.r = 1 := by unfold Data Bits at dq;omega
  have hg : q.q = 0 ∨ q.q = 1 := by unfold Data Bits at dq;omega
  unfold Data Bits at dq dk
  rcases hr with ⟨h7,h8⟩|⟨h7,h8⟩ <;>
    rcases hh with h9|h9 <;> rcases hg with h10|h10 <;>
      simp [Tri,cross,Cell.flip,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,q1,q2,q3,q4,q5,q6] at ht <;>
      omega

theorem center_negative {i k : Cell} (hi : Center i) (hi' : i.l=1 ∧ i.r=1 ∧ i.p=0 ∧ i.q=0)
    (hr : i.u=0 ∧ i.v=1) (dk : Data k) (ht : Tri i i k.flip) :
    k.p=1 ∧ k.q=0 := by
  obtain ⟨h1,h2⟩ := hi
  obtain ⟨h3,h4,h5,h6⟩ := hi'
  obtain ⟨h7,h8⟩ := hr
  unfold Data Bits at dk
  simp [Tri,cross,Cell.flip,h1,h2,h3,h4,h5,h6,h7,h8] at ht
  omega

theorem step_minus {x q k : Cell} (hx : Minus x) (hq : Qcell q) (hz : q.l=0)
    (dq : Data q) (dk : Data k) (ht : Tri x q k.flip) :
    k.v = 1 ∧ k.l = k.w-k.u ∧ k.p = 0 := by
  obtain ⟨⟨xu,xv,xp,xq⟩,x1,x2,x3,x4⟩ := hx
  obtain ⟨q1,q2,q3,q4,q5,q6⟩ := hq
  have hq0 : q.p=0 := by unfold Data Bits at dq;omega
  unfold Data Bits at dk
  simp [Tri,cross,Cell.flip,xu,xv,xp,xq,x1,x2,x3,x4,q1,q2,q3,q4,←q5,←q6,hz,hq0] at ht
  omega

theorem step_plus {x r k : Cell} (hx : Plus x) (hr : Rcell r) (hz : r.r=0)
    (dr : Data r) (dk : Data k) (ht : Tri x r k.flip) :
    k.u = 1 ∧ k.q=0 := by
  obtain ⟨⟨xu,xv,xp,xq⟩,x1,x2,x3,x4⟩ := hx
  obtain ⟨r1,r2,r3,r4,r5,r6⟩ := hr
  have h0 : r.l=0 ∧ r.p=0 ∧ r.q=0 := by unfold Data Bits at dr;omega
  unfold Data Bits at dk
  simp [Tri,cross,Cell.flip,xu,xv,xp,xq,x1,x2,x3,x4,r1,r2,r3,r4,hz,h0] at ht
  omega

theorem split_plus {x y q : Cell} (hx : Plus x) (hq : Qcell q)
    (hy : Base y) (dy : Data y) (ht : Tri x y q.flip) :
    (q.l=0 → y.u=1) ∧ (q.l=1 → y.u=1 → y.r=1) := by
  obtain ⟨⟨xu,xv,xp,xq⟩,x1,x2,x3,x4⟩ := hx
  obtain ⟨q1,q2,q3,q4,q5,q6⟩ := hq
  obtain ⟨h1,h2⟩ := hy
  unfold Data Bits at dy
  constructor
  · intro h
    simp [Tri,cross,Cell.flip,xu,xv,xp,xq,x1,x2,x3,x4,q1,q2,q3,q4,←q5,←q6,h,h1,h2] at ht
    omega
  · intro h ht'
    simp [Tri,cross,Cell.flip,xu,xv,xp,xq,x1,x2,x3,x4,q1,q2,q3,q4,←q5,←q6,h,h1,h2] at ht
    omega

theorem split_minus {x y q : Cell} (hx : Minus x) (hq : Qcell q) (hz : q.l=1)
    (hy : Base y) (dy : Data y) (ht : Tri x y q.flip) :
    y.u=0 ∧ y.w=0 ∧ y.f=0 ∧ y.r=1 ∧ y.l=1 := by
  obtain ⟨⟨xu,xv,xp,xq⟩,x1,x2,x3,x4⟩ := hx
  obtain ⟨q1,q2,q3,q4,q5,q6⟩ := hq
  obtain ⟨h1,h2⟩ := hy
  unfold Data Bits at dy
  simp [Tri,cross,Cell.flip,xu,xv,xp,xq,x1,x2,x3,x4,q1,q2,q3,q4,←q5,←q6,hz,h1,h2] at ht
  omega


/-- A cut on the left in both words needs a reversed discrepancy at Q
and a negative exterior discrepancy on the R diagonal. -/
theorem shared_left_q {x y q : Cell} (hx : Plain x) (hw : x.w=1) (hf : x.f=1)
    (hq : Qcell q) (hy : Base y) (dx : Data x) (dy : Data y) (dq : Data q)
    (ht : Tri x y q.flip) : Left x ∧ q.l=1 ∧ y.u=0 ∧ y.w=1 ∧ y.f=0 := by
  obtain ⟨xu,xv,xp,xq⟩ := hx
  obtain ⟨q1,q2,q3,q4,q5,q6⟩ := hq
  obtain ⟨h1,h2⟩ := hy
  unfold Data Bits at dx dy dq
  have hl : x.l=x.r := by omega
  have hh : x.r=0 ∨ x.r=1 := by omega
  have hg : q.l=0 ∨ q.l=1 := by omega
  unfold Left Plain
  rcases hh with h|h <;> rcases hg with g|g <;>
    simp [Tri,cross,Cell.flip,xu,xv,xp,xq,hw,hf,hl,h,q1,q2,q3,q4,←q5,←q6,g,h1,h2] at ht <;>
    omega

theorem shared_left_r {x y r : Cell} (hx : Left x) (hr : Rcell r)
    (hc : Plain y ∨ Center y) (hy : y.u≥y.v ∧ y.p≤y.q) (dy : Data y) (dr : Data r)
    (ht : Tri x y r.flip) : r.l=1 ∧ y.u=0 ∧ y.v=0 ∧ y.w=0 ∧ y.f=1 := by
  obtain ⟨⟨xu,xv,xp,xq⟩,x1,x2,x3,x4⟩ := hx
  obtain ⟨r1,r2,r3,r4,r5,r6⟩ := hr
  unfold Plain Center at hc
  unfold Data Bits at dy dr
  have hcases : (r.l=1 ∧ r.r=1 ∧ r.p=r.q) ∨
      (r.l=0 ∧ r.r=0 ∧ r.p=0 ∧ r.q=0) ∨
      (r.l=0 ∧ r.r=1 ∧ r.p=0 ∧ r.q=1) := by omega
  rcases hcases with ⟨h1,h2,h3⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩
  · have hh : r.q=0 ∨ r.q=1 := by omega
    rcases hh with h4|h4 <;>
      simp [Tri,cross,Cell.flip,xu,xv,xp,xq,x1,x2,x3,x4,r1,r2,r3,r4,h1,h2,h3,h4] at ht <;>
      omega
  · simp [Tri,cross,Cell.flip,xu,xv,xp,xq,x1,x2,x3,x4,r1,r2,r3,r4,h1,h2,h3,h4] at ht
    omega
  · simp [Tri,cross,Cell.flip,xu,xv,xp,xq,x1,x2,x3,x4,r1,r2,r3,r4,h1,h2,h3,h4] at ht
    omega

theorem descend_right {y q k : Cell} (hy : Right y) (hq : Qcell q)
    (hz : q.l=1) (hz' : q.p=1) (dk : Data k)
    (ht : Tri y k q) : k.u=0 ∧ k.w=0 ∧ k.f=1 := by
  obtain ⟨⟨yu,yv,yp,yq⟩,y1,y2,y3,y4⟩ := hy
  obtain ⟨q1,q2,q3,q4,q5,q6⟩ := hq
  unfold Data Bits at dk
  simp [Tri,cross,yu,yv,yp,yq,y1,y2,y3,y4,q1,q2,q3,q4,←q5,←q6,hz,hz'] at ht
  omega

theorem step_plus_q {x q k : Cell} (hx : Plus x) (hq : Qcell q) (hz : q.l=0)
    (dq : Data q) (hk : Center k) (ht : Tri x q k.flip) : k.r=k.u := by
  obtain ⟨⟨xu,xv,xp,xq⟩,x1,x2,x3,x4⟩ := hx
  obtain ⟨q1,q2,q3,q4,q5,q6⟩ := hq
  have hh : q.p=0 := by unfold Data Bits at dq;omega
  obtain ⟨h1,h2⟩ := hk
  simp [Tri,cross,Cell.flip,xu,xv,xp,xq,x1,x2,x3,x4,q1,q2,q3,q4,←q5,←q6,hz,hh,h1,h2] at ht
  omega

theorem split_minus_r {x r y : Cell} (hx : Minus x) (hr : Rcell r)
    (hz : r.r=0) (dr : Data r) (hb : y.u=1) (hy : Mark y ∨ (Idle y ∧ y.w=1 ∧ y.l=1))
    (ht : Tri x y r.flip) : y.l=0 := by
  obtain ⟨⟨xu,xv,xp,xq⟩,x1,x2,x3,x4⟩ := hx
  obtain ⟨r1,r2,r3,r4,r5,r6⟩ := hr
  have hh : r.l=0 ∧ r.p=0 ∧ r.q=0 := by unfold Data Bits at dr;omega
  rcases hy with ⟨_,_,he⟩|⟨⟨⟨h1,h2⟩,h3,h4⟩,h5,h6⟩
  · exact he
  · simp [Tri,cross,Cell.flip,xu,xv,xp,xq,x1,x2,x3,x4,r1,r2,r3,r4,hz,hh,
      ←h3,←h4,h5,h6,h1] at ht
    omega

/-- Two unchanged positions separated by a swapped cut have identical
oriented differences. -/
theorem translate {x y k : Cell} (hx : Swap x) (hy : Idle y) (hk : Idle k)
    (ht : Tri x y k.flip) : y.w-y.l = k.w-k.l := by
  obtain ⟨⟨hy1,hy2⟩,hy3,hy4⟩ := hy
  obtain ⟨⟨hk1,hk2⟩,hk3,hk4⟩ := hk
  rcases hx with ⟨⟨xu,xv,xp,xq⟩,x1,x2,x3,x4⟩|⟨⟨xu,xv,xp,xq⟩,x1,x2,x3,x4⟩ <;>
    simp [Tri,cross,Cell.flip,xu,xv,xp,xq,x1,x2,x3,x4,hy1,hy2,hy3,hy4,hk1,hk2,hk3,hk4] at ht <;>
    omega

theorem reflect_swap {x y k : Cell} (hx : Swap x) (hy : Plain y)
    (hno : ¬(y.w=1 ∧ y.f=1)) (dy : Data y) (hk : Mark k)
    (ht : Tri x y k.flip) : (Plus x ∧ Minus y) ∨ (Minus x ∧ Plus y) := by
  obtain ⟨⟨⟨hk1,hk2⟩,hk3,hk4⟩,hk5,hk6⟩ := hk
  have hk7 : k.f=1 := by omega
  have hk8 : k.r=0 := by omega
  unfold Data Bits at dy
  obtain ⟨yu,yv,yp,yq⟩ := hy
  unfold Plus Minus Plain
  rcases hx with ⟨⟨xu,xv,xp,xq⟩,x1,x2,x3,x4⟩|⟨⟨xu,xv,xp,xq⟩,x1,x2,x3,x4⟩ <;>
    simp [Tri,cross,Cell.flip,xu,xv,xp,xq,x1,x2,x3,x4,yu,yv,yp,yq,hk5,hk6,hk7,hk8] at ht <;>
    omega

end Tom41.Outer
