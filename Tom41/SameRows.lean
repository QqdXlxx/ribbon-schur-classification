import Tom41.Distinct

/-!
# The equal-row branch of Tom's first table

Two marked h-tests relate the number of singleton end rows to the
highest two lengths in the expansion. When b = 2 this gives the
precise row count and forces distinct column partitions. Transposition
then reduces this entire boundary to the different-part theorem.
-/

namespace Tom41.Tableaux

open Cut Diagram Families Duality Distinct

namespace SameRows

def endpoint (s : Row) : Int :=
  Ends.delta 1 (s.headD 0) + Ends.delta 1 (s.reverse.headD 0)

private theorem unroll {s : Row} (hs : Valid s) (hl : 2 ≤ s.length) :
    ∃ x t y, s = x :: (t ++ [y]) ∧ 0 < x ∧ 0 < y ∧ Composition t := by
  cases s with
  | nil => simp at hl
  | cons x s =>
    rcases List.eq_nil_or_concat s with rfl|⟨t,y,he⟩
    · simp at hl
    rw [List.concat_eq_append] at he
    subst s
    exact ⟨x,t,y,rfl,hs.2 x (by simp),hs.2 y (by simp),
      fun n hn => hs.2 _ (by simp [hn])⟩

/-- The coefficient test at N−1 reads off both singleton ends. -/
theorem end_mark {s : Row} (hs : Valid s) (hl : 2 ≤ s.length) :
    Ends.signedCount (s.sum-1) s = (-1 : Int)^(s.length-1) * (-endpoint s) := by
  obtain ⟨x,t,y,rfl,hx,hy,ht⟩ := unroll hs hl
  rw [Ends.signedCount_ends (by simp; omega) hx hy _ ht]
  simp only [List.length_cons,List.length_append,List.length_nil,List.sum_cons,List.sum_append,
    List.sum_nil,Nat.add_zero,Nat.zero_add,Nat.add_sub_cancel,endpoint,List.reverse_cons,
    List.reverse_append,List.reverse_nil,List.cons_append,List.nil_append,List.headD_cons]
  congr 1
  unfold Ends.delta
  split <;> split <;> split <;> split <;> split <;> split <;> omega

private theorem bridge_valid {x y : Nat} (hx : 0 < x) (hy : 0 < y) (d : Nat) :
    Valid (bridge x y d) := by
  refine ⟨by simp [bridge],?_⟩
  intro n hn
  simp [bridge,ones,List.mem_replicate] at hn
  omega

theorem row_end_change {α β : Row} {a b d : Nat}
    (hl : Legal α β ([a,b] ++ ones d)) (he : TomNear α β ([a,b] ++ ones d))
    (ha : b ≤ a) (hb : 2 ≤ b) :
    (endpoint α = endpoint β ↔ b ≠ 2) := by
  have va := hl.left_valid
  have vb := hl.right_valid
  have vx := bridge_valid (by omega : 0 < b) (by omega : 0 < a) d
  have vy := bridge_valid (by omega : 0 < b-1) (by omega : 0 < a+1) d
  have href : TomNear (bridge b a d) (bridge (b-1) (a+1) d) ([a,b] ++ ones d) :=
    tom36 Giambelli.rank_two vx.2 vy.2 ⟨a,b,d,hb,ha,rfl,Or.inl ⟨Or.inl rfl,Or.inl rfl⟩⟩
  have h := (change_reference href).mp he
  have len := hl.two_rows (fun e => by subst β; exact no_self _ _ ((near_iff _ _ _).mp he))
  have eq (k : Nat) : Ends.signedCount k α - Ends.signedCount k β =
      Ends.signedCount k (bridge b a d) - Ends.signedCount k (bridge (b-1) (a+1) d) :=
    diff_test va vb vx vy h (Ends.mark k) (fun _ _ p => congrArg Int.ofNat (p.count_eq _))
  have hx : (bridge b a d).sum = α.sum := by
    rw [hl.left_size]
    simp [bridge,Nat.add_comm,Nat.add_left_comm]
  have hy : (bridge (b-1) (a+1) d).sum = α.sum := by
    rw [hl.left_size]
    simp [bridge]; omega
  have hn := hl.right_size.trans hl.left_size.symm
  have e : Ends.signedCount (α.sum-1) α - Ends.signedCount (β.sum-1) β =
      Ends.signedCount ((bridge b a d).sum-1) (bridge b a d) -
      Ends.signedCount ((bridge (b-1) (a+1) d).sum-1) (bridge (b-1) (a+1) d) := by
    rw [hx,hy,hn]; exact eq _
  rw [end_mark va len,end_mark vb (by rw [← hl.len_eq]; exact len),
    end_mark vx (by simp [bridge]),end_mark vy (by simp [bridge]),hl.len_eq,
    show (bridge b a d).length = (bridge (b-1) (a+1) d).length by simp [bridge]] at e
  have e' : endpoint α = endpoint β ↔ endpoint (bridge b a d) = endpoint (bridge (b-1) (a+1) d) := by
    constructor
    · intro hh
      apply Int.neg_inj.mp
      apply Int.eq_of_mul_eq_mul_left (a:=(-1:Int)^((bridge (b-1) (a+1) d).length-1)) (Int.pow_ne_zero (by decide))
      rw [hh] at e; omega
    · intro hh
      apply Int.neg_inj.mp
      apply Int.eq_of_mul_eq_mul_left (a:=(-1:Int)^(β.length-1)) (Int.pow_ne_zero (by decide))
      rw [hh] at e; omega
  rw [e']
  simp [endpoint,bridge,Ends.delta,show a ≠ 1 by omega,show b ≠ 1 by omega]
  omega

private theorem count_bump (s : Row) (hs : Valid s) :
    ((bump s).count 1 : Int) = s.count 1 - Ends.delta 1 (s.headD 0) := by
  cases s with
  | nil => exact False.elim (hs.1 rfl)
  | cons x s =>
    have hx := hs.2 x (by simp)
    have hn : x+1 ≠ 1 := by omega
    rw [bump,List.count_cons_of_ne hn]
    by_cases e : x = 1 <;> simp [Ends.delta,e]

private theorem step (b : Bool) (w : Word) :
    ((decode (b::w)).count 1 : Int) =
      (decode w).count 1 + (if b then 1 else -Ends.delta 1 ((decode w).headD 0)) := by
  cases b
  · simpa [decode,Int.sub_eq_add_neg] using count_bump _ (decode_valid w)
  · simp [decode]

private theorem first (b : Bool) (w : Word) :
    Ends.delta 1 ((decode (b::w)).headD 0) = if b then 1 else 0 := by
  cases b
  · have h := decode_valid w
    cases he : decode w with
    | nil => exact False.elim (h.1 he)
    | cons x s =>
      rw [he] at h
      have hx := h.2 x (by simp)
      simp [decode,he,bump,Ends.delta]; omega
  · simp [decode,Ends.delta]

private theorem last (b c : Bool) (w : Word) :
    Ends.delta 1 ((decode (b::c::w)).reverse.headD 0) =
      Ends.delta 1 ((decode (c::w)).reverse.headD 0) := by
  rw [← decode_reverse,← decode_reverse,List.reverse_cons]
  cases he : (c::w).reverse with
  | nil => simp at he
  | cons x xs => rw [List.cons_append,first,first]

/-- The difference in the two singleton counts determines the number
of singleton end rows once the numbers of rows and columns are fixed. -/
theorem balance (w : Word) (hw : w ≠ []) :
    endpoint (decode w) =
      ((decode w).count 1 : Int) - (decode (w.map (!·))).count 1 -
      w.count true + w.count false + 1 := by
  induction w with
  | nil => contradiction
  | cons b w ih =>
    cases w with
    | nil => cases b <;> decide
    | cons c w =>
      specialize ih (by simp)
      unfold endpoint at ih ⊢
      rw [first,last,step b,List.map_cons,step (!b),List.count_cons (a:=true) (b:=b),List.count_cons (a:=false) (b:=b)]
      rw [first,List.map_cons] at ih
      rw [first,List.map_cons,first]
      cases b <;> cases c <;> simp at ih ⊢ <;> omega

theorem endpoint_eq {α β : Row} (ha : Valid α) (hb : Valid β)
    (hl : 2 ≤ α.length) (hr : α.Perm β) (hc : (transpose α).Perm (transpose β)) :
    endpoint α = endpoint β := by
  have ha' := word_cuts ha
  have hb' := word_cuts hb
  have hlen := hr.length_eq
  have h₁ : word α ≠ [] := by intro e; rw [e] at ha'; simp at ha'; omega
  have h₂ : word β ≠ [] := by intro e; rw [e] at hb'; simp at hb'; omega
  have e (s : Row) : (transpose s).count 1 = (decode ((word s).map (!·))).count 1 := by
    rw [transpose,dual,List.map_reverse,decode_reverse,List.count_reverse]
  have pc := hc.count_eq 1
  rw [e,e] at pc
  have nt := word_total (word α)
  have nu := word_total (word β)
  have hs := hr.sum_nat
  have hv := word_size ha
  have hd := word_size hb
  have ea := balance _ h₁
  have eb := balance _ h₂
  rw [decode_word ha,hr.count_eq,pc] at ea
  rw [decode_word hb] at eb
  omega

theorem distinct_columns_two {α β : Row} {a d : Nat}
    (hl : Legal α β ([a,2] ++ ones d)) (he : TomNear α β ([a,2] ++ ones d))
    (ha : 2 ≤ a) (hr : α.Perm β) : ¬(transpose α).Perm (transpose β) := by
  intro hc
  have hn := hl.two_rows (fun e => by subst β; exact no_self _ _ ((near_iff _ _ _).mp he))
  exact (row_end_change hl he ha (by decide)).mp
    (endpoint_eq hl.left_valid hl.right_valid hn hr hc) rfl

theorem equal_rows_two {α β : Row} {a d : Nat}
    (hl : Legal α β ([a,2] ++ ones d)) (he : TomNear α β ([a,2] ++ ones d))
    (ha : 2 ≤ a) (hr : α.Perm β) : Rows31 α β a 2 d := by
  have h : TomNear α β ([a] ++ twos 1 ++ ones d) := he
  have e := h.distinct_columns hl.left_valid hl.right_valid ha (by decide)
    (distinct_columns_two hl he ha hr)
  rcases e with h | h
  · right; right; left
    simpa [Nat.add_comm 1 d,ones,List.replicate_succ'] using h
  · right; right; right; right
    have hr' := h.reverse_left.reverse_right
    have eq (t : Row) : 1 :: (ones d ++ t) = ones d ++ (1 :: t) := by
      change (1 :: ones d) ++ t = _
      rw [show 1 :: ones d = ones d ++ [1] from List.replicate_succ.symm.trans List.replicate_succ']
      simp
    simp [Nat.add_comm 1 d,rev_ones,show ones 0 = [] from rfl,
      show ones (d+1) = ones d ++ [1] from List.replicate_succ',
      show a-2+1 = a-1 by omega,eq] at hr' ⊢
    exact hr'

end SameRows

theorem TomNear.rows31_two {α β : Row} {a d : Nat}
    (he : TomNear α β ([a,2] ++ ones d)) (hl : Legal α β ([a,2] ++ ones d)) :
    Rows31 α β a 2 d := by
  have ha : 2 ≤ a := (List.pairwise_cons.mp hl.shape.2).1 _ (by simp)
  by_cases hr : α.Perm β
  · exact SameRows.equal_rows_two hl he ha hr
  rcases Distinct.tom39 ha (by decide) hl.left_valid hl.right_valid hr he with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

end Tom41.Tableaux

namespace Tom41.Tableaux.SameRows
open Cut Diagram Families Duality Distinct

def edgeCount (n : Nat) (s : Row) : Int :=
  Ends.delta n (s.headD 0) + Ends.delta n (s.reverse.headD 0)

def incidence (n x y : Nat) := Ends.delta n x + Ends.delta n y

theorem incidence_sum (n : Nat) (s : Row) (hs : s ≠ []) :
    adj (incidence n) s = 2 * Ends.mark n s - edgeCount n s := by
  induction s with
  | nil => contradiction
  | cons x s ih =>
    cases s with
    | nil =>
      rw [Ends.mark_cons]
      simp [adj,edgeCount,Ends.mark]
      omega
    | cons y t =>
      specialize ih (by simp)
      have er : (x :: y :: t).reverse.headD 0 = (y :: t).reverse.headD 0 := by
        rw [List.reverse_cons]
        cases he : (y :: t).reverse with
        | nil => simp at he
        | cons => rfl
      rw [adj,ih,Ends.mark_cons n x,edgeCount,edgeCount,er]
      simp only [List.headD_cons,incidence]
      omega

/-- Positive losses in part multiplicities record precisely the two
rows destroyed by one merge. The new row is larger than either. -/
def loss (n m c : Nat) (t : Row) : Int :=
  if t.length+1 = m then (c - t.count n : Nat) else 0

theorem loss_formula (n : Nat) {s : Row} (hs : Valid s) :
    testRibbon (loss n s.length (s.count n)) (word s) =
      edgeCount n s - 2 * Ends.mark n s := by
  rw [show edgeCount n s - 2 * Ends.mark n s = -adj (incidence n) s by
    rw [incidence_sum _ _ hs.1]; omega]
  apply Distinct.one_merge _ hs
  · intro t ht; simp [loss,ht]
  · intro p x y q he
    subst s
    have hx := hs.2 x (by simp)
    have hy := hs.2 y (by simp)
    have hlen : (p ++ (x+y) :: q).length + 1 = (p ++ x :: y :: q).length := by
      simp; omega
    simp only [loss,hlen,ite_true,List.count_append,List.count_cons,beq_iff_eq,
      incidence,Ends.delta]
    split <;> split <;> split <;> omega

private theorem same_of_counts (x y p q : Nat)
    (e : ∀ n, incidence n x y = incidence n p q) : SamePair x y p q := by
  have ex := e x
  have ey := e y
  have ep := e p
  have eq := e q
  unfold incidence Ends.delta at *
  unfold SamePair
  grind

/-- When the rows are permuted but the ends differ, the expansion
cannot vanish in length R−1. -/
theorem length_upper {α β γ δ : Row} (hα : Valid α) (hβ : Valid β)
    (hγ : Valid γ) (hδ : Valid δ) (h : SameDiff α β γ δ)
    (hr : α.Perm β) (he : ¬Ends.Same α β) (hl : γ.length = δ.length) :
    α.length ≤ γ.length+1 := by
  apply Classical.byContradiction
  intro hn
  apply he
  apply same_of_counts
  intro n
  change edgeCount n α = edgeCount n β
  let f := loss n α.length (α.count n)
  have vanish {s : Row} (hs : Valid s) (hs' : s.length+1 < α.length) :
      testRibbon f (word s) = 0 := by
    have z (t : Row) (ht : t.length ≤ s.length) : f t = 0 := by
      simp [f,loss,show t.length+1 ≠ α.length by omega]
    rw [top _ hs _ (fun t ht => z t (by omega)),z s (by omega)]
  have e := diff_test hα hβ hγ hδ h f (fun x y hp => by simp [f,loss,hp.length_eq,hp.count_eq])
  rw [vanish hγ (by omega),vanish hδ (by omega)] at e
  unfold f at e
  rw [loss_formula _ hα,hr.length_eq,hr.count_eq,loss_formula _ hβ] at e
  unfold Ends.mark at e
  rw [hr.count_eq] at e
  omega

/-- If the reference rows differ as partitions, its leading length
cannot cancel against a permuted pair of that same or lower length. -/
theorem length_lower {α β γ δ : Row} (hα : Valid α) (hβ : Valid β)
    (hγ : Valid γ) (hδ : Valid δ) (h : SameDiff α β γ δ)
    (hr : α.Perm β) (hd : ¬γ.Perm δ) (hl : γ.length = δ.length) :
    γ.length < α.length := by
  apply Classical.byContradiction
  intro hn
  let f : Row → Int := fun s => if s.Perm γ then 1 else 0
  have hf (s t : Row) (p : s.Perm t) : f s = f t := by
    have e : s.Perm γ ↔ t.Perm γ := ⟨p.symm.trans,p.trans⟩
    simp [f,e]
  have e := diff_test hα hβ hγ hδ h f hf
  have aux {s : Row} (hs : Valid s) (hs' : s.length ≤ γ.length) :
      testRibbon f (word s) = f s := by
    apply top _ hs
    intro t ht
    exact ite_eq_right (fun h => by have := h.length_eq; omega)
  have := hr.length_eq
  rw [aux hα (by omega),aux hβ (by omega),aux hγ (by omega),
      aux hδ (by omega),hf _ _ hr] at e
  have hd' : ¬δ.Perm γ := fun p => hd p.symm
  simp [f,hd'] at e

theorem length_exact {α β : Row} {a b d : Nat}
    (hl : Legal α β ([a,b] ++ ones d)) (he : TomNear α β ([a,b] ++ ones d))
    (ha : b ≤ a) (hb : 2 ≤ b) (hr : α.Perm β) : α.length = d+3 := by
  have va := hl.left_valid
  have vb := hl.right_valid
  have vx := bridge_valid (by omega : 0 < b) (by omega : 0 < a) d
  have vy := bridge_valid (by omega : 0 < b-1) (by omega : 0 < a+1) d
  have href : TomNear (bridge b a d) (bridge (b-1) (a+1) d) ([a,b] ++ ones d) :=
    tom36 Giambelli.rank_two vx.2 vy.2 ⟨a,b,d,hb,ha,rfl,Or.inl ⟨Or.inl rfl,Or.inl rfl⟩⟩
  have h := (change_reference href).mp he
  have h₀ : third ([a,b] ++ ones d) ≤ 1 := by
    cases d <;> simp [third,ones,List.replicate_succ]
  have h₁ := ((near_iff _ _ _).mp he).differentEnds hl h₀
  have h₂ : ¬(bridge b a d).Perm (bridge (b-1) (a+1) d) := by
    intro p
    have := p.symm.subset (by simp [bridge] : a+1 ∈ bridge (b-1) (a+1) d)
    simp [bridge,ones,List.mem_replicate] at this
    omega
  have h₃ : (bridge b a d).length = (bridge (b-1) (a+1) d).length := by simp [bridge]
  have hu := length_upper va vb vx vy h hr h₁ h₃
  have lo := length_lower va vb vx vy h hr h₂ h₃
  simp [bridge,ones] at hu lo
  omega

end Tom41.Tableaux.SameRows

namespace Tom41.Tableaux.SameRows
open Cut Diagram Families Duality Distinct

def Splits (s t : Row) : Prop :=
  ∃ x y r, 0 < x ∧ 0 < y ∧ s.Perm (x :: y :: r) ∧ t.Perm ((x+y) :: r)

private def target (t u : Row) : Int := if u.Perm t then 1 else 0

private theorem no_split {s t : Row} (hs : Valid s) (hl : s.length = t.length+1)
    (hn : ¬Splits s t) : testRibbon (target t) (word s) = 0 := by
  have h : adj (fun _ _ => 0) s = 0 := by
    clear hs hl hn
    induction s with
    | nil => rfl
    | cons x s ih => cases s <;> simp [adj,ih]
  rw [← Int.neg_zero,← h]
  apply Distinct.one_merge _ hs
  · intro u hu
    exact ite_eq_right (fun p => hu (by rw [p.length_eq,hl]))
  · intro p x y q e
    subst s
    apply ite_eq_right
    intro ht
    apply hn
    refine ⟨x,y,p ++ q,hs.2 _ (by simp),hs.2 _ (by simp),?_,ht.symm.trans List.perm_middle⟩
    exact List.perm_middle.trans (.cons _ List.perm_middle)

theorem has_split {α β γ δ : Row} (hα : Valid α) (hβ : Valid β)
    (hγ : Valid γ) (hδ : Valid δ) (h : SameDiff α β γ δ)
    (hr : α.Perm β) (hd : ¬γ.Perm δ) (hl : γ.length = δ.length)
    (hl' : α.length = γ.length+1) : Splits α γ := by
  apply Classical.byContradiction
  intro hn
  have hn' : ¬Splits β γ := by
    rintro ⟨x,y,r,hx,hy,p,q⟩
    exact hn ⟨x,y,r,hx,hy,hr.trans p,q⟩
  have hf (s t : Row) (p : s.Perm t) : target γ s = target γ t := by
    have e : s.Perm γ ↔ t.Perm γ := ⟨p.symm.trans,p.trans⟩
    simp [target,e]
  have e := diff_test hα hβ hγ hδ h _ hf
  have aux {s : Row} (hs : Valid s) (hs' : s.length ≤ γ.length) :
      testRibbon (target γ) (word s) = target γ s := by
    apply top _ hs
    intro t ht
    exact ite_eq_right (fun p => by have := p.length_eq; omega)
  rw [no_split hα hl' hn,no_split hβ (hr.length_eq.symm.trans hl') hn',
      aux hγ (by omega),aux hδ (by omega)] at e
  have hd' : ¬δ.Perm γ := fun p => hd p.symm
  simp [target,hd'] at e

private theorem force_part {α : Row} {a b d : Nat}
    (ha : b ≤ a) (hb : 3 ≤ b)
    (hx : Splits α (a :: b :: ones d))
    (hy : Splits α ((a+1) :: (b-1) :: ones d)) : b-1 ∈ α := by
  obtain ⟨x,y,r,hx,hy',p,q⟩ := hx
  have bound (n : Nat) (hn : n ∈ (x+y) :: r) : n ≤ a := by
    have := q.symm.subset hn
    simp [ones,List.mem_replicate] at this
    omega
  have not_mem : a+1 ∉ α := by
    intro h
    have := bound _ (by simp : x+y ∈ (x+y) :: r)
    rcases List.mem_cons.mp (p.subset h) with h|h
    · omega
    rcases List.mem_cons.mp h with h|h
    · omega
    have := bound _ (List.mem_cons_of_mem _ h)
    omega
  obtain ⟨u,v,t,_,_,m,n⟩ := hy
  have e : a+1 = u+v := by
    rcases List.mem_cons.mp (n.subset (by simp : a+1 ∈ (a+1) :: (b-1) :: ones d)) with e|e
    · exact e
    · exact False.elim (not_mem (m.symm.subset (by simp [e])))
  rw [← e] at n
  have ht : b-1 ∈ t := n.cons_inv.subset (by simp)
  exact m.symm.subset (by simp [ht])

private theorem split_of_part {α : Row} {a b d : Nat}
    (ha : b ≤ a) (hb : 3 ≤ b) (hm : b-1 ∈ α)
    (hs : Splits α (a :: b :: ones d)) :
    α.Perm ((b-1) :: 1 :: a :: ones d) ∨
    α.Perm ((b-1) :: (a-b+1) :: b :: ones d) := by
  obtain ⟨x,y,r,hx,hy,p,q⟩ := hs
  have hn : b-1 ∉ r := by
    intro h
    have := q.symm.subset (List.mem_cons_of_mem _ h)
    simp [ones,List.mem_replicate] at this
    omega
  have he : ∃ m, α.Perm ((b-1) :: m :: r) ∧ x+y = b-1+m := by
    have := p.subset hm
    simp [hn] at this
    rcases this with h|h
    · exact ⟨y,by rwa [h],by omega⟩
    · exact ⟨x,by rw [h]; exact p.trans (List.Perm.swap _ _ _),by omega⟩
  obtain ⟨m,pm,em⟩ := he
  have hs := q.symm.subset (by simp : x+y ∈ (x+y) :: r)
  simp [ones,List.mem_replicate] at hs
  rcases show x+y = a ∨ x+y = b by omega with h|h
  · rw [h] at q
    rw [show m = a-b+1 by omega] at pm
    exact Or.inr (pm.trans (.cons _ (.cons _ q.cons_inv.symm)))
  · rw [h] at q
    rw [show m = 1 by omega] at pm
    have hr : (a :: ones d).Perm r := ((List.Perm.swap _ _ _).trans q).cons_inv
    exact Or.inl (pm.trans (.cons _ (.cons _ hr.symm)))

/-- Tom 3.11, possible row multisets. The argument needs no hypothesis
about column partitions. -/
theorem row_options {α β : Row} {a b d : Nat}
    (hl : Legal α β ([a,b] ++ ones d)) (he : TomNear α β ([a,b] ++ ones d))
    (ha : b ≤ a) (hb : 3 ≤ b) (hr : α.Perm β) :
    α.Perm ((b-1) :: 1 :: a :: ones d) ∨
    α.Perm ((b-1) :: (a-b+1) :: b :: ones d) := by
  have va := hl.left_valid
  have vb := hl.right_valid
  have vx := bridge_valid (by omega : 0 < b) (by omega : 0 < a) d
  have vy := bridge_valid (by omega : 0 < b-1) (by omega : 0 < a+1) d
  have href : TomNear (bridge b a d) (bridge (b-1) (a+1) d) ([a,b] ++ ones d) :=
    tom36 Giambelli.rank_two vx.2 vy.2 ⟨a,b,d,by omega,ha,rfl,Or.inl ⟨Or.inl rfl,Or.inl rfl⟩⟩
  have h := (change_reference href).mp he
  have hn : ¬(bridge b a d).Perm (bridge (b-1) (a+1) d) := by
    intro p
    have := p.symm.subset (by simp [bridge] : a+1 ∈ bridge (b-1) (a+1) d)
    simp [bridge,ones,List.mem_replicate] at this
    omega
  have hlen : (bridge b a d).length = (bridge (b-1) (a+1) d).length := by simp [bridge]
  have hl' := length_exact hl he ha (by omega) hr
  have h₁ := has_split va vb vx vy h hr hn hlen (by simp [bridge,ones,hl'])
  have h₂ := has_split vb va vy vx (fun w => by have := h w; omega)
    hr.symm (fun p => hn p.symm) hlen.symm (by rw [← hr.length_eq]; simp [bridge,ones,hl'])
  have p (x y : Nat) : (y :: x :: ones d).Perm (bridge x y d) := by
    change ([y] ++ (x :: ones d)).Perm ((x :: ones d) ++ [y])
    exact List.perm_append_comm
  obtain ⟨x,y,r,hx,hy,h₁,h₂'⟩ := h₁
  obtain ⟨u,v,t,hu,hv,p₁,p₂⟩ := h₂
  have h₃ : Splits α (a :: b :: ones d) := ⟨x,y,r,hx,hy,h₁,(p _ _).trans h₂'⟩
  have h₄ : Splits α ((a+1) :: (b-1) :: ones d) :=
    ⟨u,v,t,hu,hv,hr.trans p₁,(p _ _).trans p₂⟩
  exact split_of_part ha hb (force_part ha hb h₃ h₄) h₃
end Tom41.Tableaux.SameRows

namespace Tom41.Tableaux.SameRows
open Cut Diagram Families Duality Distinct

/-- The endpoint loss is a difference of positive parts of two
multiplicity changes at length R−1. -/
theorem endpoint_loss {α β : Row} {a b d : Nat}
    (hl : Legal α β ([a,b] ++ ones d)) (he : TomNear α β ([a,b] ++ ones d))
    (ha : b ≤ a) (hb : 2 ≤ b) (hr : α.Perm β) (n : Nat) :
    edgeCount n α - edgeCount n β =
      ((α.count n - (bridge b a d).count n : Nat) : Int) -
      ((α.count n - (bridge (b-1) (a+1) d).count n : Nat) : Int) := by
  have va := hl.left_valid
  have vb := hl.right_valid
  have vx := bridge_valid (by omega : 0 < b) (by omega : 0 < a) d
  have vy := bridge_valid (by omega : 0 < b-1) (by omega : 0 < a+1) d
  have href : TomNear (bridge b a d) (bridge (b-1) (a+1) d) ([a,b] ++ ones d) :=
    tom36 Giambelli.rank_two vx.2 vy.2 ⟨a,b,d,hb,ha,rfl,Or.inl ⟨Or.inl rfl,Or.inl rfl⟩⟩
  have h := (change_reference href).mp he
  have hl' := length_exact hl he ha hb hr
  let f := loss n α.length (α.count n)
  have aux (x y : Nat) (hv : Valid (bridge x y d)) :
      testRibbon f (word (bridge x y d)) =
        ((α.count n - (bridge x y d).count n : Nat) : Int) := by
    have hp : (bridge x y d).length+1 = α.length := by simp [bridge,ones,hl']
    rw [top _ hv _ (fun t ht => by simp [f,loss,show t.length+1 ≠ α.length by omega])]
    simp [f,loss,hp]
  have e := diff_test va vb vx vy h f (fun x y p => by simp [f,loss,p.length_eq,p.count_eq])
  rw [aux _ _ vx,aux _ _ vy] at e
  unfold f at e
  rw [loss_formula _ va,hr.length_eq,hr.count_eq,loss_formula _ vb] at e
  unfold Ends.mark at e
  rw [hr.count_eq] at e ⊢
  omega

def AtEnd (n : Nat) (s : Row) : Prop := s.headD 0 = n ∨ s.reverse.headD 0 = n

private theorem strict {n : Nat} {s t : Row} (h : edgeCount n t < edgeCount n s) :
    AtEnd n s := by
  unfold edgeCount Ends.delta at h
  unfold AtEnd
  split at h <;> split at h <;> split at h <;> split at h <;> omega

/-- Recover an end on each side together with the allowed row multiset. -/
theorem end_options {α β : Row} {a b d : Nat}
    (hl : Legal α β ([a,b] ++ ones d)) (he : TomNear α β ([a,b] ++ ones d))
    (ha : b ≤ a) (hb : 3 ≤ b) (hr : α.Perm β) :
    AtEnd (b-1) α ∧
    ((α.Perm ((b-1) :: 1 :: a :: ones d) ∧ AtEnd a β) ∨
     (α.Perm ((b-1) :: (a-b+1) :: b :: ones d) ∧ AtEnd b β)) := by
  have op := row_options hl he ha hb hr
  have e := endpoint_loss hl he ha (by omega) hr
  have hn : b-1 ∈ α := by
    rcases op with p|p <;> exact p.symm.subset (by simp)
  have hz : b-1 ∉ bridge b a d := by
    simp [bridge,ones,List.mem_replicate]
    omega
  have hp : 0 < (bridge (b-1) (a+1) d).count (b-1) :=
    List.count_pos_iff.mpr (by simp [bridge])
  have h₁ := e (b-1)
  rw [List.count_eq_zero.mpr hz] at h₁
  have h₂ := List.count_pos_iff.mpr hn
  refine ⟨strict (t:=β) (by omega),?_⟩
  have end_right (n : Nat) (hn : n ∈ α) (hm : n = a ∨ n = b) : AtEnd n β := by
    have hx : 0 < (bridge b a d).count n := List.count_pos_iff.mpr (by simp [bridge]; omega)
    have hy : n ∉ bridge (b-1) (a+1) d := by
      simp [bridge,ones,List.mem_replicate]
      omega
    have h₃ := e n
    rw [List.count_eq_zero.mpr hy] at h₃
    have h₄ := List.count_pos_iff.mpr hn
    exact strict (t:=α) (by omega)
  rcases op with p|p
  · exact Or.inl ⟨p,end_right _ (p.symm.subset (by simp)) (Or.inl rfl)⟩
  · exact Or.inr ⟨p,end_right _ (p.symm.subset (by simp)) (Or.inr rfl)⟩

end Tom41.Tableaux.SameRows
