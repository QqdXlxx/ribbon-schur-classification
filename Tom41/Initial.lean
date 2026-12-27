import Tom41.Jacobi

/-! # The lowest layer of Jacobi–Trudi

Reverse the rows and place all columns giving a zero displacement first.
The degree bound forces each of those pairings. The remaining square
has strictly positive displacements and is the Frobenius determinant.
-/

namespace Tom41.Initial
open Tableaux Tableaux.HIndep Descent Sumset Jacobi Leading Cut

abbrev Test := Row → Int
def insert (F : Test) (x : Nat) (a : Row) : Int :=
  total (List.range (a.length+1)) fun i => (-1)^i * F (a.insertIdx i x)

def alt (s : Row) (F : Test) := total (signed s) fun p => p.1 * F p.2

theorem insert_nil (F : Test) (x : Nat) : insert F x [] = F [x] := by
  simp [insert,total,List.range_succ]

theorem insert_cons (F : Test) (x y : Nat) (a : Row) :
    insert F x (y::a) = F (x::y::a) - insert (fun l => F (y::l)) x a := by
  unfold insert
  rw [List.range_succ_eq_map,tot_cons]
  simp only [total,List.map_map,Function.comp_def,List.length_cons,Int.pow_succ,
    Int.pow_zero,Int.one_mul,List.insertIdx_zero,List.insertIdx_succ_cons,Int.mul_neg,
    Int.mul_one, Int.neg_mul, Int.sub_eq_add_neg]
  exact congrArg (_ + ·) (tot_neg _ _)

theorem insert_sub (F G : Test) (x : Nat) (a : Row) :
    insert (fun l => F l - G l) x a = insert F x a - insert G x a := by
  induction a generalizing F G with
  | nil => simp [insert_nil]
  | cons y u ih =>
    rw [insert_cons,insert_cons,insert_cons,
        ih (fun u => F (y::u)) (fun u => G (y::u))]
    omega

theorem insert_swap (F : Test) (x y : Nat) (a : Row) :
    insert (insert F x) y a = -insert (insert F y) x a := by
  induction a generalizing F with
  | nil => simp only [insert_nil,insert_cons]; omega
  | cons b a ih =>
    have hh (x : Nat) : (fun t => insert F x (b::t)) =
      fun t => F (x::b::t) - insert (fun u => F (b::u)) x t := funext (insert_cons F x b)
    rw [insert_cons,insert_cons (insert F y),hh x,hh y,
        insert_sub (fun t => F (x::b::t)),insert_sub (fun t => F (y::b::t)),ih,
        insert_cons F x y,insert_cons F y x]
    simp only [insert_cons]
    omega

theorem alt_cons (s : Row) (F : Test) (x : Nat) :
    alt (x::s) F = alt s (insert F x) := by
  unfold alt
  rw [signed]
  generalize signed s = ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons]
    rw [tot_cons p]
    unfold total at *
    rw [List.map_append,List.sum_append,ih,List.map_map]
    simp only [Function.comp_def,Int.mul_assoc]
    exact congrArg (· + _) (tot_mul _ _ _)

theorem alt_congr (s : Row) {F G : Test} (h : ∀ t, t.Perm s → F t = G t) :
    alt s F = alt s G := by
  apply tot_congr
  intro p hp
  rw [h p.2 (signed_perm hp)]

theorem alt_scale (s : Row) (F : Test) (c : Int) :
    alt s (fun t => c * F t) = c * alt s F := by
  unfold alt
  rw [← tot_mul]
  apply tot_congr
  intro p hp
  rw [← Int.mul_assoc,← Int.mul_assoc,Int.mul_comm p.1 c]

def UnitSign (s : Int) : Prop := s = 1 ∨ s = -1

theorem UnitSign.mul {s t : Int} (hs : UnitSign s) (ht : UnitSign t) : UnitSign (s*t) := by
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> unfold UnitSign <;> decide

theorem parity (n : Nat) : UnitSign ((-1)^n) := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih => rw [Int.pow_succ]; exact ih.mul (Or.inr rfl)

theorem alt_perm {s t : Row} (p : s.Perm t) :
    ∃ ε, UnitSign ε ∧ ∀ F, alt s F = ε * alt t F := by
  induction p with
  | nil => exact ⟨1,Or.inl rfl,by simp⟩
  | cons x _ ih =>
    obtain ⟨e,h,g⟩ := ih
    exact ⟨e,h,fun F => by rw [alt_cons,alt_cons,g]⟩
  | swap x y t =>
    refine ⟨-1,Or.inr rfl,fun F => ?_⟩
    rw [alt_cons,alt_cons,alt_cons,alt_cons,← alt_scale]
    exact alt_congr t (fun l _ => by rw [insert_swap,Int.neg_one_mul])
  | trans _ _ h g =>
    obtain ⟨s,hs,h⟩ := h
    obtain ⟨t,ht,g⟩ := g
    exact ⟨s*t,hs.mul ht,fun F => by rw [h,g,Int.mul_assoc]⟩

theorem insert_reverse (F : Test) (x : Nat) (a : Row) :
    insert (fun l => F l.reverse) x a = (-1)^a.length * insert F x a.reverse := by
  unfold insert total
  rw [List.length_reverse,← List.sum_reverse]
  have e := tot_mul (List.range (a.length+1))
    (fun i => (-1)^i * F (a.reverse.insertIdx i x)) ((-1)^a.length)
  unfold total at e
  rw [← e]
  apply congrArg List.sum
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [List.length_reverse,List.length_map,List.length_range] at hi hj
  rw [List.getElem_reverse,List.getElem_map,List.getElem_range,List.getElem_map,List.getElem_range]
  simp only [List.length_map,List.length_range,Nat.add_sub_cancel]
  rw [ins_reverse a x _ (by omega),show a.length-(a.length-i) = i by omega,← Int.mul_assoc]
  have h : (-1:Int)^a.length * (-1)^i = (-1)^(a.length-i) := by
    rw [← Int.pow_add,show a.length+i=a.length-i+2*i by omega,Int.pow_add,Int.pow_mul]
    simp [Int.one_pow]
  rw [h]

theorem alt_reverse (s : Row) :
    ∃ ε, UnitSign ε ∧ ∀ F, alt s (fun l => F l.reverse) = ε * alt s F := by
  induction s with
  | nil => exact ⟨1,Or.inl rfl,fun F => by simp [alt,signed]⟩
  | cons x s ih =>
    obtain ⟨e,he,h⟩ := ih
    refine ⟨(-1)^s.length * e,(parity _).mul he,fun F => ?_⟩
    rw [alt_cons,alt_cons,Int.mul_assoc,← h,← alt_scale]
    exact alt_congr _ (fun l hl => by rw [insert_reverse,hl.length_eq])

def test (a e t : Row) : Int :=
  if allowed e t then mult a (trim (entries e t)) else 0

theorem eval (ν a : Row) :
    evaluate (expansion ν) (mult a) = alt (starts ν) (test a (ends ν)) := by
  unfold evaluate expansion alt
  let g := fun p : Int × Row => p.1 * mult a (trim (entries (ends ν) p.2))
  let b := fun p : Int × Row => allowed (ends ν) p.2
  have h : total ((signed (starts ν)).filter b) g = _ := (tot_ite _ b g).symm
  simp only [g,b,total] at h
  simp only [total,List.map_map,Function.comp_def]
  rw [h]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  cases h : allowed (ends ν) x.2 <;> simp [test,h]

theorem test_rev {e t : Row} (h : e.length = t.length) (a : Row) :
    test a e.reverse t.reverse = test a e t := by
  unfold test allowed entries trim
  rw [← List.reverse_zipWith h,← List.reverse_zipWith h,List.all_reverse,List.filter_reverse]
  split
  · exact Paths.single_perm (List.reverse_perm _) a
  · rfl

theorem mult_length {a t : Row} (h : a.length ≠ t.length) : mult a t = 0 := by
  apply tot_zero
  intro p hp
  exact ite_eq_right (fun e => h ((signed_perm hp).length_eq.symm.trans (congrArg List.length e)))

theorem high {e t : Row} {n : Nat} (he : ∀ i ∈ e, n ≤ i) (ht : ∀ i ∈ t, i < n)
    (hl : e.length = t.length) :
    allowed e t = true ∧ trim (entries e t) = indices (e.map (· - n)) (t.map (fun x => n-1-x)) := by
  induction e generalizing t with
  | nil => simp [allowed,trim,entries,indices]
  | cons x e ih =>
    match t with
    | [] => simp at hl
    | y :: t =>
      have h₁ := he x (by simp)
      have h₂ := ht y (by simp)
      obtain ⟨h,r⟩ := ih (fun i hi => he i (by simp [hi]))
        (fun i hi => ht i (by simp [hi])) (Nat.succ.inj hl)
      change (decide (y ≤ x) && allowed e t) = true ∧
        trim ((x-y) :: entries e t) =
        (x-n+(n-1-y)+1) :: indices (e.map (· - n)) (t.map (fun i => n-1-i))
      rw [h,← r,show x-n+(n-1-y)+1=x-y by omega]
      simp [trim,show y ≤ x by omega,show x-y ≠ 0 by omega]

theorem lower {e t : Row} {n : Nat} (s : Row) (he : ∀ i ∈ e, n ≤ i) (ht : ∀ i ∈ t, i < n)
    (hl : (s ++ e).length = t.length) :
    e.length ≤ (trim (entries (s ++ e) t)).length := by
  induction s generalizing t with
  | nil =>
    simp only [List.nil_append] at hl ⊢
    rw [(high he ht hl).2]
    simp [indices,hl]
  | cons x s ih =>
    match t with
    | [] => simp at hl
    | y::t =>
      have h := ih (fun i hi => ht i (by simp [hi])) (Nat.succ.inj hl)
      change e.length ≤ (trim ((x-y) :: entries (s ++ e) t)).length
      unfold trim at *
      rw [List.filter_cons]
      split
      · rw [List.length_cons]; omega
      · exact h

theorem forced {e a l t : Row} {x y n : Nat} (he : ∀ i ∈ e, n ≤ i) (ht : ∀ i ∈ t, i < n)
    (hl : (l ++ e).length = t.length) (ha : a.length ≤ e.length) (hy : y ≠ x) :
    test a (x :: (l ++ e)) (y::t) = 0 := by
  unfold test
  split
  next h =>
    have hxy : y < x := by
      change (decide (y ≤ x) && allowed _ _) = true at h
      simp at h
      omega
    have h := lower l he ht hl
    apply mult_length
    change a.length ≠ (trim ((x-y)::entries (l++e) t)).length
    unfold trim at *
    rw [List.filter_cons_of_pos (by simp;omega),List.length_cons]
    omega
  · rfl

theorem peel {e a l s : Row} {n : Nat} (he : ∀ i ∈ e, n ≤ i)
    (hs : ∀ i ∈ l ++ s, i < n) (hd : (l ++ s).Nodup)
    (hl : e.length = s.length) (ha : a.length ≤ e.length) :
    alt (l ++ s) (test a (l ++ e)) = alt s (test a e) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
    have ht (i) (hi : i ∈ l ++ s) := hs i (List.mem_cons_of_mem x hi)
    rw [List.cons_append,List.cons_append,alt_cons,← ih ht hd]
    apply alt_congr
    intro t hp
    let F := test a (x::(l++e))
    have h : insert F x t = F (x::t) := by
      unfold insert
      rw [tot_at (x:=0) (List.nodup_range) (by simp)]
      · simp
      intro i hi hn'
      have hi' := Nat.le_of_lt_succ (List.mem_range.mp hi)
      have hmem (b) (hb : b ∈ t.insertIdx i x) : b < n := by
        rcases (List.mem_insertIdx hi').mp hb with rfl|hb
        · exact hs _ (List.mem_cons_self)
        · exact ht b (hp.mem_iff.mp hb)
      have hlen : (l ++ e).length = t.length := by simp [hp.length_eq,hl]
      cases i with
      | zero => contradiction
      | succ i =>
        cases t with
        | nil => simp at hi'
        | cons y t =>
          rw [List.insertIdx_succ_cons] at hmem ⊢
          have hy : y ≠ x := fun eq => hn (hp.mem_iff.mp (by simp [eq]))
          have hw : (l++e).length = (t.insertIdx i x).length := by
            rw [(List.perm_insertIdx x t (Nat.le_of_succ_le_succ hi')).length_eq];exact hlen
          rw [show F (y::t.insertIdx i x) = 0 from forced he
              (fun b hb => hmem b (List.mem_cons_of_mem y hb)) hw ha hy,Int.mul_zero]
    rw [h]
    simp [F,test,entries,trim,allowed]

def arms (n : Nat) (e : Row) := e.map (· - n)
def legs (n : Nat) (s : Row) := s.map (fun i => n-1-i)

theorem high_eval {e s a : Row} {n : Nat} (he : ∀ i ∈ e, n ≤ i)
    (hs : ∀ i ∈ s, i < n) (hl : e.length = s.length) :
    alt s (test a e) = if a.length = (arms n e).length then det (arms n e) (legs n s) a else 0 := by
  have eq : alt s (test a e) = det (arms n e) (legs n s) a := by
    unfold det legs
    rw [signed_map,List.map_map]
    apply tot_congr
    intro p hp
    obtain ⟨h₁,h₂⟩ := high he (fun i hi => hs i ((signed_perm hp).mem_iff.mp hi))
      (hl.trans (signed_perm hp).length_eq.symm)
    simp only [Function.comp_def,test,h₁,ite_true,h₂,arms]
  split
  · exact eq
  next hne =>
    apply tot_zero
    intro p hp
    have hp' := (signed_perm hp).length_eq
    obtain ⟨h₁,h₂⟩ := high he (fun i hi => hs i ((signed_perm hp).mem_iff.mp hi))
      (hl.trans hp'.symm)
    simp only [test,h₁,ite_true,h₂]
    rw [mult_length,Int.mul_zero]
    simpa [indices,arms,hp',hl] using hne

theorem total_indices {e s : Row} {n : Nat} (he : ∀ i ∈ e, n ≤ i)
    (hs : ∀ i ∈ s, i < n) (hl : e.length = s.length) :
    (indices (arms n e) (legs n s)).sum + s.sum = e.sum := by
  induction e generalizing s with
  | nil =>
    have := List.length_eq_zero_iff.mp hl.symm
    simp [this,arms,indices]
  | cons x e ih =>
    match s with
    | [] => simp at hl
    | y :: s =>
      have hx := he x (by simp)
      have hy := hs y (by simp)
      have h := ih (fun i hi => he _ (by simp [hi])) (fun i hi => hs _ (by simp [hi]))
        (Nat.succ.inj hl)
      simp only [indices,arms,legs,List.map_cons,List.zipWith_cons_cons,List.sum_cons] at h ⊢
      omega

theorem decompose (n : Nat) {t : Row} (ht : t.Pairwise (· < ·)) :
    ∃ l e : Row, t = l ++ e ∧ (∀ x ∈ l, x < n) ∧ (∀ x ∈ e, n ≤ x) := by
  induction t with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons x t ih =>
    obtain ⟨hx,ht⟩ := List.pairwise_cons.mp ht
    by_cases h : x < n
    · obtain ⟨l,e,he,hl,hr⟩ := ih ht
      exact ⟨x::l,e,by rw [he];rfl,by simp [h]; exact hl,hr⟩
    · refine ⟨[],x::t,rfl,by simp,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · omega
      have := hx y hy
      omega

theorem complement {n : Nat} {l : Row} (hl : l.Pairwise (· < ·))
    (hm : ∀ x ∈ l, x < n) :
    ∃ s : Row, (List.range n).reverse.Perm (l ++ s) ∧ s.Pairwise (· > ·) := by
  let s := (List.range n).reverse.filter (fun x => !l.contains x)
  have h0 : (List.range n).reverse.Pairwise (· > ·) :=
    List.pairwise_reverse.mpr List.pairwise_lt_range
  have hh : s.Pairwise (· > ·) := h0.filter _
  have hd : (l ++ s).Nodup := by
    rw [List.nodup_append]
    refine ⟨hl.imp (fun h => Nat.ne_of_lt h),hh.imp (fun h => Nat.ne_of_gt h),?_⟩
    intro x hx y hy hxy
    subst y
    simp [s,hx] at hy
  refine ⟨s,(List.perm_ext_iff_of_nodup (h0.imp (fun h => Nat.ne_of_gt h)) hd).mpr ?_,hh⟩
  intro x
  by_cases hx : x ∈ l
  · simp [hx,hm x hx]
  simp [s,hx]

theorem starts_cons (a : Nat) (s : Row) : starts (a::s) = s.length :: starts s := by
  simp [starts,List.range_succ]

theorem ends_cons (a : Nat) (s : Row) : ends (a::s) = (a+s.length) :: ends s := by
  simp [ends,starts_cons]

theorem end_info (ν : Row) (hp : Partition ν) :
    (ends ν).Pairwise (· > ·) ∧ (ends ν).length = ν.length ∧
      (ends ν).sum = ν.sum + (starts ν).sum ∧
      ∀ x ∈ ends ν, ∃ a ∈ ν, x < a + ν.length := by
  induction ν with
  | nil => simp [ends,starts]
  | cons a s ih =>
    obtain ⟨h₀,h₁⟩ := List.pairwise_cons.mp hp.2
    obtain ⟨hh,hl,hw,hb⟩ := ih ⟨fun i hi => hp.1 i (by simp [hi]),h₁⟩
    rw [ends_cons,starts_cons,List.pairwise_cons]
    refine ⟨⟨?_,hh⟩,by simp [hl],by simp [hw];omega,?_⟩
    · intro y hy
      obtain ⟨z,hz,hlt⟩ := hb y hy
      have := h₀ z hz
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨a,by simp,by simp⟩
      obtain ⟨z,hz,hlt⟩ := hb x hx
      exact ⟨z,by simp [hz],by simp;omega⟩

theorem rank {ν l e : Row} (hp : Partition ν) (h : 3 ≤ third ν)
    (ht : (ends ν).reverse = l ++ e) (hl : ∀ x ∈ l, x < ν.length) : 3 ≤ e.length := by
  have keep (x : Nat) (hx : x ∈ ends ν) (h₁ : ν.length ≤ x) : x ∈ e := by
    have := List.mem_reverse.mpr hx
    rw [ht] at this
    exact (List.mem_append.mp this).resolve_left (fun h => (Nat.not_lt.mpr h₁) (hl x h))
  match ν with
  | []|[_]|[_,_] => simp [third] at h
  | a::b::c::s =>
    change 3 ≤ c at h
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp hp.2
    have hab := ha b (by simp)
    have hbc := (List.pairwise_cons.mp hb).1 c (by simp)
    rw [ends_cons,ends_cons,ends_cons] at keep
    simp only [List.length_cons] at keep
    have i := keep (a+(s.length+1+1)) (by simp) (by omega)
    have j := keep (b+(s.length+1)) (by simp) (by omega)
    have k := keep (c+s.length) (by simp) (by omega)
    match e with
    | []|[_]|[_,_] => simp at i j k <;> omega
    | _::_::_::_ => simp

theorem layer {ν : Row} (hp : Partition ν) (hd : 3 ≤ third ν) :
    ∃ (u v : Row) (ε : Int), 3 ≤ u.length ∧ u.length = v.length ∧
      u.Pairwise (· < ·) ∧ v.Pairwise (· < ·) ∧ ν.sum = (indices u v).sum ∧ UnitSign ε ∧
      ∀ a : Row, a.length ≤ u.length →
        evaluate (expansion ν) (mult a) = if a.length = u.length then ε * det u v a else 0 := by
  obtain ⟨hs,hl,hw,_⟩ := end_info ν hp
  have ht : (ends ν).reverse.Pairwise (· < ·) := List.pairwise_reverse.mpr hs
  obtain ⟨l,e,he,hsmall,hbig⟩ := decompose ν.length ht
  have hr := rank hp hd he hsmall
  rw [he,List.pairwise_append] at ht
  obtain ⟨s,hp',hs'⟩ := complement ht.1 hsmall
  have pp : (starts ν).Perm (l++s) := hp'
  have nd : (l++s).Nodup := pp.nodup (List.reverse_perm _ |>.symm.nodup List.nodup_range)
  have bound : ∀ x ∈ l++s, x < ν.length := by
    intro x hx
    simpa [starts] using pp.mem_iff.mpr hx
  have small (x) (h : x ∈ s) := bound x (List.mem_append_right _ h)
  have same : e.length = s.length := by
    have := pp.length_eq
    have h := congrArg List.length he
    simp [starts,hl] at h this
    omega
  obtain ⟨r,r₀,rev⟩ := alt_reverse (starts ν)
  obtain ⟨t,t₀,sw⟩ := alt_perm pp
  refine ⟨arms ν.length e,legs ν.length s,r*t,by simpa [arms],by simp [arms,legs,same],
    ?_,?_,?_,r₀.mul t₀,?_⟩
  · rw [arms,List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {x y} hx _ h => by have := hbig x hx;omega) ht.2.1
  · rw [legs,List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {x y} hx _ h => by have := small x hx;omega) hs'
  · have hu := total_indices hbig small same
    have h₁ := congrArg List.sum he
    have h₂ := pp.sum_nat
    rw [List.sum_reverse,List.sum_append] at h₁
    rw [List.sum_append] at h₂
    omega
  · intro a ha
    have hv : alt (starts ν) (test a (ends ν)) =
        alt (starts ν) (fun b => test a (ends ν).reverse b.reverse) := by
      apply alt_congr
      intro b hb
      exact (test_rev (by simp [hb.length_eq,starts,hl]) a).symm
    rw [eval,hv,rev,sw,he,peel hbig bound nd same (by simpa [arms] using ha),
      high_eval hbig small same]
    split <;> simp [Int.mul_assoc]

theorem initial_of_jacobi
    (jt : ∀ ν : Row, Partition ν → Represents ν (expansion ν)) : InitialSchur := by
  intro ν hp hd
  obtain ⟨u,v,ε,hr,hl,hu,hv,hw,hε,h⟩ := layer hp hd
  exact ⟨_,u,v,ε,jt ν hp,hr,hl,hu,hv,hw,hε,fun a _ _ ha => h a ha⟩

end Tom41.Initial
