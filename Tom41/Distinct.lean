import Tom41.DifferentEnds
import Tom41.RankTwo

/-!
# Different row partitions in Tom's Theorem 3.9

For a target with third part at most one, the top two lengths of the
complete homogeneous expansion suffice to identify the positive ribbon.
The negative ribbon is recovered from its end rows and end columns.
This proof uses the straight-tableau identity for (3.1) and (3.2) and
works with arbitrary finite lists of positive parts.
-/

namespace Tom41.Tableaux

open Cut Diagram Families Duality

namespace Distinct

private theorem splitValid {x y : Nat} {s : Row} (h : Valid (x :: y :: s)) :
    0 < x ∧ 0 < y ∧ Valid (y :: s) ∧ Valid ((x+y) :: s) := by
  have hx := h.2 x (by simp)
  have hy := h.2 y (by simp)
  refine ⟨hx,hy,⟨by simp,fun i hi => h.2 _ (List.mem_cons_of_mem _ hi)⟩,by simp,?_⟩
  intro i hi
  rcases List.mem_cons.mp hi with rfl | hi
  · omega
  · exact h.2 i (by simp [hi])

/-- All terms except the unmerged composition have strictly fewer rows. -/
theorem top (s : Row) (hs : Valid s) (f : Row → Int)
    (hz : ∀ t : Row, t.length < s.length → f t = 0) :
    testRibbon f (word s) = f s := by
  match s with
  | [] => exact False.elim (hs.1 rfl)
  | [x] => exact Ends.test_one _ (hs.2 _ (by simp))
  | x :: y :: s =>
    obtain ⟨hx,hy,h₁,h₂⟩ := splitValid hs
    rw [Ends.test_cons _ hx hy,top _ h₁ _ (fun t ht => hz _ (by simpa using ht)),
      top _ h₂ _ (fun t ht => hz _ (by simp at ht ⊢; omega)),hz ((x+y) :: s) (by simp),Int.sub_zero]
termination_by s.length
decreasing_by all_goals simp

private def detect (x t : Row) : Int := if t.Perm x then 1 else 0

private theorem detect_perm (x : Row) (t u : Row) (h : t.Perm u) :
    detect x t = detect x u := by
  have e : t.Perm x ↔ u.Perm x := ⟨h.symm.trans,h.trans⟩
  simp [detect,e]

private theorem detect_top (x : Row) {s : Row} (hs : Valid s) (h : s.length ≤ x.length) :
    testRibbon (detect x) (word s) = detect x s := by
  apply top _ hs
  intro t ht
  have hn : ¬t.Perm x := fun e => by have := e.length_eq; omega
  simp [detect,hn]

private theorem identify_left {α β γ δ : Row} (ha : Valid α) (hb : Valid β)
    (hg : Valid γ) (hd : Valid δ) (h : SameDiff α β γ δ)
    (hab : α.length = β.length) (hgd : γ.length = δ.length)
    (hne : ¬α.Perm β) (hle : γ.length ≤ α.length) : α.Perm γ := by
  have e := diff_test ha hb hg hd h _ (detect_perm α)
  rw [detect_top _ ha (by omega),detect_top _ hb (by omega),
    detect_top _ hg (by omega),detect_top _ hd (by omega)] at e
  have hn : ¬β.Perm α := fun p => hne p.symm
  simp only [detect,List.Perm.refl,ite_true,hn,ite_false] at e
  by_cases he : γ.Perm α
  · exact he.symm
  simp only [he,ite_false] at e
  split at e <;> omega

/-- The highest-length terms of two noncancelling differences agree
individually, even when the two lengths are not known to agree in advance. -/
theorem top_partitions {α β γ δ : Row} (ha : Valid α) (hb : Valid β)
    (hg : Valid γ) (hd : Valid δ) (h : SameDiff α β γ δ)
    (hab : α.length = β.length) (hgd : γ.length = δ.length)
    (hne : ¬α.Perm β) (hneq : ¬γ.Perm δ) : α.Perm γ ∧ β.Perm δ := by
  have p : α.Perm γ := by
    rcases Nat.le_total γ.length α.length with hle | hle
    · exact identify_left ha hb hg hd h hab hgd hne hle
    · exact (identify_left hg hd ha hb (fun w => (h w).symm) hgd hab hneq hle).symm
  refine ⟨p,identify_left hb ha hd hg ?_ hab.symm hgd.symm (fun q => hne q.symm) ?_⟩
  · intro w; have := h w; omega
  · have := p.length_eq; omega

/-- Sum a weight over adjacent pairs of consecutive rows. -/
def adj (g : Nat → Nat → Int) : Row → Int
  | x :: y :: t => g x y + adj g (y :: t)
  | _ => 0

/-- A term of length R-1 is a single adjacent merge, of sign minus.
The test on the resulting composition is allowed to depend on the two
rows merged. -/
theorem one_merge (s : Row) (hs : Valid s) (f : Row → Int) (g : Nat → Nat → Int)
    (hz : ∀ t : Row, t.length + 1 ≠ s.length → f t = 0)
    (hm : ∀ (p : Row) (x y : Nat) (q : Row), s = p ++ x :: y :: q →
      f (p ++ (x+y) :: q) = g x y) :
    testRibbon f (word s) = -adj g s := by
  match s with
  | [] => exact False.elim (hs.1 rfl)
  | [x] => rw [Ends.test_one _ (hs.2 _ (by simp)),hz _ (by simp)]; simp [adj]
  | x :: y :: s =>
    obtain ⟨hx,hy,h₁,h₂⟩ := splitValid hs
    rw [Ends.test_cons _ hx hy,one_merge _ h₁ _ g _ _,
      top _ h₂ _ (fun t ht => hz _ (by simp at ht ⊢; omega)),
      show f ((x+y) :: s) = g x y from hm [] _ _ s rfl,adj]
    · omega
    · exact fun t ht => hz _ (by simpa using ht)
    · intro p u v q he
      exact hm (x :: p) u v q (congrArg (x :: ·) he)
termination_by s.length
decreasing_by all_goals simp

/-- Condition on the largest row and on the drop in the number of ones. -/
def layer (a d k : Nat) (s : Row) : Int :=
  if s.length = d+1 ∧ s.count 1 + k = d ∧ s.all (· ≤ a) then 1 else 0

def touch (a k x y : Nat) : Int :=
  if x+y ≤ a ∧ (if x=1 then 1 else 0) + (if y=1 then 1 else 0) = k then 1 else 0

private theorem layer_perm (a d k : Nat) (s t : Row) (h : s.Perm t) :
    layer a d k s = layer a d k t := by
  simp only [layer,h.length_eq,h.count_eq,h.all_eq]

private theorem layer_low {a d : Nat} {s : Row} (k : Nat) (hs : Valid s)
    (hl : s.length = d+2) (h1 : s.count 1 = d) (hc : ∀ n ∈ s, n ≤ a) :
    testRibbon (layer a d k) (word s) = -adj (touch a k) s := by
  apply one_merge _ hs
  · intro t ht
    have : t.length ≠ d+1 := by omega
    simp [layer,this]
  · intro p x y q he
    subst s
    have hx := hs.2 x (by simp)
    have hy := hs.2 y (by simp)
    have hp : ∀ n ∈ p, n ≤ a := fun n hn => hc n (by simp [hn])
    have hq : ∀ n ∈ q, n ≤ a := fun n hn => hc n (by simp [hn])
    have ha : (p ++ (x+y) :: q).all (· ≤ a) = true ↔ x+y ≤ a := by
      rw [List.all_eq_true]
      constructor
      · intro h; exact of_decide_eq_true (h (x+y) (by simp))
      · intro h n hn
        apply decide_eq_true
        rcases List.mem_append.mp hn with hn | hn
        · exact hp _ hn
        rcases List.mem_cons.mp hn with rfl | hn
        · exact h
        · exact hq _ hn
    have hlen : (p ++ (x+y) :: q).length = d+1 := by simp at hl ⊢; omega
    have hcount : (p ++ (x+y) :: q).count 1 + k = d ↔
        (if x=1 then 1 else 0) + (if y=1 then 1 else 0) = k := by
      simp only [List.count_append,List.count_cons_of_ne (show x+y ≠ 1 by omega)]
      simp only [List.count_append,List.count_cons,beq_iff_eq] at h1
      omega
    unfold layer touch
    simp only [hlen,true_and,hcount,ha,and_comm]

private theorem layer_high {a d : Nat} {s : Row} (k : Nat) (hs : Valid s)
    (hl : s.length = d+2) (hc : a+1 ∈ s) :
    testRibbon (layer a d k) (word s) = 0 := by
  have e : adj (fun _ _ => 0) s = 0 := by
    clear hs hl hc
    induction s with
    | nil => rfl
    | cons x s ih => cases s <;> simp [adj,ih]
  rw [← Int.neg_zero,← e]
  apply one_merge _ hs
  · intro t ht
    have : t.length ≠ d+1 := by omega
    simp [layer,this]
  · intro p x y q he
    subst s
    have hn : ¬ (p ++ (x+y) :: q).all (· ≤ a) = true := by
      rw [List.all_eq_true]
      intro h
      simp only [decide_eq_true_eq] at h
      have := h (x+y) (by simp)
      simp only [List.mem_append,List.mem_cons] at hc
      rcases hc with hc | hc | hc | hc
      · have := h (a+1) (by simp [hc]); omega
      · omega
      · omega
      · have := h (a+1) (by simp [hc]); omega
    simp [layer,hn]

/-- Reversal may be chosen independently on the two sides. -/
def Oriented (s t : Row) : Prop := s = t ∨ s = t.reverse

theorem Oriented.trans {s t u : Row} (h : Oriented s t) (g : Oriented t u) :
    Oriented s u := by
  rcases h with rfl|rfl
  · exact g
  · rcases g with rfl|rfl <;> simp [Oriented]

theorem Oriented.valid {s t : Row} (h : Oriented s t) (hs : Valid s) : Valid t := by
  rcases h with rfl|rfl
  · exact hs
  · simpa using valid_reverse hs

theorem Oriented.perm {s t : Row} (h : Oriented s t) : s.Perm t := by
  rcases h with rfl|rfl
  · exact List.Perm.refl _
  · exact List.reverse_perm _

theorem Oriented.coeff {s t : Row} (h : Oriented s t) (hs : Valid s) (w : Row) :
    tomCoeff ribbon s w = tomCoeff ribbon t w := by
  rw [tom_eq_coeff,tom_eq_coeff]
  have ht := h.valid hs
  rcases h with rfl|rfl
  · rfl
  · exact coeff_reverse _ ht.2 _

def bars (x y i j k : Nat) := ones i ++ x :: (ones j ++ y :: ones k)

private theorem bars_reverse (x y i j k : Nat) :
    (bars x y i j k).reverse = bars y x k j i := by
  simp [bars,rev_ones,List.append_assoc]

private theorem split_bars (p q r : Row) {x y d : Nat}
    (h : (p ++ q ++ r).Perm (ones d)) :
    ∃ i j k, i+j+k = d ∧ p ++ x :: (q ++ y :: r) = bars x y i j k := by
  have hlen := h.length_eq
  simp [ones] at hlen
  have hh (n : Nat) (hn : n ∈ p ++ q ++ r) : n = 1 := by
    have := h.subset hn
    simp [ones,List.mem_replicate] at this
    exact this.2
  have hp : p = ones p.length := List.eq_replicate_of_mem (fun n hn => hh n (by simp [hn]))
  have hq : q = ones q.length := List.eq_replicate_of_mem (fun n hn => hh n (by simp [hn]))
  have hr : r = ones r.length := List.eq_replicate_of_mem (fun n hn => hh n (by simp [hn]))
  refine ⟨p.length,q.length,r.length,by omega,?_⟩
  rw [hp,hq,hr]
  simp [bars,ones]

/-- Locate two specified parts and choose their order by reversal.
Either specified part may itself be a one. -/
theorem locate {s : Row} {x y d : Nat} (h : s.Perm (x :: y :: ones d)) :
    ∃ i j k, i+j+k = d ∧ Oriented s (bars x y i j k) := by
  obtain ⟨p,q,rfl⟩ := List.append_of_mem (h.symm.subset (by simp : x ∈ x :: y :: ones d))
  have hp : (p ++ q).Perm (y :: ones d) := (List.perm_middle.symm.trans h).cons_inv
  rcases List.mem_append.mp (hp.symm.subset (by simp : y ∈ y :: ones d)) with hl | hr
  · obtain ⟨u,v,rfl⟩ := List.append_of_mem hl
    rw [List.append_assoc,List.cons_append] at hp ⊢
    have hm : (u ++ v ++ q).Perm (ones d) := by
      rw [List.append_assoc]
      exact (List.perm_middle.symm.trans hp).cons_inv
    obtain ⟨i,j,k,he,hs⟩ := split_bars (x:=y) (y:=x) u v q hm
    exact ⟨k,j,i,by omega,Or.inr (by rw [bars_reverse]; exact hs)⟩
  · obtain ⟨u,v,rfl⟩ := List.append_of_mem hr
    rw [← List.append_assoc] at hp
    have hm : (p ++ u ++ v).Perm (ones d) := (List.perm_middle.symm.trans hp).cons_inv
    obtain ⟨i,j,k,he,hs⟩ := split_bars (x:=x) (y:=y) p u v hm
    exact ⟨i,j,k,he,Or.inl hs⟩

private theorem bridge_perm (x y d : Nat) : (bridge x y d).Perm (x :: y :: ones d) := by
  simp only [bridge,List.cons_append,List.nil_append]
  exact .cons x (by simp)

private theorem two_valid {x y : Nat} (hx : 0 < x) (hy : 0 < y) (d : Nat) :
    Valid (x :: y :: ones d) := by
  refine ⟨by simp,?_⟩
  intro n hn
  simp [ones,List.mem_replicate] at hn
  omega

private theorem bridge_valid {x y : Nat} (hx : 0 < x) (hy : 0 < y) (d : Nat) :
    Valid (bridge x y d) := by
  exact ⟨by simp [bridge], fun n hn => (two_valid hx hy d).2 n ((bridge_perm x y d).subset hn)⟩

private theorem bridge_count {a b : Nat} (ha : b ≤ a) (hb : 2 ≤ b) (d : Nat) :
    (bridge b a d).count 1 = d := by
  rw [(bridge_perm b a d).count_eq]
  simp [ones,show b ≠ 1 by omega,show a ≠ 1 by omega]

private theorem bridge_bound {a b : Nat} (ha : b ≤ a) (hb : 2 ≤ b) (d : Nat) :
    ∀ n ∈ bridge b a d, n ≤ a := by
  intro n hn
  simp [bridge,ones,List.mem_replicate] at hn
  omega

/-- Neither ribbon on the negative side can contribute to a bounded
test of this length, since it already has a row of length a+1. -/
theorem adjacent_counts {α β : Row} {a b d : Nat} (ha : b ≤ a) (hb : 2 ≤ b)
    (hα : Valid α) (hβ : Valid β) (p : α.Perm (bridge b a d))
    (q : β.Perm (bridge (b-1) (a+1) d))
    (h : SameDiff α β (bridge b a d) (bridge (b-1) (a+1) d)) (k : Nat) :
    adj (touch a k) α = adj (touch a k) (bridge b a d) := by
  have h₁ := bridge_valid (by omega : 0 < b) (by omega : 0 < a) d
  have h₂ := bridge_valid (by omega : 0 < b-1) (by omega : 0 < a+1) d
  have hl (x y : Nat) : (bridge x y d).length = d+2 := by simp [bridge,ones]
  have hx := bridge_count ha hb d
  have hc := bridge_bound ha hb d
  have hy : a+1 ∈ bridge (b-1) (a+1) d := by simp [bridge]
  have e := diff_test hα hβ h₁ h₂ h _ (layer_perm a d k)
  rw [layer_low k hα (p.length_eq.trans (hl _ _)) ((p.count_eq _).trans hx)
      (fun n hn => hc n (p.subset hn)),
    layer_high k hβ (q.length_eq.trans (hl _ _)) (q.symm.subset hy),
    layer_low k h₁ (hl _ _) hx hc,layer_high k h₂ (hl _ _) hy] at e
  omega

private theorem unit_prefix (g : Nat → Nat → Int) (x : Nat) (t : Row) (i : Nat) :
    adj g (ones (i+1) ++ x :: t) =
    (i : Int) * g 1 1 + g 1 x + adj g (x :: t) := by
  induction i with
  | zero => simp [ones,adj]
  | succ i ih =>
    rw [show ones (i+1+1) = 1 :: ones (i+1) from List.replicate_succ]
    have h : adj g (1 :: (ones (i+1) ++ x :: t)) =
        g 1 1 + adj g (ones (i+1) ++ x :: t) := by
      rw [show ones (i+1) = 1 :: ones i from List.replicate_succ]
      rfl
    rw [List.cons_append,h,ih,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

private theorem unit_suffix (g : Nat → Nat → Int) (x : Nat) (k : Nat) :
    adj g (x :: ones (k+1)) = g x 1 + (k : Int) * g 1 1 := by
  induction k with
  | zero => simp [ones,adj]
  | succ k ih =>
    have h : adj g (x :: ones (k+1+1)) =
        g x 1 + g 1 1 + adj g (ones (k+1)) := by
      rw [show ones (k+1+1) = 1 :: ones (k+1) from List.replicate_succ,
          show ones (k+1) = 1 :: ones k from List.replicate_succ]
      rw [adj,adj,Int.add_assoc]
    have e : adj g (x :: ones (k+1)) = g x 1 + adj g (ones (k+1)) := by
      rw [show ones (k+1) = 1 :: ones k from List.replicate_succ]
      rfl
    rw [h,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

private theorem unit_middle (g : Nat → Nat → Int) (x y : Nat) (t : Row) (j : Nat) :
    adj g (x :: (ones (j+1) ++ y :: t)) =
      g x 1 + ((j : Int) * g 1 1 + g 1 y + adj g (y :: t)) := by
  rw [← unit_prefix]
  rw [show ones (j+1) = 1 :: ones j from List.replicate_succ]
  rfl

/-- For two long rows, count adjacent pairs of ones separately in
each of the three intervening or exterior runs. -/
theorem adjacent_ones {a b : Nat} (ha : b ≤ a) (hb : 2 ≤ b) (i j k : Nat) :
    adj (touch a 2) (bars b a i j k) =
      ((i-1 : Nat) : Int) + ((j-1 : Nat) : Int) + ((k-1 : Nat) : Int) := by
  have u : touch a 2 1 1 = 1 := by simp [touch,show 2 ≤ a by omega]
  have v : touch a 2 1 b = 0 := by simp [touch,show b ≠ 1 by omega]
  have w : touch a 2 b 1 = 0 := by simp [touch,show b ≠ 1 by omega]
  have z : touch a 2 1 a = 0 := by simp [touch,show a ≠ 1 by omega]
  have t : touch a 2 a 1 = 0 := by simp [touch]; omega
  have r : touch a 2 b a = 0 := by simp [touch]; omega
  have s₁ : adj (touch a 2) (a :: ones k) = ((k-1 : Nat) : Int) := by
    cases k with
    | zero => rfl
    | succ k => simp [unit_suffix,t,u]
  have s₂ : adj (touch a 2) (b :: (ones j ++ a :: ones k)) =
      ((j-1 : Nat) : Int) + ((k-1 : Nat) : Int) := by
    cases j with
    | zero => rw [show ones 0 = [] from rfl,List.nil_append,adj,r,s₁]; simp
    | succ j => simp [unit_middle,w,u,z,s₁]
  unfold bars
  cases i with
  | zero => simp [ones] at s₂ ⊢; exact s₂
  | succ i => rw [unit_prefix,s₂]; simp [u,v,Int.add_assoc]

private theorem wrong_order {a b d : Nat} (ha : b < a) (hb : 2 ≤ b)
    (hd : 0 < d) :
    adj (touch a 1) (bars b a 0 0 d) ≠ adj (touch a 1) (bridge b a d) := by
  cases d with
  | zero => omega
  | succ d =>
    have u : touch a 1 1 1 = 0 := by simp [touch]
    have v : touch a 1 b 1 = 1 := by simp [touch,show b ≠ 1 by omega,show b+1 ≤ a by omega]
    have w : touch a 1 1 a = 0 := by simp [touch]; omega
    have z : touch a 1 a 1 = 0 := by simp [touch]; omega
    have r : touch a 1 b a = 0 := by simp [touch]; omega
    change adj (touch a 1) (b :: a :: ones (d+1)) ≠
      adj (touch a 1) (b :: (ones (d+1) ++ [a]))
    rw [adj,unit_suffix,unit_middle]
    simp [u,v,w,z,r,adj]

private theorem positive_bar {a b i j k d : Nat} (ha : b ≤ a) (hb : 2 ≤ b)
    (hijk : i+j+k = d)
    (he : ∀ m, adj (touch a m) (bars b a i j k) = adj (touch a m) (bridge b a d)) :
    Oriented (bars b a i j k) (bridge b a d) ∨
    Oriented (bars b a i j k) (a :: b :: ones d) := by
  have e := he 2
  change _ = adj _ (bars b a 0 d 0) at e
  rw [adjacent_ones ha hb,adjacent_ones ha hb] at e
  have hr : (i=0 ∧ k=0) ∨ (j=0 ∧ k=0) ∨ (i=0 ∧ j=0 ∧ 0 < k) := by omega
  rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,hk⟩
  · left; left
    rw [show d = j by omega]
    rfl
  · right; right
    rw [show d = i by omega]
    simp [bars,rev_ones,show ones 0 = [] from rfl]
  · rw [show k = d by omega] at he ⊢
    by_cases h : b = a
    · subst b
      exact Or.inr (Or.inl rfl)
    exact False.elim (wrong_order (by omega) hb (by omega) (he 1))

theorem positive_orientation {α β : Row} {a b d : Nat} (ha : b ≤ a) (hb : 2 ≤ b)
    (hα : Valid α) (hβ : Valid β) (p : α.Perm (bridge b a d))
    (q : β.Perm (bridge (b-1) (a+1) d))
    (h : SameDiff α β (bridge b a d) (bridge (b-1) (a+1) d)) :
    Oriented α (bridge b a d) ∨ Oriented α (a :: b :: ones d) := by
  obtain ⟨i,j,k,hijk,hs⟩ := locate (p.trans (bridge_perm _ _ _))
  have e : SameDiff (bars b a i j k) β (bridge b a d) (bridge (b-1) (a+1) d) := by
    intro w
    rw [← hs.coeff hα]
    exact h w
  have test := adjacent_counts ha hb (hs.valid hα) hβ (hs.perm.symm.trans p) q e
  rcases positive_bar ha hb hijk test with h | h
  · exact Or.inl (hs.trans h)
  · exact Or.inr (hs.trans h)

/-- Count the leading ones by the rightmost column. -/
theorem first_column {x : Nat} (hx : 2 ≤ x) (t : Row) (i : Nat) :
    edge true (word (ones i ++ x :: t)) = i+1 := by
  induction i with
  | zero =>
    change edge true (word (x :: t)) = 1
    cases t <;> rw [word,show x-1=(x-2)+1 by omega,List.replicate_succ] <;> rfl
  | succ i ih =>
    rw [show ones (i+1) = 1 :: ones i from List.replicate_succ,List.cons_append]
    have hn : ones i ++ x :: t ≠ [] := by simp
    rw [show 1 :: (ones i ++ x :: t) = [1] ++ (ones i ++ x :: t) from rfl,
      word_append (by simp) hn]
    change edge true (true :: word (ones i ++ x :: t)) = i+1+1
    simp [edge] at ih ⊢
    exact ih

private theorem bar_heads {x y : Nat} (hx : 2 ≤ x) (hy : 2 ≤ y) (i j k : Nat) :
    (transpose (bars x y i j k)).headD 0 = k+1 ∧
    (transpose (bars x y i j k)).reverse.headD 0 = i+1 := by
  rw [← (end_columns _).1,← (end_columns _).2,← word_reverse,bars_reverse]
  exact ⟨first_column hy _ _,first_column hx _ _⟩

private theorem lone_heads {y : Nat} (hy : 2 ≤ y) (i k : Nat) :
    (transpose (ones i ++ y :: ones k)).headD 0 = k+1 ∧
    (transpose (ones i ++ y :: ones k)).reverse.headD 0 = i+1 := by
  rw [← (end_columns _).1,← (end_columns _).2,← word_reverse]
  simp only [List.reverse_append,List.reverse_cons,rev_ones,List.append_assoc,
    List.cons_append,List.nil_append]
  exact ⟨first_column hy _ _,first_column hy _ _⟩

private theorem lone_bar (y i j k : Nat) : bars 1 y i j k = ones (i+j+1) ++ y :: ones k := by
  have e : ones (i+j+1) = ones i ++ 1 :: ones j := by
    rw [Nat.add_assoc,ones_add,show ones (j+1) = 1 :: ones j from List.replicate_succ]
  rw [bars,e,List.append_assoc,List.cons_append]

private theorem lone_unique {y i j k I J K : Nat} (hy : 2 ≤ y)
    (h : Ends.Same (transpose (bars 1 y i j k)) (transpose (bars 1 y I J K))) :
    Oriented (bars 1 y i j k) (bars 1 y I J K) := by
  rw [lone_bar,lone_bar] at h ⊢
  unfold Ends.Same at h
  rw [(lone_heads hy _ _).1,(lone_heads hy _ _).2,(lone_heads hy _ _).1,
      (lone_heads hy _ _).2] at h
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · left
    rw [show k = K by omega, show i+j+1 = I+J+1 by omega]
  · right
    rw [show k = I+J+1 by omega, show i+j+1 = K by omega]
    simp [rev_ones]

/-- If the smaller specified row comes first and is on the boundary,
the two unordered pairs of end lengths fix the composition up to
reversal. For x = 1 the end columns alone determine both runs. -/
private theorem bar_unique {x y i j k J K : Nat}
    (hx : 0 < x) (hy : x < y) (hl : i+j+k = J+K)
    (hr : Ends.Same (bars x y i j k) (bars x y 0 J K))
    (hc : Ends.Same (transpose (bars x y i j k)) (transpose (bars x y 0 J K))) :
    Oriented (bars x y i j k) (bars x y 0 J K) := by
  by_cases h : x = 1
  · subst x
    exact lone_unique (by omega) hc
  have h₁ : 2 ≤ x := by omega
  have h₂ : 2 ≤ y := by omega
  unfold Ends.Same at hc
  rw [(bar_heads h₁ h₂ _ _ _).1,(bar_heads h₁ h₂ _ _ _).2,
    (bar_heads h₁ h₂ _ _ _).1,(bar_heads h₁ h₂ _ _ _).2] at hc
  have ei : i = 0 := by
    rcases hc with ⟨_,_⟩|⟨_,_⟩
    · omega
    have hk : k = 0 := by omega
    cases K with
    | zero => omega
    | succ K =>
      unfold Ends.Same at hr
      rw [hk,bars_reverse,bars_reverse] at hr
      have hK : ones (K+1) = 1 :: ones K := List.replicate_succ
      simp only [bars,hK,show ones 0 = [] from rfl,List.nil_append,List.cons_append,
        List.headD_cons,SamePair] at hr
      omega
  unfold SamePair at hc
  left
  rw [ei,show k = K by omega,show j = J by omega]

theorem negative_orientation {β : Row} {x y J K : Nat} (hx : 0 < x) (hy : x < y)
    (hβ : Valid β) (p : β.Perm (x :: y :: ones (J+K)))
    (he : ∀ w, tomCoeff ribbon β w = tomCoeff ribbon (bars x y 0 J K) w) :
    Oriented β (bars x y 0 J K) := by
  obtain ⟨i,j,k,hijk,hs⟩ := locate p
  have h₁ := hs.valid hβ
  have h₂ : Valid (bars x y 0 J K) := by
    refine ⟨by simp [bars],?_⟩
    intro n hn
    simp [bars,ones,List.mem_replicate] at hn
    omega
  have hn : (bars x y i j k).sum = (bars x y 0 J K).sum := by
    simp [bars,ones,List.sum_replicate_nat]
    omega
  have hu : Valid [1] := by simp [Valid]
  have h : SameDiff (bars x y i j k) (bars x y 0 J K) [1] [1] := by
    intro w
    rw [← hs.coeff hβ,he]
    omega
  obtain ⟨hr,hc⟩ := Ends.transfer_both h₁ h₂ hu hu hn rfl rfl h
    (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩)
  exact hs.trans (bar_unique hx hy hijk hr hc)

private theorem recover {α β γ ν : Row} {x y J K : Nat} (hx : 0 < x) (hy : x < y)
    (hα : Valid α) (hβ : Valid β) (p : β.Perm (x :: y :: ones (J+K)))
    (h : TomNear α β ν) (hg : Oriented α γ) (href : TomNear γ (bars x y 0 J K) ν) :
    Matches α β γ (bars x y 0 J K) := by
  refine ⟨hg,negative_orientation hx hy hβ p ?_⟩
  intro w
  have e := h w
  rw [hg.coeff hα] at e
  have := href w
  omega

/-- Exactly the first two alternatives of Tom's five-row table. -/
def FirstTwo (α β : Row) (a b d : Nat) : Prop :=
  Matches α β (bridge b a d) (bridge (b-1) (a+1) d) ∨
  Matches α β ([a,b] ++ ones d) ([b-1,a+1] ++ ones d)

/-- Tom 3.9 in the two-long-row range. The number of ones can be zero.
Neither a separate hook determinant assumption nor a hypothesized
h-expansion of the straight Schur function is required. -/
theorem tom39 {α β : Row} {a b d : Nat} (ha : b ≤ a) (hb : 2 ≤ b)
    (hα : Valid α) (hβ : Valid β) (hne : ¬α.Perm β)
    (h : TomNear α β ([a,b] ++ ones d)) :
    FirstTwo α β a b d := by
  have hx : 0 < b-1 := by omega
  have hy : b-1 < a+1 := by omega
  have h₁ := bridge_valid (by omega : 0 < b) (by omega : 0 < a) d
  have h₂ := bridge_valid hx (by omega : 0 < a+1) d
  have href : TomNear (bridge b a d) (bridge (b-1) (a+1) d) ([a,b] ++ ones d) :=
    tom36 Giambelli.rank_two h₁.2 h₂.2 ⟨a,b,d,hb,ha,rfl,Or.inl ⟨Or.inl rfl,Or.inl rfl⟩⟩
  have hd : SameDiff α β (bridge b a d) (bridge (b-1) (a+1) d) :=
    fun w => (h w).trans (href w).symm
  have hr : (bridge b a d).length = (bridge (b-1) (a+1) d).length := by simp [bridge]
  have hl := same_length hα hβ h₁ h₂ hd hr
  have hn : ¬(bridge b a d).Perm (bridge (b-1) (a+1) d) := by
    intro p
    have := bridge_bound ha hb d (a+1) (p.symm.subset (by simp [bridge]))
    omega
  obtain ⟨p,q⟩ := top_partitions hα hβ h₁ h₂ hd hl hr hne hn
  have hq := q.trans (bridge_perm _ _ _)
  rcases positive_orientation ha hb hα hβ p q hd with hs | hs
  · left
    exact recover (J:=d) (K:=0) hx hy hα hβ hq h hs href
  · right
    have href' : TomNear (a :: b :: ones d) ((b-1) :: (a+1) :: ones d) ([a,b] ++ ones d) :=
      tom36 Giambelli.rank_two (two_valid (by omega) (by omega) d).2
        (two_valid hx (by omega) d).2 ⟨a,b,d,hb,ha,rfl,Or.inr (Or.inl ⟨Or.inl rfl,Or.inl rfl⟩)⟩
    exact recover (J:=0) (K:=d) hx hy hα hβ (by simpa using hq) h hs href'

end Distinct

theorem TomNear.distinct_rows {α β ν : Row} (he : TomNear α β ν) (hl : Legal α β ν)
    (hc : third ν ≤ 1) (hne : ¬α.Perm β) :
    ∃ a b d, 2 ≤ b ∧ b ≤ a ∧ ν = [a,b] ++ ones d ∧ Distinct.FirstTwo α β a b d := by
  obtain ⟨a,b,d,hb,ha,rfl⟩ := ((near_iff _ _ _).mp he).shape31 hl hc
  exact ⟨a,b,d,hb,ha,rfl,Distinct.tom39 ha hb hl.left_valid hl.right_valid hne he⟩

theorem TomNear.cases31_of_distinct {α β ν : Row} (he : TomNear α β ν) (hl : Legal α β ν)
    (hc : third ν ≤ 1) (hne : ¬α.Perm β) : Cases31 α β ν := by
  obtain ⟨a,b,d,hb,ha,rfl,h⟩ := he.distinct_rows hl hc hne
  refine ⟨a,b,d,hb,ha,rfl,?_⟩
  rcases h with h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

end Tom41.Tableaux

namespace Tom41.Tableaux
open Cut Diagram Families Duality

/-- The first two rows of Corollary 3.2 under the differing-column
hypothesis of Corollary 3.10. This includes the boundary c = 1. -/
theorem TomNear.distinct_columns {α β : Row} {a c d : Nat}
    (he : TomNear α β ([a] ++ twos c ++ ones d))
    (hα : Valid α) (hβ : Valid β) (ha : 2 ≤ a) (hc : 1 ≤ c)
    (hne : ¬(transpose α).Perm (transpose β)) :
    Matches α β (ones (c+d) ++ [a] ++ ones c) (ones (c+d+1) ++ [a] ++ ones (c-1)) ∨
    Matches α β ([a-1] ++ ones (c-1) ++ [2] ++ ones (c+d))
      ([a-1] ++ ones (c+d) ++ [2] ++ ones (c-1)) := by
  have t := (omega32 Giambelli.rank_two hα hβ ha hc).mp ((near_iff _ _ _).mp he)
  have h := Distinct.tom39 (by omega) (by omega) (transpose_valid _) (transpose_valid _)
    hne ((near_iff _ _ _).mpr t)
  unfold Distinct.FirstTwo bridge at h
  simp (disch := (unfold Valid; refine ⟨by simp, ?_⟩; intro i hi; simp [ones,List.mem_replicate] at hi; omega))
    only [matches_transposed_iff hα hβ] at h
  simp (disch := omega) only [transpose31,transpose32] at h
  simpa only [Nat.add_sub_cancel,show a-2+2=a by omega,show a-2+1=a-1 by omega,
    show c+1-2=c-1 by omega,show c+d+1+1-2=c+d by omega] using h

end Tom41.Tableaux
