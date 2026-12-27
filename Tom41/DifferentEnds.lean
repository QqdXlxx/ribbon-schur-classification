import Tom41.Hook
import Tom41.Duality
import Tom41.Giambelli

/-!
# The endpoint obstruction in Tom, Proposition 3.8

Local reproof. Retain Tom's distinguished part k = a+d+1. Weight each
coarsening by the number of its k-parts, with the sign of its h-term.
Modulo two this is Tom's count since k > N/2. Over the integers all
contributions with a free cut to the left or right of the marked part
cancel. The resulting four-term formula works for every positive k.
The reference difference is (3.1), proved in terms of the hook
determinant in `Families.tom1`.

The same specialization also recovers both ends of a ribbon. This gives
a local reproof of the English manuscript's end-row and end-column lemma
by comparing Family 1 and applying ribbon transposition, in place of
the prefix-polynomial specialization.
-/

namespace Tom41.Tableaux

open Cut Diagram HIndep Families Duality

namespace Ends

private def gaps (n : Nat) := List.replicate n false

private theorem subsets (n : Nat) (w : Word) :
    cutSubsets (gaps n ++ w) = (cutSubsets w).map (fun v => gaps n ++ v) := by
  induction n with
  | zero => simp [gaps]
  | succ n ih =>
    rw [show gaps (n+1) = false :: gaps n from List.replicate_succ]
    simp only [List.cons_append,cutSubsets,ih,List.map_map,Function.comp_def]

private theorem skip (n : Nat) (w v : Word) :
    ribbonCoeff (gaps n ++ w) (gaps n ++ v) = ribbonCoeff w v := by
  induction n with
  | zero => simp [gaps]
  | succ n ih =>
    rw [show gaps (n+1) = false :: gaps n from List.replicate_succ,← ih]
    simp [ribbonCoeff,chiCoeff_cons]

private theorem first_cut (n : Nat) (w v : Word) :
    ribbonCoeff (gaps n ++ true :: w) (gaps n ++ true :: v) = ribbonCoeff w v := by
  rw [skip,ribbonCoeff,chiCoeff_cons,List.count_cons_self,Int.pow_succ]
  simp [ribbonCoeff,Int.neg_mul,Int.mul_neg]

private theorem first_merge (n : Nat) (w v : Word) :
    ribbonCoeff (gaps n ++ true :: w) (gaps n ++ false :: v) =
      -ribbonCoeff (gaps n ++ false :: w) (gaps n ++ false :: v) := by
  rw [skip,skip,ribbonCoeff,ribbonCoeff,chiCoeff_cons,chiCoeff_cons,List.count_cons_self,Int.pow_succ]
  simp [Int.neg_mul]

private theorem read_cut (a : Nat) (ha : 0 < a) (v : Word) :
    decode (gaps (a-1) ++ true :: v) = a :: decode v := by
  have h := decode_zeros (w := true :: v) (a := 1) (r := decode v) rfl (a-1)
  rw [show 1 + (a-1) = a by omega] at h
  exact h

theorem test_one (f : Row → Int) {a : Nat} (ha : 0 < a) :
    testRibbon f (word [a]) = f [a] := by
  have h : Valid [a] := by simp [Valid,ha]
  have hc : cutSubsets (word [a]) = [word [a]] := by
    simpa [cutSubsets,gaps,word] using subsets (a-1) []
  have hr : ribbonCoeff (word [a]) (word [a]) = 1 := by
    simpa [gaps,word] using (skip (a-1) [] []).trans (show ribbonCoeff [] [] = 1 by decide)
  simp [testRibbon,hc,hr,decode_word h]

/-- Keep or delete the first cut in a general test of the ordered indices. -/
theorem test_cons (f : Row → Int) {a b : Nat} (ha : 0 < a) (hb : 0 < b) (t : Row) :
    testRibbon f (word (a :: b :: t)) =
      testRibbon (fun s => f (a :: s)) (word (b :: t)) -
      testRibbon f (word ((a+b) :: t)) := by
  have hm : word ((a+b) :: t) = gaps (a-1) ++ false :: word (b :: t) :=
    word_merge [] t a b ha hb
  have hk : word (a :: b :: t) = gaps (a-1) ++ true :: word (b :: t) := rfl
  rw [hm,hk]
  simp only [testRibbon,subsets,cutSubsets,List.map_append,List.map_map,Function.comp_def,
    List.sum_append,first_cut,first_merge,read_cut a ha,Int.neg_mul,Int.sub_eq_add_neg]
  apply congrArg (_ + ·)
  exact tot_neg _ _

/-- The signed sum of all coarsenings cancels as soon as a cut is available. -/
theorem total_sign (s : Row) (hs : Valid s) :
    testRibbon (fun _ => 1) (word s) = if s.length = 1 then 1 else 0 := by
  match s with
  | [] => exact False.elim (hs.1 rfl)
  | [a] =>
    rw [test_one _ (hs.2 a (by simp))]
    simp
  | a :: b :: t =>
    have ha := hs.2 a (by simp)
    have hb := hs.2 b (by simp)
    have h₁ : Valid (b :: t) := ⟨by simp,fun i hi => hs.2 i (List.mem_cons_of_mem _ hi)⟩
    have h₂ : Valid ((a+b) :: t) := by
      refine ⟨by simp,?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · omega
      · exact hs.2 i (by simp [hi])
    rw [test_cons _ ha hb,total_sign _ h₁,total_sign _ h₂]
    simp
termination_by s.length
decreasing_by all_goals simp

/-- Mark one part of size k. Multiple occurrences count separately. -/
def mark (k : Nat) (s : Row) : Int := s.count k

def delta (k n : Nat) : Int := if n = k then 1 else 0

def signedCount (k : Nat) (s : Row) : Int := testRibbon (mark k) (word s)

theorem mark_cons (k a : Nat) (s : Row) :
    mark k (a :: s) = mark k s + delta k a := by
  by_cases ha : a = k <;> simp [mark,delta,ha]

theorem signedCount_cons (k : Nat) {a b : Nat} (ha : 0 < a) (hb : 0 < b) (t : Row)
    (ht : Composition t) :
    signedCount k (a :: b :: t) = signedCount k (b :: t) +
      delta k a * (if t = [] then 1 else 0) - signedCount k ((a+b) :: t) := by
  have hv : Valid (b :: t) := by
    refine ⟨by simp,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact hb
    · exact ht _ hi
  have he (w : Word) : testRibbon (fun s => mark k (a :: s)) w =
      testRibbon (mark k) w + delta k a * testRibbon (fun _ => 1) w := by
    simp only [testRibbon,mark_cons,Int.mul_add,Int.mul_one,Int.mul_comm _ (delta k a)]
    rw [← total,tot_add,tot_mul]
    rfl
  unfold signedCount
  rw [test_cons _ ha hb,he,total_sign _ hv]
  simp

theorem signedCount_one (k : Nat) {a : Nat} (ha : 0 < a) :
    signedCount k [a] = delta k a := by
  rw [signedCount,test_one _ ha,mark_cons]
  simp [mark]

/-- Signed version of the four boundary contributions in Tom, p. 14.
The interior row lengths enter only through their sum and their number. -/
theorem signedCount_ends {k a b : Nat} (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (t : Row) (ht : Composition t) :
    signedCount k (a :: (t ++ [b])) =
      (-1 : Int)^(t.length+1) *
        (delta k (a+t.sum+b) - delta k (t.sum+b) - delta k (a+t.sum) + delta k t.sum) := by
  induction t generalizing a with
  | nil =>
    rw [List.nil_append,signedCount_cons k ha hb [] (by simp [Composition]),
      signedCount_one k hb,signedCount_one k (a := a+b) (by omega)]
    have dz : delta k 0 = 0 := ite_eq_right (by omega)
    simp only [List.length_nil,List.sum_nil,Nat.zero_add,Nat.add_zero,dz,
      Int.pow_one,ite_true,Int.mul_one,Int.neg_mul,Int.one_mul]
    omega
  | cons c t ih =>
    have hc := ht c (by simp)
    have ht' : Composition t := fun i hi => ht i (List.mem_cons_of_mem _ hi)
    have ht'' : Composition (t ++ [b]) := by
      intro i hi
      rcases List.mem_append.mp hi with hi|hi
      · exact ht' _ hi
      · simpa [List.mem_singleton.mp hi] using hb
    rw [List.cons_append,signedCount_cons k ha hc _ ht'',ih hc ht',ih (a := a+c) (by omega) ht']
    simp only [List.sum_cons,List.length_cons,Nat.add_assoc, List.append_eq_nil_iff,
      List.cons_ne_nil, and_false, ite_false, Int.mul_zero, Int.add_zero]
    rw [Int.pow_succ _ (t.length+1)]
    grind

/-- Unordered equality of the outer row lengths, with multiplicities. -/
def Same (α β : Row) : Prop :=
  SamePair (α.headD 0) (α.reverse.headD 0) (β.headD 0) (β.reverse.headD 0)

private theorem split {α : Row} (ha : Valid α) (hl : α.length ≠ 1) :
    ∃ a t b, α = a :: (t ++ [b]) ∧ 0 < a ∧ 0 < b ∧ Composition t := by
  cases α with
  | nil => exact False.elim (ha.1 rfl)
  | cons a l =>
    rcases List.eq_nil_or_concat l with rfl|⟨t,b,he⟩
    · simp at hl
    rw [List.concat_eq_append] at he
    subst l
    refine ⟨a,t,b,rfl,ha.2 a (by simp),ha.2 b (by simp),?_⟩
    exact fun i hi => ha.2 i (by simp [hi])

theorem signedCount_same {α β : Row} {k : Nat} (hk : 0 < k) (ha : Valid α) (hb : Valid β)
    (hl : α.length = β.length) (hn : α.sum = β.sum) (he : Same α β) :
    signedCount k α = signedCount k β := by
  by_cases h : α.length = 1
  · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp h
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (hl.symm.trans h)
    simp at hn
    rw [hn]
  obtain ⟨a,t,b,rfl,ha₁,hb₁,ht⟩ := split ha h
  obtain ⟨c,u,d,rfl,hc₁,hd₁,hu⟩ := split hb (by omega)
  rw [signedCount_ends hk ha₁ hb₁ t ht,signedCount_ends hk hc₁ hd₁ u hu]
  simp [Same,SamePair] at he
  simp at hn hl
  have hsum : t.sum = u.sum := by omega
  have hlen : t.length = u.length := by omega
  rw [hsum,hlen]
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · rw [show a + u.sum + b = b + u.sum + a by omega,
      Nat.add_comm u.sum b,Nat.add_comm a u.sum]
    congr 1
    omega

/-- Tom's unsigned count, one contribution per coarsening containing k. -/
def containing (k : Nat) (s : Row) : Nat :=
  ((cutSubsets (word s)).filter (fun v => (decode v).contains k)).length

private theorem count_bound (k : Nat) (s : Row) : s.count k * k ≤ s.sum := by
  induction s with
  | nil => simp
  | cons a s ih =>
    by_cases e : a = k
    · subst a
      rw [List.count_cons_self,Nat.succ_mul,List.sum_cons]
      omega
    · rw [List.count_cons_of_ne e,List.sum_cons]
      omega

private theorem sign_pm (n : Nat) : (-1 : Int)^n = 1 ∨ (-1 : Int)^n = -1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ]
    rcases ih with h|h <;> simp [h]

private theorem signed_parity (k : Nat) (w : Word) (vs : List Word)
    (h : ∀ v ∈ vs, v ∈ cutSubsets w) (hk : w.length+1 < 2*k) :
    ((vs.map fun v => ribbonCoeff w v * mark k (decode v)).sum : Int) % 2 =
    ((vs.filter (fun v => (decode v).contains k)).length : Int) % 2 := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have e := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have hv := mem_cutSubsets.mp (h v (by simp))
    have hl : (decode v).sum < 2*k := by
      rw [decode_sum,← ((mask_iff _ _).mp hv).1]
      exact hk
    have hc : (decode v).count k ≤ 1 := by
      apply Classical.byContradiction
      intro hn
      have bound := Nat.mul_le_mul_right k (show 2 ≤ (decode v).count k by omega)
      exact Nat.not_le_of_lt hl (Nat.le_trans bound (count_bound k _))
    have hs : ribbonCoeff w v = 1 ∨ ribbonCoeff w v = -1 := by
      rw [ribbonCoeff,chiCoeff,ite_eq_left hv]
      rcases sign_pm (w.count true) with h₁|h₁ <;>
        rcases sign_pm (v.count true) with h₂|h₂ <;> simp [h₁,h₂]
    by_cases hm : k ∈ decode v
    · have hn := List.count_pos_iff.mpr hm
      have ht : mark k (decode v) = 1 := by unfold mark; omega
      simp only [List.map_cons,List.sum_cons,ht,Int.mul_one,List.filter_cons,List.contains_iff_mem,
        hm,ite_true,List.length_cons]
      rcases hs with hs|hs <;> omega
    · have ht : mark k (decode v) = 0 := by simp [mark,List.count_eq_zero.mpr hm]
      simp only [List.map_cons,List.sum_cons,ht,Int.mul_zero,Int.zero_add,List.filter_cons,
        List.contains_iff_mem,hm,ite_false]
      exact e

/-- For a part larger than half the total weight the signed marked test
and Tom's count of coarsenings have the same parity. -/
theorem parity {k : Nat} {s : Row} (hs : Valid s) (hk : s.sum < 2*k) :
    signedCount k s % 2 = (containing k s : Int) % 2 :=
  signed_parity k (word s) (cutSubsets (word s)) (fun _ h => h) (by rwa [word_size hs])

theorem parity_same {α β : Row} {k : Nat} (hk : α.sum < 2*k) (ha : Valid α) (hb : Valid β)
    (hl : α.length = β.length) (hn : α.sum = β.sum) (he : Same α β) :
    (containing k α : Int) % 2 = (containing k β : Int) % 2 := by
  rw [← parity ha hk,← parity hb (by omega),signedCount_same (by omega) ha hb hl hn he]

private theorem bridge_valid {a b : Nat} (ha : 0 < a) (hb : 0 < b) (d : Nat) :
    Valid (bridge a b d) := by
  refine ⟨by simp [bridge],?_⟩
  intro i hi
  simp [bridge,ones,List.mem_replicate] at hi
  omega

/-- At k = a+d+1 the reference difference (3.1) has signed count
(-1)^(d+1). Only the final a+1 and the d interior ones contribute. -/
theorem mark_tom1 {a b : Nat} (hb : 2 ≤ b) (ha : b ≤ a) (d : Nat) :
    signedCount (a+d+1) (bridge b a d) -
      signedCount (a+d+1) (bridge (b-1) (a+1) d) = (-1 : Int)^(d+1) := by
  have ho : Composition (ones d) := by
    intro i hi
    simp [ones,List.mem_replicate] at hi
    omega
  have hk : 0 < a+d+1 := by omega
  change signedCount _ (b :: (ones d ++ [a])) -
    signedCount _ ((b-1) :: (ones d ++ [a+1])) = _
  rw [signedCount_ends hk (by omega) (by omega) (ones d) ho,
      signedCount_ends hk (by omega) (by omega) (ones d) ho]
  simp only [ones,List.length_replicate,List.sum_replicate_nat,Nat.mul_one]
  have h₁ : delta (a+d+1) (b+d+a) = 0 := ite_eq_right (by omega)
  have h₂ : delta (a+d+1) (d+a) = 0 := ite_eq_right (by omega)
  have h₃ : delta (a+d+1) (b+d) = 0 := ite_eq_right (by omega)
  have h₄ : delta (a+d+1) d = 0 := ite_eq_right (by omega)
  have h₅ : delta (a+d+1) (b-1+d+(a+1)) = 0 := ite_eq_right (by omega)
  have h₆ : delta (a+d+1) (d+(a+1)) = 1 := ite_eq_left (by omega)
  have h₇ : delta (a+d+1) (b-1+d) = 0 := ite_eq_right (by omega)
  rw [h₁,h₂,h₃,h₄,h₅,h₆,h₇]
  simp

/-- The specialization of a ribbon difference is fixed by its hook
determinant. No shape identity for straight Schur functions is used. -/
theorem mark_hookDet {α β : Row} {a b d : Nat} (hb : 2 ≤ b) (ha : b ≤ a)
    (hα : Valid α) (hβ : Valid β) (hr : Diff α β (hookDet a (b-1) 0 (d+1))) :
    signedCount (a+d+1) α - signedCount (a+d+1) β = (-1 : Int)^(d+1) := by
  have h₁ := bridge_valid (a := b) (b := a) (by omega) (by omega) d
  have h₂ := bridge_valid (a := b-1) (b := a+1) (by omega) (by omega) d
  have e (z : Row) : coarseningSum (word α) z - coarseningSum (word β) z =
      coarseningSum (word (bridge b a d)) z - coarseningSum (word (bridge (b-1) (a+1) d)) z := by
    rw [← coeff_coarsening _ hα,← coeff_coarsening _ hβ,← coeff_coarsening _ h₁,
      ← coeff_coarsening _ h₂]
    have eq := tom1 (a := a) (b := b-1) (by omega) (by omega) d z
    rw [show b-1+1 = b by omega] at eq
    rw [hr,eq]
    omega
  have hf : ∀ x y : Row, x.Perm y → mark (a+d+1) x = mark (a+d+1) y :=
    fun _ _ h => congrArg Int.ofNat (h.count_eq _)
  exact (four_specialize _ _ _ _ e _ hf).trans (mark_tom1 hb ha d)

/-- The parity contradiction in Tom's proof, before any endpoint assumption. -/
theorem parity_hookDet {α β : Row} {a b d : Nat} (hb : 2 ≤ b) (ha : b ≤ a)
    (hl : Legal α β ([a,b] ++ ones d)) (hr : Diff α β (hookDet a (b-1) 0 (d+1))) :
    (containing (a+d+1) α : Int) % 2 ≠ (containing (a+d+1) β : Int) % 2 := by
  have hk : ([a,b] ++ ones d).sum < 2*(a+d+1) := by
    simp [ones,List.sum_replicate_nat]
    omega
  have p := parity hl.left_valid (k := a+d+1) (by rwa [hl.left_size])
  have q := parity hl.right_valid (k := a+d+1) (by rwa [hl.right_size])
  rw [← p,← q]
  have e := mark_hookDet hb ha hl.left_valid hl.right_valid hr
  rcases sign_pm (d+1) with h|h <;> omega

end Ends

/-- Tom 3.8, parity of the two unsigned counts appearing in the proof. -/
theorem Near.parity_tom38 {α β : Row} {a b d : Nat}
    (he : Near α β ([a,b] ++ ones d)) (hl : Legal α β ([a,b] ++ ones d)) :
    (Ends.containing (a+d+1) α : Int) % 2 ≠ (Ends.containing (a+d+1) β : Int) % 2 := by
  have hb : 2 ≤ b := he.second_lower hl
  have ha : b ≤ a := (List.pairwise_cons.mp hl.shape.2).1 b (by simp)
  apply Ends.parity_hookDet hb ha hl
  intro z
  have h : hookDet a (b-1) 0 (d+1) z = (tomCoeff straight ([a,b] ++ ones d) z : Int) := by
    simpa [BShape,twos,show b-1+1=b by omega] using
      Giambelli.rank_two a (b-1) 0 (d+1) (by omega) (by omega) (by omega) z
  rw [h,tom_eq_coeff,he]
  omega

/-- Tom, Proposition 3.8 for all targets with third part at most one.
The second part bound is supplied by Tom 3.7. -/
theorem Near.differentEnds {α β ν : Row} (he : Near α β ν) (hl : Legal α β ν)
    (hc : third ν ≤ 1) : ¬Ends.Same α β := by
  obtain ⟨a,b,d,hb,ha,rfl⟩ := he.shape31 hl hc
  have hk : α.sum < 2*(a+d+1) := by
    rw [hl.left_size]
    simp [ones,List.sum_replicate_nat]
    omega
  intro eq
  exact he.parity_tom38 hl (Ends.parity_same hk hl.left_valid hl.right_valid hl.len_eq
    (hl.left_size.trans hl.right_size.symm) eq)

theorem TomNear.differentEnds {α β ν : Row} (he : TomNear α β ν) (hl : Legal α β ν)
    (hc : third ν ≤ 1) :
    ¬SamePair (α.headD 0) (α.reverse.headD 0) (β.headD 0) (β.reverse.headD 0) :=
  ((near_iff _ _ _).mp he).differentEnds hl hc

namespace Ends

private theorem boundary_negative (k t : Nat) {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    delta k (a+t+b) - delta k (t+b) - delta k (a+t) + delta k t < 0 ↔
      t+b = k ∨ a+t = k := by
  unfold delta
  split <;> split <;> split <;> split <;> omega

/-- The negative part of the signed count, after removal of the common
sign, occurs exactly at the two complementary endpoint sizes N-a and N-b. -/
theorem same_of_signedCount {α β : Row} (ha : Valid α) (hb : Valid β)
    (hl : α.length = β.length) (hn : α.sum = β.sum)
    (h : ∀ k, 0 < k → signedCount k α = signedCount k β) : Same α β := by
  by_cases he : α.length = 1
  · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp he
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (hl.symm.trans he)
    simp at hn
    simp [Same,SamePair,hn]
  obtain ⟨a,t,b,rfl,ha₁,hb₁,ht⟩ := split ha he
  obtain ⟨c,u,d,rfl,hc₁,hd₁,hu⟩ := split hb (by omega)
  simp at hn hl
  have hlen : t.length = u.length := by omega
  have test (k : Nat) (hk : 0 < k) :
      (t.sum+b = k ∨ a+t.sum = k) ↔ (u.sum+d = k ∨ c+u.sum = k) := by
    have e := h k hk
    rw [signedCount_ends hk ha₁ hb₁ t ht,signedCount_ends hk hc₁ hd₁ u hu,hlen] at e
    have e' := Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero (by decide : (-1:Int) ≠ 0)) e
    rw [← boundary_negative _ _ ha₁ hb₁,← boundary_negative _ _ hc₁ hd₁,e']
  have h₁ := (test (t.sum+b) (by omega)).mp (Or.inl rfl)
  have h₂ := (test (a+t.sum) (by omega)).mp (Or.inr rfl)
  have h₃ := (test (u.sum+d) (by omega)).mpr (Or.inl rfl)
  have h₄ := (test (c+u.sum) (by omega)).mpr (Or.inr rfl)
  simp [Same,SamePair]
  omega

/-- Two equal ribbon differences have matching endpoint constraints. -/
theorem transfer {α β γ δ : Row} (ha : Valid α) (hb : Valid β)
    (hg : Valid γ) (hd : Valid δ) (hn : α.sum = β.sum)
    (hsize : γ.sum = δ.sum) (hlen : γ.length = δ.length)
    (h : SameDiff α β γ δ) (he : Same γ δ) : Same α β := by
  apply same_of_signedCount ha hb (same_length ha hb hg hd h hlen) hn
  intro k hk
  have hf : ∀ x y : Row, x.Perm y → mark k x = mark k y :=
    fun _ _ p => congrArg Int.ofNat (p.count_eq _)
  have e : signedCount k α - signedCount k β = signedCount k γ - signedCount k δ :=
    diff_test ha hb hg hd h _ hf
  rw [signedCount_same hk hg hd hlen hsize he] at e
  omega

/-- Pass both unordered pairs of boundary lengths through an equality of
two ribbon differences. Row-count equality is recovered by the degree test. -/
theorem transfer_both {α β γ δ : Row} (ha : Valid α) (hb : Valid β)
    (hg : Valid γ) (hd : Valid δ) (hn : α.sum = β.sum)
    (hsize : γ.sum = δ.sum) (hlen : γ.length = δ.length)
    (h : SameDiff α β γ δ) (hr : Same γ δ) (hc : Same (transpose γ) (transpose δ)) :
    Same α β ∧ Same (transpose α) (transpose β) := by
  refine ⟨transfer ha hb hg hd hn hsize hlen h hr,?_⟩
  apply transfer (transpose_valid _) (transpose_valid _) (transpose_valid _) (transpose_valid _)
    _ _ _ (transpose_diff ha hb hg hd h) hc
  · rwa [transpose_sum ha,transpose_sum hb]
  · rwa [transpose_sum hg,transpose_sum hd]
  · have hγ := transpose_length hg
    have hδ := transpose_length hd
    omega

private theorem first_row (A B C D : Nat) (hD : 1 ≤ D) :
    (firstPair A B C D).headD 0 = 1 := by
  cases D with
  | zero => omega
  | succ d => simp [firstPair,ones,List.replicate_succ]

private theorem first_column {A : Nat} (hA : 2 ≤ A) (B C D : Nat) :
    edge true (word (firstPair A B C D)) = D+1 := by
  induction D with
  | zero =>
    have he : firstPair A B C 0 = A :: B :: ones C := rfl
    rw [he,word,show A-1 = (A-2)+1 by omega,List.replicate_succ]
    rfl
  | succ d ih =>
    have he : firstPair A B C (d+1) = [1] ++ firstPair A B C d := by
      simp [firstPair,ones,List.replicate_succ]
    rw [he,word_append (by simp) (by simp [firstPair])]
    change edge true (true :: word (firstPair A B C d)) = d+1+1
    simp [edge] at ih ⊢
    exact ih

theorem firstPair_ends {A B C D : Nat} (hp : BParams A B C D) :
    Same (firstPair A B C D) (firstPair B A C D) ∧
      Same (transpose (firstPair A B C D)) (transpose (firstPair B A C D)) := by
  obtain ⟨hB,hAB,hC,hCD⟩ := hp
  have hA : 2 ≤ A := by omega
  have hD : 1 ≤ D := by omega
  constructor
  · unfold Same
    left
    rw [rev_first,rev_first,first_row A B C D hD,first_row B A C D hD,
      first_row B A D C hC,first_row A B D C hC]
    exact ⟨rfl,rfl⟩
  · unfold Same
    left
    rw [← (end_columns _).1,← (end_columns _).1,← (end_columns _).2,← (end_columns _).2,
      ← word_reverse,← word_reverse,rev_first,rev_first,
      first_column hA,first_column hB,first_column hA,first_column hB]
    exact ⟨rfl,rfl⟩

/-- End-row and end-column equality for a difference equal to the
two-hook determinant, obtained by direct comparison with Family 1. -/
theorem same_hookDet {α β : Row} {A B C D : Nat}
    (hp : BParams A B C D) (ha : Valid α) (hb : Valid β) (hn : α.sum = β.sum)
    (h : ∀ z, (tomCoeff ribbon α z : Int) - tomCoeff ribbon β z = hookDet A B C D z) :
    Same α β ∧ Same (transpose α) (transpose β) := by
  have hA : 0 < A := Nat.lt_trans (Nat.lt_of_succ_lt hp.1) hp.2.1
  have hB : 0 < B := Nat.lt_of_succ_lt hp.1
  have hg : Valid (firstPair A B C D) := ⟨by simp [firstPair],first_valid hA hB _ _⟩
  have hd : Valid (firstPair B A C D) := ⟨by simp [firstPair],first_valid hB hA _ _⟩
  have hv := firstPair_ends hp
  apply transfer_both ha hb hg hd hn _ _ _ hv.1 hv.2
  · simp [firstPair,Nat.add_left_comm A B]
  · simp [firstPair]
  · intro z
    rw [h,tom_eq_coeff,tom_eq_coeff]
    have ref : Diff (firstPair A B C D) (firstPair B A C D) (hookDet A B C D) :=
      (family_one_iff hA hB _ _ _).mpr (fun w => by unfold hookDet; omega)
    rw [ref]
    omega

end Ends

private theorem positive_B {α β : Row} {A B C D : Nat}
    (he : TomNear α β (BShape A B C D)) (hp : BParams A B C D)
    (ha : Composition α) (hb : Composition β) :
    Valid α ∧ Valid β ∧ 1 < α.sum ∧ 1 < β.sum := by
  have hn := equal_weights ((near_iff _ _ _).mp he)
  have hν : 1 < (BShape A B C D).sum := by
    have := hp.1
    simp [BShape]
    omega
  have h₁ : 1 < α.sum := by rwa [hn.1]
  have h₂ : 1 < β.sum := by rwa [hn.2]
  exact ⟨⟨by intro e; simp [e] at h₁,ha⟩,⟨by intro e; simp [e] at h₂,hb⟩,h₁,h₂⟩

/-- English manuscript, Lemma 7.3 (B5). The conclusion is in the same
orientation as `Cut.PrefixIdentity.end_pairs`. -/
theorem TomNear.end_pairs {α β : Row} {A B C D : Nat}
    (he : TomNear α β (BShape A B C D)) (hp : BParams A B C D)
    (ha : Composition α) (hb : Composition β) :
    SamePair (α.headD 0) (α.reverse.headD 0) (β.headD 0) (β.reverse.headD 0) ∧
    SamePair ((transpose α).reverse.headD 0) ((transpose α).headD 0)
      ((transpose β).reverse.headD 0) ((transpose β).headD 0) := by
  have hn := equal_weights ((near_iff _ _ _).mp he)
  have hd (z : Row) : (tomCoeff ribbon α z : Int) - tomCoeff ribbon β z = hookDet A B C D z :=
    (he z).trans (Giambelli.english A B C D hp z).symm
  obtain ⟨hα,hβ,_⟩ := positive_B he hp ha hb
  obtain ⟨hr,hc⟩ := Ends.same_hookDet hp hα hβ (hn.1.trans hn.2.symm) hd
  refine ⟨hr,?_⟩
  rcases hc with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact Or.inl ⟨h₂,h₁⟩
  · exact Or.inr ⟨h₂,h₁⟩


/-- The two main branches in the necessity proof of Theorem B. Mixed
end letters allow independent orientations. Equal letters can be made
zero simultaneously, using transposition if needed. -/
theorem TomNear.endpoint_cases {α β : Row} {A B C D : Nat}
    (he : TomNear α β (BShape A B C D)) (hp : BParams A B C D)
    (ha : Composition α) (hb : Composition β) :
    (∃ w f : Word, (w = word α ∨ w = (word α).reverse) ∧
      (f = word β ∨ f = (word β).reverse) ∧
      Cut.Ends w true false ∧ Cut.Ends f true false) ∨
    (Cut.Ends (word α) false false ∧ Cut.Ends (word β) false false) ∨
    (Cut.Ends (dual (word α)) false false ∧ Cut.Ends (dual (word β)) false false) := by
  obtain ⟨hα,hβ,h₁,h₂⟩ := positive_B he hp ha hb
  have hw : word α ≠ [] := by
    intro e
    rw [← word_size hα,e] at h₁
    simp at h₁
  have hf : word β ≠ [] := by
    intro e
    rw [← word_size hβ,e] at h₂
    simp at h₂
  apply endpoint_reduction hw hf
  apply same_letters hw hf
  rw [(end_rows hα).1,(end_rows hα).2,(end_rows hβ).1,(end_rows hβ).2]
  exact (he.end_pairs hp ha hb).1

end Tom41.Tableaux
