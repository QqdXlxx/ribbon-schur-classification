import Tom41.Endpoints
import Tom41.GridWitness
import Tom41.Compare

/-!
# Passing from an initial form of a straight shape to a cut-word determinant

The remaining Schur input is independent of ribbons. It asks for an h-expansion
with specified lowest component. The leading determinant need not be assumed
nonzero. Its diagonal term survives by rigidity.
-/
namespace Tom41.Leading
open Cut Tableaux Tableaux.Diagram Tableaux.HIndep Descent Sumset Paths Witness

abbrev Expansion := List (Row × Int)

def evaluate (ts : Expansion) (F : Row → Int) : Int :=
  total ts fun p => p.2 * F p.1

structure Represents (ν : Row) (ts : Expansion) : Prop where
  pos : ∀ p ∈ ts, Composition p.1
  eq : ∀ z, evaluate ts (fun s => hMonomial s z) = (tomCoeff straight ν z : Int)

def InitialSchur : Prop :=
  ∀ ν : Row, Partition ν → 3 ≤ third ν →
    ∃ (ts : Expansion) (u v : Row) (ε : Int), Represents ν ts ∧
      3 ≤ u.length ∧ u.length = v.length ∧ u.Pairwise (· < ·) ∧ v.Pairwise (· < ·) ∧
      ν.sum = (indices u v).sum ∧ (ε = 1 ∨ ε = -1) ∧
      ∀ a, Valid a → ν.sum = a.sum → a.length ≤ u.length →
        evaluate ts (mult a) = if a.length = u.length then ε * det u v a else 0

def terms (w : Word) (s : Int) : Expansion :=
  (cutSubsets w).map (fun t => (decode t,s * ribbonCoeff w t))

theorem test_eq {α β ν : Row} {ts : Expansion} (ha : Valid α) (hb : Valid β)
    (h : TomNear α β ν) (r : Represents ν ts) (a : Row) :
    testRibbon (mult a) (word α) - testRibbon (mult a) (word β) = evaluate ts (mult a) := by
  let xs := terms (word α) 1 ++ terms (word β) (-1) ++ ts.map (fun p => (p.1,-p.2))
  have hp : ∀ p ∈ xs, Composition p.1 := by
    intro p hm
    rcases List.mem_append.mp hm with h₁|h₁
    · rcases List.mem_append.mp h₁ with h₂|h₂ <;>
        obtain ⟨t,_,rfl⟩ := List.mem_map.mp h₂ <;> exact (decode_valid t).2
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h₁
      exact r.pos p hp
  have e (F : Row → Int) :
      evaluate xs F = testRibbon F (word α) - testRibbon F (word β) - evaluate ts F := by
    have ev (u v : Expansion) : evaluate (u ++ v) F = evaluate u F + evaluate v F := by
      simp [evaluate,total]
    have es (w : Word) (s : Int) : evaluate (terms w s) F = s * testRibbon F w := by
      simp only [evaluate,terms,total,List.map_map,Function.comp_def,Int.mul_assoc]
      exact tot_mul _ _ _
    have en : evaluate (ts.map fun p => (p.1,-p.2)) F = -evaluate ts F := by
      simp only [evaluate,total,List.map_map,Function.comp_def,Int.neg_mul]
      exact tot_neg _ _
    unfold xs
    rw [ev,ev,es,es,en]
    simp [Int.sub_eq_add_neg]
  have he (z : Row) : evaluate xs (fun s => hMonomial s z) = 0 := by
    rw [e,r.eq]
    change coarseningSum (word α) z - coarseningSum (word β) z - _ = 0
    unfold coarseningSum
    rw [← tomCoeff_coarsening _ ha,← tomCoeff_coarsening _ hb,h z]
    omega
  have t : evaluate xs (mult a) = 0 := hMonomial_specialize (s:=Prod.fst)
    (c:=Prod.snd) hp he (mult a) (fun _ _ h => single_perm h a)
  rw [e] at t
  omega

theorem test_point (w : Word) {a : Row} (ha : Valid a) :
    testRibbon (Paths.single a) w = ribbonCoeff w (word a) := by
  by_cases hm : word a ∈ cutSubsets w
  · have e := tot_at (f:=fun t => ribbonCoeff w t * Paths.single a (decode t))
      (cutSubsets_nodup w) hm (by
        intro t _ ht
        have hn : decode t ≠ a := by
          intro e
          apply ht
          rw [← e,word_decode]
        simp [Paths.single,hn])
    simpa [Paths.single,decode_word ha,total,testRibbon] using e
  · have hn : mask w (word a) = false := by simpa [mem_cutSubsets] using hm
    rw [ribbonCoeff,chiCoeff,hn]
    simp only [Bool.false_eq_true,ite_false,Int.mul_zero]
    apply tot_zero
    intro t ht
    have he : decode t ≠ a := by
      intro e
      apply hm
      rwa [← e,word_decode]
    simp [Paths.single,he]

theorem test_mult (w : Word) {a : Row} (ha : Valid a) :
    testRibbon (mult a) w = (-1 : Int)^w.count true * Descent.coeff w a := by
  let F := fun t (z : Int × Row) => ribbonCoeff w t * Paths.single z.2 (decode t)
  have h : testRibbon (mult a) w = total (cutSubsets w) (fun t => total (signed a) (F t)) := by
    apply tot_congr
    intro t _
    unfold F
    rw [tot_mul]
    simp [total,mult,Paths.single,eq_comm]
  rw [h,tot_swap]
  change _ = _ * total (signed a) (fun p => chiCoeff w (word p.2))
  rw [← tot_mul]
  apply tot_congr
  intro p hp
  exact test_point w (valid_perm (signed_perm hp) ha)

theorem test_one (w : Word) :
    testRibbon (mult [w.length+1]) w = Endpoints.sign w := by
  have e := test_mult w (a:=[w.length+1]) (by simp [Valid])
  have he : Descent.coeff w [w.length+1] = 1 := by
    change chiCoeff w (word [w.length+1]) + 0 = 1
    have hm := mem_cutSubsets.mp (Hook.noCuts w)
    simp [chiCoeff,word,hm,List.count_replicate]
  rw [e,he,Int.mul_one]
  rfl

theorem to_candidate (hs : InitialSchur) {α β ν : Row} (ha : Valid α) (hb : Valid β)
    (hp : Partition ν) (he : TomNear α β ν) (h₃ : 3 ≤ third ν) :
    ∃ u v σ, Candidate (word β) (word α) u v σ := by
  obtain ⟨ts,u,v,ε,r,hr,hl,hu,hv,hw,hε,hinit⟩ := hs ν hp h₃
  obtain ⟨h₁,h₂⟩ := equal_weights ((near_iff _ _ _).mp he)
  have hw₁ := (word_size ha).trans h₁
  have hw₂ := (word_size hb).trans h₂
  have eq : (word β).length = (word α).length := by omega
  have htest := test_eq ha hb he r
  have sg : Endpoints.sign (word β) = Endpoints.sign (word α) := by
    have h := htest [(word α).length+1]
    have t := test_one (word β)
    rw [eq] at t
    rw [test_one,t,hinit _ (by simp [Valid]) (by simp [hw₁]) (by simp;omega),
      ite_eq_right (by simp;omega)] at h
    omega
  have ss := Endpoints.sign_cases (word α)
  have sl (a : Row) (h : Valid a) (hw' : (word β).length + 1 = a.sum) (hj : a.length ≤ u.length) :
      Descent.coeff (word α) a - Descent.coeff (word β) a =
        Endpoints.sign (word α) * (if a.length = u.length then ε * det u v a else 0) := by
    have t := htest a
    rw [test_mult _ h,test_mult _ h,hinit a h (hw₂.symm.trans hw') hj] at t
    unfold Endpoints.sign at sg ss ⊢
    rw [sg] at t
    rcases ss with e|e <;> rw [e] at t ⊢ <;> simp at t ⊢ <;> omega
  refine ⟨u,v,Endpoints.sign (word α)*ε,hr,hl,hu,hv,eq,hw₂.trans hw,?_,?_,?_,?_⟩
  · rcases ss with e|e <;> rcases hε with rfl|rfl <;> simp [e]
  · intro a h hw' hj
    have t := sl a h hw' (Nat.le_of_lt hj)
    rw [ite_eq_right (Nat.ne_of_lt hj),Int.mul_zero] at t
    omega
  · intro a h hw' hj
    rw [sl a h hw' (Nat.le_of_eq hj),ite_eq_left hj,Int.mul_assoc]
  · obtain ⟨hk,_,he'⟩ := index_data hl
    have hn : indices u v ≠ [] := by intro e; rw [e] at hk; simp at hk; omega
    exact ⟨_,⟨hn,he'⟩,hw₂.trans hw,hk,survives (hit_diag hv) (rigid_diag hu hv hl)⟩

end Tom41.Leading
