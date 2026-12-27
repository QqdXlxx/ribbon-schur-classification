import Tom41.JacobiSign

/-!
# Lattice paths for the Jacobi–Trudi determinant

A path records its starting abscissa and the levels of its horizontal
steps in increasing order. At level m it traverses the closed interval
from stage m to stage (m+1). At a collision we exchange the two paths
below this level and reconnect at level m. Paths above it are unchanged.
-/
namespace Tom41.Jacobi
open Tableaux

abbrev Path := Nat × Row
abbrev Family := List Path

def low (m : Nat) (r : Row) := r.filter (fun a => a < m)
def high (m : Nat) (r : Row) := r.filter (fun a => m < a)
def stage (m : Nat) (p : Path) := p.1 + (low m p.2).length
def finish (p : Path) := p.1 + p.2.length

def origins (t : Family) := t.map Prod.fst
def labels (t : Family) := t.map Prod.snd
def content (t : Family) := (labels t).flatten
def finalPos (t : Family) := t.map finish
def positions (m : Nat) (t : Family) := t.map (stage m)
def Ordered (t : Family) : Prop := ∀ p ∈ t, Weak p.2

@[simp] theorem stage_zero (p : Path) : stage 0 p = p.1 := by simp [stage,low]

theorem stage_step (p : Path) (i : Nat) :
    stage (i+1) p = stage i p + p.2.count i := by
  have aux (r : Row) : (low (i+1) r).length = (low i r).length + r.count i := by
    induction r with
    | nil => rfl
    | cons a r ih =>
      simp only [low,List.filter_cons,List.count_cons,decide_eq_true_eq,beq_iff_eq] at *
      split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega
  rw [stage,stage,aux,Nat.add_assoc]

theorem stage_mono (p : Path) (m : Nat) : stage m p ≤ stage (m+1) p := by
  rw [stage_step]; omega

theorem stage_final (p : Path) {m : Nat} (h : ∀ a ∈ p.2, a < m) :
    stage m p = finish p := by
  simp only [stage,finish,low,List.filter_eq_self.mpr (fun a ha => decide_eq_true (h a ha))]

theorem path_ext {p q : Path} (hp : Weak p.2) (hq : Weak q.2)
    (he : ∀ i, stage i p = stage i q) : p = q := by
  apply Prod.ext
  · simpa using he 0
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm) hp hq
  apply List.perm_iff_count.mpr
  intro a
  have e := he (a+1)
  rw [stage_step,stage_step,he a] at e
  omega

def reconnect (m : Nat) (p q : Path) : Path :=
  (p.1, low m p.2 ++ List.replicate (stage (m+1) q - stage m p) m ++ high m q.2)

theorem ordered_reconnect (m : Nat) {p q : Path} (hp : Weak p.2) (hq : Weak q.2) :
    Weak (reconnect m p q).2 := by
  unfold reconnect Weak
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_append.mpr ⟨hp.filter _,List.pairwise_replicate.mpr (Or.inr (by omega)),?_⟩,
    hq.filter _,?_⟩
  · intro x hx y hy
    have h := of_decide_eq_true (List.mem_filter.mp hx).2
    have := (List.mem_replicate.mp hy).2
    omega
  · intro x hx y hy
    have := of_decide_eq_true (List.mem_filter.mp hy).2
    rcases List.mem_append.mp hx with hx | hx
    · have := of_decide_eq_true (List.mem_filter.mp hx).2; omega
    · have := (List.mem_replicate.mp hx).2; omega

private theorem low_split (m i : Nat) (r : Row) (h : m < i) :
    (low i r).length = (low (m+1) r).length + (low i (high m r)).length := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    simp only [low,high,List.filter_cons,decide_eq_true_eq] at *
    by_cases h₁ : a < i <;> by_cases h₂ : m < a <;>
      simp only [h₁,h₂,show a < m+1 ↔ ¬m < a by omega,not_true_eq_false,not_false_eq_true,ite_true,ite_false,List.filter_cons,decide_eq_true_eq,List.length_cons] <;> omega

private theorem finish_split (m : Nat) (r : Row) :
    r.length = (low (m+1) r).length + (high m r).length := by
  induction r with
  | nil => rfl
  | cons x r ih =>
    simp only [low,high,List.filter_cons,decide_eq_true_eq,List.length_cons] at *
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem stage_reconnect {m : Nat} {p q : Path} (h : stage m p ≤ stage (m+1) q)
    (i : Nat) :
    stage i (reconnect m p q) = if i ≤ m then stage i p else stage i q := by
  by_cases hi : i ≤ m
  · have h₁ : low i (low m p.2) = low i p.2 := by
      simp only [low,List.filter_filter]
      apply List.filter_congr
      intro x _
      simp; omega
    have h₂ : low i (high m q.2) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a ha
      have := of_decide_eq_true (List.mem_filter.mp ha).2
      simp; omega
    simp only [stage,reconnect,low,List.filter_append,List.filter_replicate,
      decide_eq_true_eq,show ¬m < i by omega,ite_false,hi,ite_true,List.append_nil]
    unfold low at h₁ h₂
    rw [h₁,h₂,List.append_nil]
  · have h₁ : low i (low m p.2) = low m p.2 := by
      apply List.filter_eq_self.mpr
      intro x hx
      have := of_decide_eq_true (List.mem_filter.mp hx).2
      simp; omega
    have he := low_split m i q.2 (by omega)
    simp only [stage,reconnect,low,List.filter_append,List.filter_replicate,
      decide_eq_true_eq,show m < i by omega,ite_true,hi,ite_false,List.length_append,List.length_replicate]
    unfold low at h₁ he
    rw [h₁]
    unfold stage low at h
    omega

theorem finish_reconnect {m : Nat} {p q : Path} (h : stage m p ≤ stage (m+1) q) :
    finish (reconnect m p q) = finish q := by
  have e := finish_split m q.2
  simp only [finish,reconnect,List.length_append,List.length_replicate]
  unfold stage at h ⊢
  omega

theorem reconnect_count {m : Nat} {p q : Path} (hp : stage m p ≤ stage (m+1) q)
    (hq : stage m q ≤ stage (m+1) p) (i : Nat) :
    (reconnect m q p).2.count i + (reconnect m p q).2.count i =
      p.2.count i + q.2.count i := by
  have e (j : Nat) :
      stage j (reconnect m q p) + stage j (reconnect m p q) = stage j p + stage j q := by
    rw [stage_reconnect hq,stage_reconnect hp]
    split <;> omega
  have h := e (i+1)
  simp only [stage_step] at h
  have := e i
  omega

theorem reconnect_twice {m : Nat} {p q : Path} (wp : Weak p.2) (wq : Weak q.2)
    (hp : stage m p ≤ stage (m+1) q) (hq : stage m q ≤ stage (m+1) p) :
    reconnect m (reconnect m p q) (reconnect m q p) = p := by
  have hc : stage m (reconnect m p q) ≤ stage (m+1) (reconnect m q p) := by
    rw [stage_reconnect hp,stage_reconnect hq]
    rw [ite_eq_left (Nat.le_refl _),ite_eq_right (show ¬m+1 ≤ m by omega)]
    exact stage_mono p m
  apply path_ext (ordered_reconnect _ (ordered_reconnect _ wp wq) (ordered_reconnect _ wq wp)) wp
  intro i
  rw [stage_reconnect hc,stage_reconnect hp,stage_reconnect hq]
  split <;> rfl

def separated : Row → Row → Bool
  | x :: u, y :: v => decide (x > y) && separated u v
  | _, _ => true

def safe (m : Nat) (t : Family) : Bool := separated (positions m t) (positions (m+1) t).tail
def Clear (t : Family) : Prop := ∀ m, safe m t = true

theorem safe_cons (m : Nat) (p q : Path) (t : Family) :
    safe m (p::q::t) = true ↔
      stage m p > stage (m+1) q ∧ safe m (q :: t) = true := by
  simp [safe,separated,positions]

def AdjSwap (s t : Row) : Prop :=
  ∃ l x y r, s = l ++ x :: y :: r ∧ t = l ++ y :: x :: r

theorem AdjSwap.cons {s t : Row} (h : AdjSwap s t) (z : Nat) :
    AdjSwap (z :: s) (z :: t) := by
  obtain ⟨l,x,y,r,rfl,rfl⟩ := h
  exact ⟨z::l,x,y,r,rfl,rfl⟩

theorem AdjSwap.perm {s t : Row} (h : AdjSwap s t) : t.Perm s := by
  obtain ⟨l,x,y,r,rfl,rfl⟩ := h
  exact (List.Perm.swap _ _ _).append_left _

theorem AdjSwap.sign {s t : Row} (h : AdjSwap s t) (hn : s.Nodup) :
    (-1:Int)^inv t = -((-1:Int)^inv s) := by
  obtain ⟨l,x,y,r,rfl,rfl⟩ := h
  have hd := (List.nodup_append.mp hn).2.1
  exact inv_swap l r (fun e => (List.nodup_cons.mp hd).1 (by simp [e]))

def patch (m : Nat) : Family → Family
  | [] => []
  | [x] => [x]
  | x :: y :: t =>
    if stage m x > stage (m+1) y
    then x :: patch m (y :: t)
    else reconnect m y x :: reconnect m x y :: t

structure Result (t u : Family) : Prop where
  ord : Ordered u
  shape : finalPos u = finalPos t
  weight : (content u).Perm (content t)
  flip : AdjSwap (origins t) (origins u)

structure Patched (m : Nat) (t u : Family) : Prop extends Result t u where
  later : ∀ i, m < i → positions i u = positions i t
  bad : safe m u ≠ true
  back : patch m u = t

theorem ordered_cons {x : Path} {t : Family} :
    Ordered (x::t) ↔ Weak x.2 ∧ Ordered t := by simp [Ordered]

theorem content_cons (x : Path) (t : Family) :
    content (x::t) = x.2 ++ content t := rfl

theorem patch_spec (m : Nat) (t : Family) (ho : Ordered t)
    (hu : safe (m+1) t = true) (hb : safe m t ≠ true) : Patched m t (patch m t) := by
  match t with
  | [] => exact False.elim (hb rfl)
  | [_] => exact False.elim (hb rfl)
  | x::y::t =>
    obtain ⟨hx,ht⟩ := ordered_cons.mp ho
    obtain ⟨hy,hr⟩ := ordered_cons.mp ht
    obtain ⟨hc,hs⟩ := (safe_cons _ _ _ _).mp hu
    by_cases h : stage m x > stage (m+1) y
    · have hn : safe m (y::t) ≠ true := fun e => hb ((safe_cons _ _ _ _).mpr ⟨h,e⟩)
      have ph := patch_spec m _ ht hs hn
      rw [patch,ite_eq_left h]
      have peel : ∀ u, positions (m+1) u = positions (m+1) (y::t) →
          safe m u ≠ true → patch m u = y::t →
          safe m (x::u) ≠ true ∧ patch m (x::u) = x::y::t := by
        intro u he hb hbk
        cases u with
        | nil => contradiction
        | cons z r =>
          have ez : stage (m+1) z = stage (m+1) y := (List.cons.inj he).1
          have hg : stage m x > stage (m+1) z := by rwa [ez]
          exact ⟨fun e => hb ((safe_cons _ _ _ _).mp e).2,by rw [patch,ite_eq_left hg,hbk]⟩
      have invp := peel _ (ph.later (m+1) (by omega)) ph.bad ph.back
      exact ⟨⟨ordered_cons.mpr ⟨hx,ph.ord⟩,congrArg (finish x :: ·) ph.shape,
          ph.weight.append_left x.2,ph.flip.cons x.1⟩,
        fun i hi => congrArg (stage i x :: ·) (ph.later i hi),invp.1,invp.2⟩
    · have h₁ : stage m x ≤ stage (m+1) y := by omega
      have h₂ : stage m y ≤ stage (m+1) x := by
        have := stage_mono y m
        have := stage_mono y (m+1)
        omega
      have h₃ : ¬stage m (reconnect m y x) > stage (m+1) (reconnect m x y) := by
        rw [stage_reconnect h₂,stage_reconnect h₁,ite_eq_left (Nat.le_refl _),
          ite_eq_right (show ¬m+1 ≤ m by omega)]
        exact Nat.not_lt.mpr (stage_mono y m)
      rw [patch,ite_eq_right h]
      refine ⟨⟨ordered_cons.mpr ⟨ordered_reconnect m hy hx,
        ordered_cons.mpr ⟨ordered_reconnect m hx hy,hr⟩⟩,?_,?_,⟨[],x.1,y.1,origins t,rfl,rfl⟩⟩,
        ?_,fun e => h₃ ((safe_cons _ _ _ _).mp e).1,?_⟩
      · simp only [finalPos,List.map_cons,finish_reconnect h₁,finish_reconnect h₂]
      · apply List.perm_iff_count.mpr
        intro a
        simp only [content_cons,List.count_append]
        have := reconnect_count h₁ h₂ a
        omega
      · intro i hi
        simp only [positions,List.map_cons,stage_reconnect h₁,stage_reconnect h₂,
          ite_eq_right (show ¬i ≤ m by omega)]
      · rw [patch,ite_eq_right h₃,reconnect_twice hx hy h₁ h₂,reconnect_twice hy hx h₂ h₁]
termination_by t.length
decreasing_by all_goals simp

/-- Visit levels in decreasing order and take the first colliding
adjacent pair at the highest occupied collision level. -/
def exchange : Nat → Family → Family
  | 0, t => t
  | m+1, t => if safe m t then exchange m t else patch m t

theorem exchange_spec (n : Nat) (t : Family) (ho : Ordered t)
    (hu : ∀ m, n ≤ m → safe m t = true) (hb : ¬ Clear t) :
    Result t (exchange n t) ∧ ¬Clear (exchange n t) ∧ exchange n (exchange n t) = t ∧
    ∀ i, n ≤ i → positions i (exchange n t) = positions i t := by
  induction n with
  | zero => exact False.elim (hb (fun m => hu m (Nat.zero_le _)))
  | succ m ih =>
    by_cases h : safe m t = true
    · have h' (i : Nat) (hi : m ≤ i) : safe i t = true := by
        by_cases e : i = m
        · rwa [e]
        exact hu _ (by omega)
      obtain ⟨r,b,f,v⟩ := ih h'
      have e : safe m (exchange m t) = true := by
        rw [safe,v _ (by omega),v _ (by omega)]
        exact h
      rw [exchange,ite_eq_left h,exchange,ite_eq_left e]
      exact ⟨r,b,f,fun i hi => v _ (by omega)⟩
    · have r := patch_spec m t ho (hu _ (by omega)) h
      rw [exchange,ite_eq_right h,exchange,ite_eq_right r.bad]
      exact ⟨r.toResult,fun e => r.bad (e m),r.back,fun i hi => r.later i (by omega)⟩

end Tom41.Jacobi
