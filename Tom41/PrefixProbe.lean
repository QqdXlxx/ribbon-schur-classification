import Tom41.PrefixEarly

/-! # One-sided tests for the two-part specialization

A zero common to all intervals on each side gives a sign bound.
A single surviving interval in the other word makes that bound strict.
This replaces a full multiplicity computation in M13.
-/
namespace Tom41.Prefix
open Cut Depth Tom41.Mixed Endpoints Tableaux.HIndep

variable {w f s t : Word} {A B C D a b i j n : Nat}

theorem bit_block {c : Bool} (e : w = s ++ List.replicate n c ++ t)
    (ha : s.length < i) (hb : i ≤ s.length + n) :
    bit w i = if c then 1 else 0 := by
  rw [e,List.append_assoc,bit,ite_eq_right (show i ≠ 0 by omega),
    List.getElem?_append_right (by omega),List.getElem?_append_left (by simp;omega),
    List.getElem?_replicate,ite_eq_left (show i-1-s.length<n by omega)]
  cases c <;> rfl

theorem bit_zero (e : w = s ++ false::t) (hi : i = s.length+1) :
    bit w i = 0 := by
  rw [e,bit,ite_eq_right (show i≠0 by omega),List.getElem?_append_right (by omega),
    show i-1-s.length=0 by omega];rfl

theorem bit_one (e : w = s ++ true::t) (hi : i = s.length+1) :
    bit w i = 1 := by
  rw [e,bit,ite_eq_right (show i≠0 by omega),List.getElem?_append_right (by omega),
    show i-1-s.length=0 by omega];rfl

theorem tot_nonpos {F : Nat → Int} {s : List Nat} (h : ∀ x ∈ s, F x ≤ 0) :
    total s F ≤ 0 := by
  induction s with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    rw [tot_cons]
    exact Int.add_nonpos (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem tot_neg_hit {F : Nat → Int} {s : List Nat} (h : ∀ x ∈ s, F x ≤ 0)
    (hi : i ∈ s) (he : F i < 0) : total s F < 0 := by
  induction s with
  | nil => contradiction
  | cons x xs ih =>
    rw [tot_cons]
    have h' : ∀ y ∈ xs, F y ≤ 0 := fun y hy => h y (by simp [hy])
    rcases List.mem_cons.mp hi with rfl|hi
    · have := tot_nonpos h';omega
    · have := h x (by simp)
      have := ih h' hi;omega

theorem net_bound (w f : Word) (a b i j : Nat)
    (hi : a+p w ≤ i) (hi' : i ≤ b) (hj : a ≤ j) (hj' : j+p w ≤ b)
    (wi : bit w i=0) (wj : bit w.reverse j=0) :
    net w f a b ≤ 0 ∧
    (∀ n, n ≤ p w → W f (a+n) b = 1 → net w f a b < 0) := by
  have hl (n : Nat) (hn : n ∈ List.range (p w+1)) :
      L w f a b n = 0 - W f (a+n) b := by
    rw [List.mem_range] at hn
    rw [L,diff,W_zero (by omega : a+n ≤ i) hi' wi]
  have hL (n : Nat) (hn : n ∈ List.range (p w+1)) : L w f a b n ≤ 0 := by
    rw [hl n hn]
    have := W_bool f (a+n) b; omega
  have hR (n : Nat) (hn : n ∈ List.range (p w+1)) : R' w f a b n ≤ 0 := by
    rw [List.mem_range] at hn
    rw [R',diff,W_zero hj (by omega : j ≤ b-n) wj]
    have := W_bool f.reverse a (b-n); omega
  have hh := tot_nonpos hR
  unfold net
  constructor
  · have := tot_nonpos hL; omega
  · intro n hn he
    have hm : n ∈ List.range (p w+1) := List.mem_range.mpr (by omega)
    have := tot_neg_hit hL hm (by rw [hl n hm,he];decide)
    omega

theorem ref_zero {p q i : Nat} (hB : 2 ≤ B) (A : Nat)
    (h : ¬(B ≤ i ∧ i < B+p ∨ B+p < i ∧ i ≤ B+p+q)) :
    bit (reference A B p q) i = 0 :=
  (bit_bool _ _).resolve_right (mt (Align.ref_bit hB A p q i).mp h)

theorem net_one (h : Frame w f A B C D) :
    net w f B (B+D-1)=1 := by
  obtain ⟨hB,hA,hC,hD⟩ := h.par
  have := h.len
  rw [h.eval hB (by omega) (by omega),diff,diff]
  have h₁ : W (reference A B D C) B (B+D-1) = 1 :=
    (W_seg (by omega)).mpr fun i ha hb => (Align.ref_bit hB _ _ _ _).mpr (by omega)
  rw [h₁,W_zero (by omega : B ≤ B+C) (by omega) (ref_zero hB _ (by omega)),
    W_zero (Nat.le_refl _) (by omega) (ref_zero (B:=A) (by omega) _ (by omega)),
    W_zero (Nat.le_refl _) (by omega) (ref_zero (B:=A) (by omega) _ (by omega))]
  decide

theorem net_zero (h : Frame w f A B C D) (ha : B+1<A) :
    net w f (B+1) (B+D)=0 := by
  obtain ⟨hB,hA,hC,hD⟩ := h.par
  have := h.len
  rw [h.eval (by omega) (by omega) (by omega),diff,diff]
  rw [W_zero (by omega : B+1 ≤ B+D) (Nat.le_refl _) (ref_zero hB _ (by omega)),
    W_zero (by omega : B+1 ≤ B+C) (by omega) (ref_zero hB _ (by omega)),
    W_zero (Nat.le_refl _) (by omega) (ref_zero (B:=A) (by omega) _ (by omega)),
    W_zero (Nat.le_refl _) (by omega) (ref_zero (B:=A) (by omega) _ (by omega))]
  decide

end Tom41.Prefix
