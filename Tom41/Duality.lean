import Tom41.Compare
/-!
# Transposition of equal ribbon differences
For an arbitrary coefficient functional F, let L act on each mandatory
cut by keeping it and on each gap by the signed sum (cut minus gap).
Expanding the ribbon then interchanges cut and gap. Permutation invariance
is proved by commuting two finite signed sums over blocks.
-/
namespace Tom41.Duality
open Cut Tableaux Tableaux.Diagram

def L : Word → (Word → Int) → Int
  | [], f => f []
  | true::w, f => L w (fun u => f (true::u))
  | false::w, f => L w (fun u => f (true::u)) - L w (fun u => f (false::u))

theorem L_sub (w : Word) (f g : Word → Int) :
    L w (fun v => f v - g v) = L w f - L w g := by
  induction w generalizing f g with
  | nil => rfl
  | cons x w ih =>
    cases x <;> simp only [L]
    · rw [ih (fun v => f (true::v)) (fun v => g (true::v)),
        ih (fun v => f (false::v)) (fun v => g (false::v))]
      omega
    · exact ih (fun v => f (true::v)) (fun v => g (true::v))

theorem commute (u v : Word) (f : Word → Word → Int) :
    L u (fun a => L v (fun b => f a b)) = L v (fun b => L u (fun a => f a b)) := by
  induction u generalizing f with
  | nil => rfl
  | cons x u ih =>
    cases x <;> simp only [L]
    · rw [ih (fun a b => f (true :: a) b),ih (fun a b => f (false :: a) b)]
      exact (L_sub v _ _).symm
    · exact ih (fun a b => f (true :: a) b)

theorem L_join (u v : Word) (f : Word → Int) :
    L (u ++ true::v) f = L u (fun a => L v (fun b => f (a ++ true::b))) := by
  induction u generalizing f with
  | nil => rfl
  | cons x u ih =>
    cases x <;> simp only [List.cons_append,L]
    · rw [ih,ih]
    · rw [ih]

theorem decode_join (u v : Word) :
    decode (u ++ true::v) = decode u ++ decode v := by
  have hu := decode_valid u
  have hv := decode_valid v
  have h : Valid (decode u ++ decode v) := by
    constructor
    · simp [hu.1]
    · intro a ha
      rcases List.mem_append.mp ha with h|h
      · exact hu.2 _ h
      · exact hv.2 _ h
  apply word_injective (decode_valid _) h
  rw [word_decode,word_append hu.1 hv.1,word_decode,word_decode]

def E : Row → (Row → Int) → Int
  | [], f => f []
  | n::ns, f => L (word [n]) (fun a => E ns (fun s => f (decode a ++ s)))

theorem E_eq (s : Row) (h : s ≠ []) (f : Row → Int) :
    E s f = L (word s) (fun a => f (decode a)) := by
  induction s generalizing f with
  | nil => contradiction
  | cons n s ih =>
    cases s with
    | nil => simp [E]
    | cons m s =>
      have hh : word (n::m::s) = word [n] ++ true::word (m::s) :=
        word_append (a:=[n]) (b:=m::s) (by simp) (by simp)
      rw [E,hh,L_join]
      apply congrArg (L _)
      funext a
      rw [ih (by simp)]
      simp only [decode_join]

theorem E_perm {s t : Row} (p : s.Perm t)
    (f : Row → Int) (hf : ∀ a b : Row, a.Perm b → f a = f b) : E s f = E t f := by
  induction p generalizing f with
  | nil => rfl
  | cons n h ih =>
    rw [E,E]
    apply congrArg (L _)
    funext a
    exact ih _ (fun x y hxy => hf _ _ (hxy.append_left _))
  | swap x y s =>
    simp only [E]
    rw [commute (word [y]) (word [x])
      (fun a b => E s (fun w => f (decode a ++ (decode b ++ w))))]
    apply congrArg (L _)
    funext a
    apply congrArg (L _)
    funext b
    apply congrArg (E _)
    funext w
    apply hf
    rw [← List.append_assoc,← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | trans _ _ i j => exact (i f hf).trans (j f hf)

/-- Signed coarsening operator. -/
def T (w : Word) (f : Word → Int) :=
  ((cutSubsets w).map fun v => ribbonCoeff w v * f v).sum

theorem T_zero (w : Word) (f : Word → Int) :
    T (false::w) f = T w (fun v => f (false::v)) := by
  simp [T,cutSubsets,List.map_map,Function.comp_def,ribbonCoeff,chiCoeff_cons]

theorem T_one (w : Word) (f : Word → Int) :
    T (true::w) f = T w (fun v => f (true::v)) - T w (fun v => f (false::v)) := by
  have neg (xs : List Word) (g : Word → Int) :
      (xs.map fun v => -g v).sum = -(xs.map g).sum := by
    induction xs <;> simp_all <;> omega
  simp only [T,cutSubsets,List.map_append,List.map_map,Function.comp_def,List.sum_append]
  have h (v : Word) : ribbonCoeff (true::w) (true::v) = ribbonCoeff w v := by
    simp [ribbonCoeff,chiCoeff_cons,Int.pow_succ,Int.neg_mul,Int.mul_neg]
  have h' (v : Word) : ribbonCoeff (true::w) (false::v) = -ribbonCoeff w v := by
    simp [ribbonCoeff,chiCoeff_cons,Int.pow_succ,Int.neg_mul]
  simp only [h,h',Int.neg_mul,Int.sub_eq_add_neg]
  rw [neg _ (fun v => ribbonCoeff w v * f (false::v))]

theorem exchange (w : Word) (f : Word → Int) :
    T w (fun v => L v f) = T (w.map (!·)) f := by
  induction w generalizing f with
  | nil => rfl
  | cons b w ih =>
    cases b
    · rw [T_zero,List.map_cons]
      change T w (fun v => L v (fun a => f (true::a)) - L v (fun a => f (false::a))) =
        T (true::w.map (!·)) f
      rw [T_one,← ih,← ih]
      unfold T
      generalize cutSubsets w = xs
      induction xs with
      | nil => rfl
      | cons a t h =>
        simp only [List.map_cons,List.sum_cons,Int.mul_sub] at h ⊢
        omega
    · rw [T_one,List.map_cons]
      change T w (fun v => L v (fun a => f (true::a))) -
        T w (fun v => L v (fun a => f (true::a)) - L v (fun a => f (false::a))) =
        T (false::w.map (!·)) f
      rw [T_zero,← ih]
      unfold T
      generalize cutSubsets w = xs
      induction xs with
      | nil => rfl
      | cons a t h =>
        simp only [List.map_cons,List.sum_cons,Int.mul_sub] at h ⊢
        omega

def testE (z s : Row) := E s (fun t => hMonomial t z)

theorem test_perm (z : Row) (a b : Row) (h : a.Perm b) : testE z a = testE z b :=
  E_perm h _ (fun _ _ p => hMonomial_perm p z)

theorem computeE (w : Word) (z : Row) :
    testRibbon (testE z) w = coarseningSum (w.map (!·)) z := by
  have h (v : Word) : testE z (decode v) = L v (fun u => hMonomial (decode u) z) := by
    rw [testE,E_eq _ (decode_valid v).1,word_decode]
  unfold testRibbon
  simp only [h]
  exact exchange w (fun u => hMonomial (decode u) z)

theorem ribbon_transpose (a z : Row) :
    testRibbon (testE z) (word a) = (tomCoeff ribbon (transpose a) z : Int) := by
  rw [computeE,tom_eq_coeff,← coeff_reverse _ (transpose_valid a).2,
      coeff_coarsening _ (valid_reverse (transpose_valid a)),word_reverse,word_transpose]
  simp [dual]

def SameDiff (a b c d : Row) : Prop :=
  ∀ z, (tomCoeff ribbon a z : Int) - tomCoeff ribbon b z =
    (tomCoeff ribbon c z : Int) - tomCoeff ribbon d z

theorem transpose_diff {a b c d : Row} (ha : Valid a) (hb : Valid b)
    (hc : Valid c) (hd : Valid d) (h : SameDiff a b c d) :
    SameDiff (transpose a) (transpose b) (transpose c) (transpose d) := by
  intro z
  simp only [← ribbon_transpose]
  exact diff_test ha hb hc hd h (testE z) (test_perm z)

theorem transpose_diff_iff {a b c d : Row} (ha : Valid a) (hb : Valid b)
    (hc : Valid c) (hd : Valid d) :
    SameDiff a b c d ↔ SameDiff (transpose a) (transpose b) (transpose c) (transpose d) := by
  refine ⟨transpose_diff ha hb hc hd, fun h => ?_⟩
  have ht := transpose_diff (transpose_valid _) (transpose_valid _)
    (transpose_valid _) (transpose_valid _) h
  rwa [transpose_transpose ha,transpose_transpose hb,transpose_transpose hc,transpose_transpose hd] at ht

end Tom41.Duality
