import Tom41.Depth

/-! # Prefix and interval evaluations

M is the weight of a word. P sums the weights of prefixes, with a factor
z per omitted position. E sums the weights of complements of nonempty
intervals, with a factor z per deleted position. The third variable makes
reciprocity available over the integers without polynomial division.
-/
namespace Tom41.Prefix
open Cut Endpoints

def letter (x y : Int) (b : Bool) : Int := if b then y else x

def M (x y : Int) : Word → Int
  | [] => 1
  | b::t => letter x y b * M x y t

def P (x y z : Int) : Word → Int
  | [] => 1
  | b::t => z^(t.length+1) + letter x y b * P x y z t

def E (x y z : Int) : Word → Int
  | [] => 0
  | b::t => z * P x y z t.reverse + letter x y b * E x y z t

def Q (x y : Int) : Word → Int
  | [] => 0
  | b::t => letter x y b * P x y 1 t + Q x y t

def H (x z : Int) : Nat → Int
  | 0 => 0
  | n+1 => z^n + x * H x z n

theorem H_unit (x : Int) (n : Nat) : H x 1 n = geometric x n := by
  induction n <;> simp_all [H,geometric,Int.one_pow]

theorem H_factor (x y : Int) {n : Nat} (hn : 0 < n) :
    H y (x*y) n = y^(n-1) * geometric x n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [H,geometric]
    | succ n =>
      have t (k : Nat) : geometric x (k+1) = geometric x k + x^k := by
        induction k with
        | zero => simp [geometric]
        | succ k ih =>
          rw [geometric.eq_2 x (k+1),ih,Int.pow_succ]
          rw [geometric.eq_2 x k] at ih
          grind
      rw [H,ih (by omega),t (n+1),Int.mul_pow]
      simp only [Nat.add_sub_cancel,Int.pow_succ]
      grind

theorem m_counts (x y : Int) (t : Word) :
    M x y t = x^(t.count false) * y^(t.count true) := by
  induction t with
  | nil => simp [M]
  | cons b t ih =>
    cases b <;> simp [M,letter,ih,Int.pow_succ] <;> grind

theorem m_append (x y : Int) (u v : Word) :
    M x y (u++v) = M x y u * M x y v := by
  rw [m_counts,List.count_append,List.count_append,m_counts,m_counts,Int.pow_add,Int.pow_add]
  grind

@[simp] theorem m_reverse (x y : Int) (t : Word) : M x y t.reverse = M x y t := by
  simp [m_counts]

theorem m_same {u v : Word} (hl : u.length = v.length) (hr : u.count true = v.count true)
    (x y : Int) : M x y u = M x y v := by
  have h1 := word_total u
  have h2 := word_total v
  rw [m_counts,m_counts,hr,show u.count false = v.count false by omega]

theorem p_eval (x y : Nat) (t : Word) : P x y 1 t = (prefixEval x y t : Int) := by
  induction t with
  | nil => rfl
  | cons b t ih => cases b <;> simp [P,letter,prefixEval,ih,Int.one_pow]

theorem p_diag (x : Int) (t : Word) : P x x 1 t = geometric x (t.length+1) := by
  induction t with
  | nil => simp [P,geometric]
  | cons b t ih =>
    rw [P,ih,List.length_cons,geometric.eq_2 x (t.length+1)]
    simp [letter,Int.one_pow]

theorem p_snoc (x y z : Int) (t : Word) (b : Bool) :
    P x y z (t++[b]) = z * P x y z t + M x y t * letter x y b := by
  induction t with
  | nil => simp [P,M,Int.pow_one]
  | cons c t ih =>
    rw [List.cons_append,P,ih,P,M]
    simp only [List.length_append,List.length_cons,List.length_nil,Int.pow_succ]
    grind

theorem p_append (x y z : Int) (u v : Word) :
    P x y z (u++v) = z^v.length * (P x y z u - M x y u) + M x y u * P x y z v := by
  induction u with
  | nil => simp [P,M]
  | cons b u ih =>
    rw [List.cons_append,P,ih,P,M,List.length_append,Int.pow_succ,Int.pow_add,Int.pow_succ]
    grind

theorem e_middle (x y z : Int) (u v : Word) (b : Bool) :
    E x y z (u ++ b::v) = letter x y b * (E x y z u * M x y v + M x y u * E x y z v) +
      z * P x y z u * P x y z v.reverse := by
  induction u with
  | nil => simp [E,M,P]; grind
  | cons c u ih =>
    rw [List.cons_append,E,ih,E,M,P,List.reverse_append,List.reverse_cons,List.append_assoc,
      p_append x y z v.reverse,p_append x y z [b],m_reverse]
    simp only [M,P,List.length_append,List.length_cons,List.length_nil,List.length_reverse,
      Int.pow_succ,Int.pow_zero]
    grind

theorem e_snoc (x y z : Int) (t : Word) (b : Bool) :
    E x y z (t++[b]) = z * P x y z t + letter x y b * E x y z t := by
  rw [e_middle]
  simp [E,M,P,Int.add_comm]

@[simp] theorem e_reverse (x y z : Int) (t : Word) :
    E x y z t.reverse = E x y z t := by
  induction t with
  | nil => rfl
  | cons b t ih => rw [List.reverse_cons,e_snoc,ih,E]

theorem p_reciprocal (x y : Int) (t : Word) :
    P y x (x*y) t.reverse = M y x t * P x y 1 t := by
  induction t with
  | nil => simp [M,P]
  | cons b t ih =>
    rw [List.reverse_cons,p_snoc,ih,M,P]
    cases b <;> simp [letter] <;> grind

theorem e_reciprocal (x y : Int) (t : Word) :
    E y x (x*y) t = M y x t * Q x y t := by
  induction t with
  | nil => simp [E,Q]
  | cons b t ih =>
    rw [E,p_reciprocal,ih,M,Q]
    cases b <;> simp only [letter,ite_true,Bool.false_eq_true,ite_false] <;> grind

theorem product (x y : Int) (t : Word) :
    P x y 1 t * P x y 1 t.reverse =
      E x y 1 t + M x y t * ((t.length : Int) + 1 + Q x y t) := by
  induction t with
  | nil => simp [P,E,M,Q]
  | cons b t ih =>
    rw [List.reverse_cons,p_snoc,P,E,M,Q,List.length_cons,Int.natCast_succ]
    simp only [Int.one_pow,m_reverse]
    grind

end Tom41.Prefix
