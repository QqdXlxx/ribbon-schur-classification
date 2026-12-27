import Tom41.DegreeBlocks
import Tom41.DegreeFour

/-!
# Degrees in the off-grid variables (§5)

This proof uses the order-four threshold and does not require a rank formula
for arbitrary subsets of the variables. If each colour occurs fewer than
n times, deleting the smallest row and column retains the weaker threshold
needed at size n−1. The deleted corner is the unique smallest label, so
a same-sign witness for the smaller determinant lifts. At size four the
signed expansion gives the witness directly. If a colour occurs at least
n times, the two-block argument gives the exact degree.

Local reproof of the part of Proposition 5.2 that uses Lemma 5.1.
Write j for the total number of exceptional row and column parameters
relative to a given colour. Every matching has at most j off-grid edges.
Equality means that no edge joins two exceptions. Its nonzero residues
are therefore read separately from the exceptions on each side.
If j ≤ n the matching in `saturated` attains this bound. It first assigns
n−j ordinary pairs, smallest to smallest. These lengths are forced in
any representation of the same monomial. On the remaining two blocks
the strict maximum of the sum of squared hook lengths forces both
increasing matchings. If j < n then each ordinary parameter left in those
blocks has a smaller parameter in its own residue class, so it is at least d.

If every j is larger than n, removing one row and column decreases each j
by at most two. This suffices for the induction down to size four.
`DegreeFour` uses the 24 signed permutations of four symbolic columns.
The noncancellation tests compare whole multisets of hook indices and
apply to arbitrarily large indices and to repeated indices.
-/

namespace Tom41.Degree
open Cut Descent Sumset Paths Witness

theorem four_or_more {d : Nat} {u v : Row} (hd : 0 < d) (hu : Inc u) (hv : Inc v)
    (hl : u.length = v.length) (hn : 4 ≤ u.length) (hb : ∀ a, 4 ≤ cost d a u v) :
    ∃ p s, Protected u v p s ∧ 4 ≤ offCount d (indices u p) := by
  induction u generalizing v with
  | nil => simp at hn
  | cons x u ih =>
    cases v with
    | nil => simp at hl
    | cons y v =>
      by_cases he : ∃ a, cost d a (x::u) (y::v) ≤ (x::u).length
      · obtain ⟨a,ha⟩ := he
        obtain ⟨p,s,hp,hc,_⟩ := saturated hd hu hv hl ha
        exact ⟨p,s,hp,by rw [hc];exact hb a⟩
      · have hthin (a : Nat) : (x::u).length < cost d a (x::u) (y::v) :=
          Nat.lt_of_not_ge (fun ha => he ⟨a,ha⟩)
        by_cases hf : (x::u).length = 4
        · exact four_case hd hu hv hf (hl.symm.trans hf) (by rwa [← hf])
        · simp only [List.length_cons] at hf hn
          have hh (a : Nat) : 4 ≤ cost d a u v := by
            have hc := hthin a
            rw [List.length_cons,cost_cons] at hc
            split at hc <;> split at hc <;> omega
          obtain ⟨p,s,hp,hc⟩ := ih (List.pairwise_cons.mp hu).2
            (List.pairwise_cons.mp hv).2 (Nat.succ.inj hl) (by omega) hh
          refine ⟨y::p,s,hp.peel hu hv,?_⟩
          change 4 ≤ offCount d ((x+y+1)::indices u p)
          rw [off_cons]
          omega

/-- The upper bound on the degree forces at most three exceptions to
one common colour on the two sides together. -/
theorem dominant {c : Word} {d : Nat} {u v : Row} (hd : 0 < d) (hn : 4 ≤ u.length)
    (hl : u.length = v.length) (hu : Inc u) (hv : Inc v)
    (hw : c.length+1 = (indices u v).sum)
    (hmax : ∀ a, Term c u v a → offCount d a ≤ 3) :
    ∃ a, cost d a u v ≤ 3 := by
  apply Classical.byContradiction
  intro h
  have hb : ∀ a, 4 ≤ cost d a u v :=
    fun a => Nat.lt_of_not_ge (fun he => h ⟨a,he⟩)
  obtain ⟨p,s,hp,h4⟩ := four_or_more hd hu hv hl hn hb
  have := hmax _ (hp.term (by omega) hl hw)
  omega

/-- The implication needed in Proposition 5.2. The same proof works for
every positive modulus, without the divisibility assumption on N. -/
theorem degree_step (c : Word) (u v : Row) (d : Nat) (hd : 3 ≤ d)
    (_hw : d ∣ c.length+1) (hn : 4 ≤ u.length) (hl : u.length = v.length)
    (hu : u.Pairwise (· < ·)) (hv : v.Pairwise (· < ·))
    (hw : c.length+1 = (indices u v).sum)
    (hmax : ∀ a, Term c u v a → offCount d a ≤ 3)
    (ht : ∃ a, Term c u v a ∧ offCount d a = 3) :
    CommonResidues c u v d ∧ ∃ a, Term c u v a ∧ 3 ≤ largeOffCount d a := by
  have hd' : 0 < d := by omega
  obtain ⟨a,ha⟩ := dominant hd' hn hl hu hv hw hmax
  obtain ⟨l,ht,ho⟩ := ht
  have hle := term_bound hd' a hl ht
  have hc : cost d a u v = 3 := by omega
  obtain ⟨p,s,hp,_,hbig⟩ := saturated (a:=a) hd' hu hv hl (by omega)
  exact ⟨common_residues hd' hl hc,_,hp.term (by omega) hl hw,
    by rw [hbig (by omega),hc];omega⟩

end Tom41.Degree
