import Tom41.PrefixBefore
import Tom41.First

/-! # The depth K−1 branch gives Family 5, with the positive sign -/
namespace Tom41.Prefix
open Cut Depth Endpoints

variable {w f s t U V : Word} {A B C D k : Nat} {α β : List Nat}

theorem fifth_words (ha : 0 < A) (va : Valid α) (vb : Valid β)
    (o : Ordered α β (reference A 3 2 1) w f)
    (ew : w=three 1 1 2 (A-1) 1 1) (ef : f=three 1 (A-1) 1 1 2 1) :
    Matches α β [2,A,1,2,1] [2,1,2,A,1] := by
  rcases o with ⟨he,_,hf⟩|⟨_,hw,hf⟩
  · rw [←hf,ef] at he
    simp [sign,reference,three,O,Z,List.count_replicate] at he
  · refine ⟨Or.inr ?_,Or.inr ?_⟩
    · apply word_injective va
        (valid_reverse (by simp [Valid,ha] : Valid [2,A,1,2,1]))
      rw [←hw,ew]
      simp [three,O,Z,word,List.append_assoc,List.replicate_succ]
    · apply word_injective vb
        (valid_reverse (by simp [Valid,ha] : Valid [2,1,2,A,1]))
      rw [←hf,ef]
      simp [three,O,Z,word,List.append_assoc,List.replicate_succ]

theorem before_rows (hp : BParams A B C D) (m : Depth.Mixed α β A B C D w f k)
    (va : Valid α) (vb : Valid β)
    (hw : w.count true=f.count true) (hi : w.count true < B+C+D)
    (hj : D < w.count true) (hr : (decode w).Perm (decode f))
    (hB : 3≤B) (ew : w=Mixed.preL C (B-2) ++ true::true::s)
    (ef : f=Mixed.preL C (B-2) ++ false::false::t)
    (eu : w.reverse=Mixed.preR C (B-2) ++ false::false::U)
    (ev : f.reverse=Mixed.preR C (B-2) ++ true::false::V) : BRows α β A B C D := by
  have e : Early w f (true::true::s) (false::false::t) (false::false::U) (true::false::V)
      (B-2) C := ⟨ew,ef,eu,ev,first_two _ _,first_two _ _,first_two _ _,rfl,by omega,hp.2.2.1⟩
  have h : Mixed.Frame w f A B C D := ⟨hp,m.comparison,m.leftEnds,m.rightEnds,m.p_eq,m.p_pos⟩
  obtain ⟨rfl,rfl,rfl,hh,hf⟩ := e.words h hw hi hj (by omega) hr
  exact .inr (.inr (.inr (.inr (.inl ⟨rfl,rfl,rfl,fifth_words (by have := hp.2.1;omega) va vb m.order hh hf⟩))))

end Tom41.Prefix
