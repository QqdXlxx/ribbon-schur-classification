import Tom41.AlignExterior
import Tom41.Outer

/-!
# The common-zero case of Table 1

The order of the two ribbons is recovered from the parity of the
common number of cuts after all reversals have been accounted for.
-/
namespace Tom41.Align
open Cut Tableaux Endpoints Families

def OrWord (w : Word) (a : Row) := w=word a ∨ w=(word a).reverse

def Order (α β : Row) (u w f : Word) : Prop :=
  (sign (word α)=sign u ∧ OrWord w β ∧ OrWord f α) ∨
  (sign (word α)≠sign u ∧ OrWord w α ∧ OrWord f β)

theorem lift_order {α β : Row} {u w f : Word} (h : Ordered α β u w f) :
    Order α β u w f := by
  rcases h with ⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩
  · exact .inl ⟨e,.inl rfl,.inl rfl⟩
  · exact .inr ⟨e,.inl rfl,.inl rfl⟩

theorem Order.reverse {α β : Row} {u w f w' f' : Word} (h : Order α β u w f)
    (hw : w'=w ∨ w'=w.reverse) (hf : f'=f ∨ f'=f.reverse) :
    Order α β u w' f' := by
  have aux {x y : Word} {a : Row} (e : y=x ∨ y=x.reverse) (t : OrWord x a) :
      OrWord y a := by
    rcases e with rfl|rfl
    · assumption
    · rcases t with rfl|rfl <;> simp [OrWord]
  rcases h with ⟨e,hw',hf'⟩|⟨e,hw',hf'⟩
  · exact .inl ⟨e,aux hw hw',aux hf hf'⟩
  · exact .inr ⟨e,aux hw hw',aux hf hf'⟩

theorem OrWord.decode_eq {w : Word} {a : Row} (h : OrWord w a) (ha : Valid a) :
    decode w=a ∨ decode w=a.reverse := by
  rcases h with rfl|rfl <;> simp [decode_reverse,decode_word ha]

theorem OrWord.count {w : Word} {a : Row} (h : OrWord w a) :
    w.count true=(word a).count true := by
  rcases h with rfl|rfl <;> simp

theorem match_row {w : Word} {a b : Row} (ha : Valid a) (hb : Valid b)
    (h : OrWord w a) (h' : OrWord w b) : a=b ∨ a=b.reverse := by
  rcases h.decode_eq ha with e|e <;> rcases h'.decode_eq hb with t|t
  · exact .inl (e.symm.trans t)
  · exact .inr (e.symm.trans t)
  · exact .inr (by rw [←t,e,List.reverse_reverse])
  · exact .inl (List.reverse_inj.mp (e.symm.trans t))

theorem Order.sides {α β : Row} {u w f : Word} (h : Order α β u w f)
    (ha : Valid α) (hb : Valid β) (hs : Tableaux.Ends.Same α β) (hl : α.length=β.length) :
    Tableaux.Ends.Same (decode w) (decode f) ∧ w.count true=f.count true := by
  have hc : (word α).count true=(word β).count true := by
    have := word_cuts ha
    have := word_cuts hb
    omega
  rcases h with ⟨_,hw,hf⟩|⟨_,hw,hf⟩
  · refine ⟨?_,by rw [hw.count,hf.count,hc]⟩
    rcases hw.decode_eq hb with e|e <;> rcases hf.decode_eq ha with t|t <;>
      simp only [Tableaux.Ends.Same,SamePair,e,t,List.reverse_reverse] at hs ⊢ <;> omega
  · refine ⟨?_,by rw [hw.count,hf.count,hc]⟩
    rcases hw.decode_eq ha with e|e <;> rcases hf.decode_eq hb with t|t <;>
      simp only [Tableaux.Ends.Same,SamePair,e,t,List.reverse_reverse] at hs ⊢ <;> omega

theorem ref_count (A B C D : Nat) :
    (ref A B C D).count true=C+D := by
  simp [ref,reference,List.count_replicate];omega

theorem fourth_valid {A B : Nat} (hb : 2≤B) (ha : B<A) (C D : Nat) :
    Valid (fourthPair A B C D) := by
  refine ⟨by simp [fourthPair],?_⟩
  intro i hi
  simp [fourthPair,secondPair,ones,List.mem_replicate] at hi
  omega

theorem fourth_count {A B C D : Nat} (hp : BParams A B C D) :
    (word (fourthPair A B C D)).count true=C+D+1 := by
  obtain ⟨hb,ha,hc,hd⟩ := hp
  have h := word_cuts (fourth_valid hb ha C D)
  simp only [fourthPair,secondPair,ones,List.length_cons,List.length_append,
    List.length_nil,List.length_replicate] at h
  unfold fourthPair secondPair ones
  omega


theorem Common.rows {α β : Row} {A B C D : Nat} {w f : Word}
    (h : Common w f A B C D)
    (ha : Valid α) (hb : Valid β) (o : Order α β (ref A B C D) w f) :
    BRows α β A B C D := by
  obtain ⟨hB,hA,hC,hD⟩ := h.par
  rcases h.positions with ⟨ew,ef⟩|⟨ew,ef⟩
  · rcases o with ⟨_,hw,hf⟩|⟨e,hw,_⟩
    · refine .inr (.inl ⟨?_,?_⟩)
      · exact match_row ha (shape_valid (by omega : 2≤A) hB C D) hf
          (.inl (ef.trans (shape_word _ _ (by omega) (by omega)).symm))
      · exact match_row hb (shape_valid (by omega : 2≤A) hB D C) hw
          (.inl (ew.trans (shape_word _ _ (by omega) (by omega)).symm))
    · exact (e (by rw [sign,←hw.count,ew];rfl)).elim
  · rcases o with ⟨e,_,hf⟩|⟨_,hw,hf⟩
    · have hcount : (word (fourthPair A B D C)).count true=C+D+1 := by
        have hl := word_cuts (fourth_valid hB hA D C)
        simp only [fourthPair,secondPair,ones,List.length_cons,List.length_append,
          List.length_nil,List.length_replicate] at hl
        unfold fourthPair secondPair ones
        omega
      rw [sign,sign,←hf.count,ef,List.count_reverse,hcount,ref_count,Int.pow_succ] at e
      have hne : (-1:Int)^(C+D)≠0 := Int.pow_ne_zero (by decide)
      omega
    · exact .inr (.inr (.inr (.inl
        ⟨match_row ha (fourth_valid hB hA C D) hw (.inr ew),
         match_row hb (fourth_valid hB hA D C) hf (.inr ef)⟩)))

def ExteriorBound : Prop :=
  ∀ {A B C D : Nat} {w f : Word}, Scene w f A B C D →
    Standard w B D C → Standard f B C D → Tableaux.Ends.Same (decode w) (decode f) →
    w.count true=f.count true →
    ((∀ x, 0<x → x<B → bit w x=bit f x) →
     (∀ x, 0<x → x<A → bit w.reverse x=bit f.reverse x) →
     w.count true≤C+D+1) → w.count true≤C+D+1

theorem standard_rows (bound : ExteriorBound) {α β : Row} {A B C D : Nat} {w f : Word}
    (h : Scene w f A B C D) (sw : Standard w B D C) (sf : Standard f B C D)
    (ha : Valid α) (hb : Valid β) (hs : Tableaux.Ends.Same α β) (hl : α.length=β.length)
    (o : Order α β (ref A B C D) w f) :
    BRows α β A B C D := by
  obtain ⟨he,hc⟩ := o.sides ha hb hs hl
  have hn := bound h sw sf he hc (fun l r => (Common.bound ⟨h,sw,sf,l,r⟩))
  exact (count_common h sw sf he hc hn).rows ha hb o

theorem zero_rows {α β : Row} {A B C D : Nat}
    (hp : BParams A B C D) (ha : Valid α) (hb : Valid β)
    (hs : Tableaux.Ends.Same α β) (hl : α.length=β.length)
    (data : ∃ w f, Ordered α β (ref A B C D) w f ∧
      Comparison w f (ref A B C D) (ref A B D C) ∧
      Oriented w A B D C ∧ Oriented f A B C D) :
    BRows α β A B C D := by
  obtain ⟨_,_,ord,cmp,⟨w,ew,pw⟩,⟨f,ef,pf⟩⟩ := data
  have o := (lift_order ord).reverse ew ef
  have h : Scene w f A B C D := ⟨hp,reverse_compare cmp ew ef,pw.1,pf.1⟩
  obtain ⟨sw,sf|sf⟩ := h.simultaneous pw pf (o.sides ha hb hs hl).1
  · exact standard_rows Outer.bound h sw sf ha hb hs hl o
  · have h' : Scene w f.reverse A B C D :=
      ⟨hp,reverse_compare h.cmp (.inl rfl) (.inr rfl),sw.1,sf.1⟩
    exact standard_rows Outer.bound h' sw sf ha hb hs hl (o.reverse (.inl rfl) (.inr rfl))

end Tom41.Align
