import Tom41.JacobiProof
import Tom41.Conjugation
import Tom41.Distinct
import Tom41.Depth

/-!
# Strict row and column bounds for the rank-two case

Local reproof of B3. The highest permitted homogeneous part of
Jacobi–Trudi, after lowering each index by one, is the Schur function
of the shape with its first column removed. For a B-shape this is
a near-hook, so Tom's identity (3.1) detects two distinct highest
terms and one quadratic term.
-/
namespace Tom41.Lengths
open Cut Tableaux Tableaux.HIndep Tableaux.Diagram Families Jacobi Leading Descent



theorem eval_ribbon {α β ν : Row} {ts : Expansion} (ha : Valid α) (hb : Valid β)
    (h : TomNear α β ν) (r : Represents ν ts) (F : Row → Int)
    (hf : ∀ s t : Row, s.Perm t → F s=F t) :
    testRibbon F (word α) - testRibbon F (word β) = evaluate ts F := by
  let xs := terms (word α) 1 ++ terms (word β) (-1) ++ ts.map (fun p => (p.1,-p.2))
  have hp : ∀ p ∈ xs, Composition p.1 := by
    intro p hm
    rcases List.mem_append.mp hm with h₁|h₁
    · rcases List.mem_append.mp h₁ with h₂|h₂ <;>
        obtain ⟨t,_,rfl⟩ := List.mem_map.mp h₂ <;> exact (decode_valid t).2
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h₁
      exact r.pos p hp
  have e (g : Row → Int) :
      evaluate xs g = testRibbon g (word α) - testRibbon g (word β) - evaluate ts g := by
    have ev (u v : Expansion) : evaluate (u ++ v) g = evaluate u g + evaluate v g := by
      simp [evaluate,total]
    have es (w : Word) (s : Int) : evaluate (terms w s) g = s * testRibbon g w := by
      simp only [evaluate,terms,total,List.map_map,Function.comp_def,Int.mul_assoc]
      exact tot_mul _ _ _
    have en : evaluate (ts.map fun p => (p.1,-p.2)) g = -evaluate ts g := by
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
  have t : evaluate xs F = 0 := hMonomial_specialize (s:=Prod.fst)
    (c:=Prod.snd) hp he F hf
  rw [e] at t
  omega

theorem eval_columns (s : Row) (F : Row → Int) :
    evaluate (expansion s) F = total (columns s)
      (fun p => p.1 * F (trim (entries (ends s) p.2))) := by
  simp [evaluate,expansion,total,columns,Function.comp_def]

def pad (s : Row) : Row := s.map Nat.succ ++ [0]

theorem starts_pad (s : Row) : starts (s++[0]) = pad (starts s) := by
  simp [starts,pad,List.range_succ_eq_map,List.map_reverse]

theorem ends_pad (s : Row) : ends (s++[0]) = pad (ends s) := by
  unfold ends
  rw [starts_pad,pad,List.zipWith_append (by simp),List.zipWith_map_right]
  simp [pad,List.map_zipWith,Nat.add_assoc]

theorem inv_pad (s : Row) : inv (pad s)=inv s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change inv (a.succ::pad s) = _
    rw [inv,ih,inv]
    simp [pad,List.filter_map,Function.comp_def]

theorem allow_pad {s t : Row} (hl : s.length=t.length) :
    allowed (pad s) (pad t)=allowed s t ∧
    trim (entries (pad s) (pad t))=trim (entries s t) := by
  unfold allowed pad trim entries
  rw [List.zipWith_append (by simp [hl]),List.zipWith_append (by simp [hl])]
  simp [List.zipWith_map]

theorem pad_force {s t : Row} {x : Nat} (hl : s.length=t.length)
    (ha : allowed (pad s) (t++[x])=true) : x=0 := by
  unfold allowed pad at ha
  rw [List.zipWith_append (by simp [hl])] at ha
  simp at ha;omega


def padCol (p : Int × Row) := (p.1,pad p.2)

theorem cols_nodup (s : Row) : (columns s).Nodup :=
  List.Pairwise.filter _ (signed_unique (starts_nodup s))

theorem col_spec {s t : Row} {a : Int} :
    (a,t) ∈ columns s ↔ (t.Perm (starts s) ∧ a=(-1:Int)^inv t) ∧ allowed (ends s) t=true := by
  rw [columns,List.mem_filter,signed_spec (starts_desc _)]

theorem col_pad (s : Row) :
    (columns (s++[0])).Perm ((columns s).map padCol) := by
  have hd : ((columns s).map padCol).Nodup := by
    apply List.pairwise_map.mpr
    apply (show (columns s).Pairwise (· ≠ ·) from cols_nodup s).imp
    intro p q hn e
    have h : p.1=q.1 ∧ p.2.map Nat.succ=q.2.map Nat.succ := by simpa [padCol,pad] using e
    apply hn
    have t := congrArg (List.map Nat.pred) h.2
    exact Prod.ext h.1 (by simpa [List.map_map,Function.comp_def] using t)
  apply (List.perm_ext_iff_of_nodup (cols_nodup _) hd).mpr
  rintro ⟨a,t⟩
  rw [col_spec,starts_pad,ends_pad,List.mem_map]
  constructor
  · rintro ⟨⟨p,e⟩,ha⟩
    have hl := p.length_eq
    simp [pad] at hl
    rcases List.eq_nil_or_concat t with rfl|⟨u,x,rfl⟩
    · simp at hl
    rw [List.concat_eq_append] at ha p e ⊢
    rw [List.concat_eq_append,List.length_append] at hl
    have hu : (ends s).length=u.length := by rw [ends_length];simp at hl;omega
    have := pad_force hu ha
    subst x
    have hp := (List.perm_append_right_iff [0]).mp p
    have hp' : (u.map Nat.pred).Perm (starts s) := by
      simpa [List.map_map,Function.comp_def] using hp.map Nat.pred
    have hu' : pad (u.map Nat.pred)=u++[0] := by
      unfold pad
      rw [List.map_map]
      have he : u.map (Nat.succ ∘ Nat.pred)=u.map id := by
        apply List.map_congr_left
        intro n hn
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp (hp.subset hn)
        rfl
      rw [he,List.map_id]
    refine ⟨(a,u.map Nat.pred),?_,by simp [padCol,hu']⟩
    rw [col_spec]
    rw [←hu',inv_pad] at e
    rw [←hu'] at ha
    refine ⟨⟨hp',e⟩,?_⟩
    rw [(allow_pad (show (ends s).length=(u.map Nat.pred).length by simp [hu])).1] at ha
    exact ha
  · rintro ⟨⟨b,u⟩,hb,e⟩
    have ep : b=a ∧ pad u=t := by simpa [padCol] using e
    obtain ⟨rfl,rfl⟩ := ep
    obtain ⟨⟨p,rfl⟩,ha⟩ := col_spec.mp hb
    have hl : (ends s).length=u.length := by rw [ends_length,p.length_eq,starts_length]
    rw [inv_pad,(allow_pad hl).1]
    exact ⟨⟨(p.map Nat.succ).append_right _,rfl⟩,ha⟩


theorem total_perm {X : Type} {s t : List X} (p : s.Perm t) (F : X → Int) :
    total s F = total t F := by
  induction p with
  | nil => rfl
  | cons a _ ih => rw [tot_cons,tot_cons,ih]
  | swap a b l => simp only [tot_cons];omega
  | trans _ _ ih ih' => exact ih.trans ih'

theorem eval_pad (s : Row) (F : Row → Int) :
    evaluate (expansion (s++[0])) F = evaluate (expansion s) F := by
  rw [eval_columns,eval_columns,total_perm (col_pad s),ends_pad]
  simp only [total,List.map_map,Function.comp_def,padCol]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨a,t⟩ ht
  obtain ⟨⟨p,_⟩,_⟩ := col_spec.mp ht
  have hl : (ends s).length=t.length := by rw [ends_length,p.length_eq,starts_length]
  rw [(allow_pad hl).2]

theorem eval_pads (s : Row) (n : Nat) (F : Row → Int) :
    evaluate (expansion (s++List.replicate n 0)) F = evaluate (expansion s) F := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ',←List.append_assoc,eval_pad,ih]

def lowered (n : Nat) (F : Row → Int) (s : Row) : Int :=
  if s.length=n then F (down s) else 0

theorem lower_perm {F : Row → Int} (h : ∀ s t : Row, s.Perm t → F s=F t) (n : Nat)
    (s t : Row) (p : s.Perm t) : lowered n F s=lowered n F t := by
  have hp : (down s).Perm (down t) := (p.map Nat.pred).filter _
  simp [lowered,p.length_eq,h _ _ hp]

theorem lower_step {e t : Row} (hl : e.length=t.length) (F : Row → Int) :
    (if allowed (e.map Nat.succ) t then
       lowered e.length F (trim (entries (e.map Nat.succ) t)) else 0) =
      if allowed e t then F (trim (entries e t)) else 0 := by
  induction e generalizing t F with
  | nil =>
    have : t=[] := by simpa using hl.symm
    subst t;rfl
  | cons a e ih =>
    cases t with
    | nil => simp at hl
    | cons b t =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      have hu : (trim (entries (e.map Nat.succ) t)).length≤e.length := by
        exact Nat.le_trans (List.length_filter_le _ _) (by simp [entries,hl])
      by_cases h : b≤a
      · have h₁ : a+1-b=(a-b)+1 := by omega
        let G : Row → Int := fun s => F (trim [a-b] ++ s)
        have H := ih hl G
        simp only [allowed,entries,lowered,trim,down,G,List.zipWith_cons_cons,List.map_cons,
          List.all_cons,Bool.and_eq_true,List.filter_cons,
          List.length_cons] at H ⊢
        simp [h,h₁,show b≤a+1 by omega] at H ⊢
        by_cases he : a-b=0 <;> simp [he] at H ⊢ <;> exact H
      · unfold lowered
        simp only [allowed,entries,trim,List.map_cons,List.zipWith_cons_cons,List.all_cons,
          List.filter_cons,Bool.and_eq_true] at hu ⊢
        simp [h,show a+1-b=0 by omega]
        intros;omega


theorem eval_all (s : Row) (F : Row → Int) :
    evaluate (expansion s) F = total (signed (starts s))
      (fun p => p.1 * (if allowed (ends s) p.2 then F (trim (entries (ends s) p.2)) else 0)) := by
  rw [eval_columns,columns,←tot_ite]
  apply tot_congr
  intro p _
  split <;> simp

theorem eval_lower (s : Row) (F : Row → Int) :
    evaluate (expansion (s.map Nat.succ)) (lowered s.length F) = evaluate (expansion s) F := by
  have eh : starts (s.map Nat.succ)=starts s := by simp [starts]
  have eg : ends (s.map Nat.succ)=(ends s).map Nat.succ := by
    rw [ends,ends,eh,List.zipWith_map_left,List.map_zipWith]
    simp [Nat.succ_add]
  rw [eval_all,eval_all,eh,eg]
  apply tot_congr
  intro p hp
  have hl : (ends s).length=p.2.length := by
    rw [ends_length,(signed_perm hp).length_eq,starts_length]
  have hx := lower_step hl F
  rw [ends_length] at hx
  rw [hx]


theorem b_part {A B C D : Nat} (hp : BParams A B C D) :
    Partition (BShape A B C D) := by
  obtain ⟨hb,ha,hc,hd⟩ := hp
  constructor
  · intro i hi
    simp [BShape,twos,ones,List.mem_replicate] at hi;omega
  · simp [BShape,twos,ones,List.pairwise_append,List.pairwise_replicate,List.mem_replicate]
    grind

theorem small_part {A B C D : Nat} (hp : BParams A B C D) :
    Partition ([A-1,B]++ones C) := by
  obtain ⟨hb,ha,hc,hd⟩ := hp
  constructor
  · intro i hi
    simp [ones,List.mem_replicate] at hi;omega
  · simp [ones,List.pairwise_replicate,List.mem_replicate]
    grind

theorem lower_B {A B C D : Nat} (hp : BParams A B C D) (F : Row → Int) :
    evaluate (expansion (BShape A B C D)) (lowered (D+1) F) =
    evaluate (expansion ([A-1,B]++ones C)) F := by
  obtain ⟨hb,ha,hc,hd⟩ := hp
  let s := [A-1,B]++ones C
  let z := List.replicate (D-C-1) 0
  have e : BShape A B C D=(s++z).map Nat.succ := by
    simp [BShape,s,z,twos,ones,List.map_replicate,show A-1+1=A by omega]
  have hl : (s++z).length=D+1 := by simp [s,z,ones];omega
  have h := eval_lower (s++z) F
  rw [hl,eval_pads] at h
  rwa [e]


def detect (s t : Row) : Int := if t.Perm s then 1 else 0

theorem detect_sym (s u v : Row) (p : u.Perm v) : detect s u=detect s v := by
  have e : u.Perm s ↔ v.Perm s := ⟨p.symm.trans,p.trans⟩
  simp [detect,e]

theorem detect_eval {s t : Row} (ht : Valid t) (h : t.length≤s.length) :
    testRibbon (detect s) (word t)=detect s t := by
  apply Distinct.top _ ht
  intro a ha
  exact ite_eq_right (fun e => by have := e.length_eq;omega)

theorem small_valid {a b : Nat} (ha : 0<a) (hb : 0<b) (C : Nat) :
    Valid (bridge a b C) := by
  refine ⟨by simp [bridge],?_⟩
  intro i hi
  simp [bridge,ones,List.mem_replicate] at hi;omega

theorem small_near {A B C D : Nat} (hp : BParams A B C D) :
    TomNear (bridge B (A-1) C) (bridge (B-1) A C) ([A-1,B]++ones C) := by
  obtain ⟨hb,ha,hc,hd⟩ := hp
  apply tom36 Giambelli.rank_two (small_valid (by omega) (by omega) _).2
    (small_valid (by omega) (by omega) _).2
  exact ⟨A-1,B,C,hb,by omega,rfl,.inl ⟨.inl rfl,.inl
    (by rw [show A-1+1=A by omega];rfl)⟩⟩

theorem lower_equal {A B C D : Nat} {α β : Row} (hp : BParams A B C D)
    (va : Valid α) (vb : Valid β) (hl : α.length=β.length)
    (he : TomNear α β (BShape A B C D)) (hu : α.length≤D+1)
    (F : Row → Int) (hf : ∀ s t : Row, s.Perm t → F s=F t) :
    lowered (D+1) F α - lowered (D+1) F β =
      testRibbon F (word (bridge B (A-1) C)) - testRibbon F (word (bridge (B-1) A C)) := by
  have h := eval_ribbon va vb he (represents _ (b_part hp)) _ (lower_perm hf (D+1))
  have b := hp.1
  have a := hp.2.1
  have h' := eval_ribbon (small_valid (by omega) (by omega) _)
    (small_valid (by omega) (by omega) _) (small_near hp) (represents _ (small_part hp)) F hf
  rw [Distinct.top _ va _ (by intro t ht;simp [lowered,show t.length≠D+1 by omega]),
    Distinct.top _ vb _ (by intro t ht;simp [lowered,show t.length≠D+1 by omega]),
    lower_B hp,←h'] at h
  exact h

theorem bridge_bit {x : Nat} (hx : 0<x) (a b c : Nat) :
    bit (word (bridge a b c)) x=1 ↔ a-1≤x-1 ∧ x-1<a-1+(c+1) := by
  simp [bit,Endpoints.bridge_cuts,Nat.ne_of_gt hx]

theorem quad_distinct {A B C D : Nat} (hp : BParams A B C D) :
    let F := Endpoints.probe (B-1) (A+C) 0
    testRibbon F (word (bridge B (A-1) C)) ≠ testRibbon F (word (bridge (B-1) A C)) := by
  obtain ⟨hb,ha,hc,hd⟩ := hp
  have va := small_valid (by omega : 0<B) (by omega : 0<A-1) C
  have vb := small_valid (by omega : 0<B-1) (by omega : 0<A) C
  have la : (word (bridge B (A-1) C)).length+1=B-1+(A+C) := by
    rw [word_size va]
    simp [bridge,ones,List.sum_replicate_nat];omega
  have lb : (word (bridge (B-1) A C)).length+1=B-1+(A+C) := by
    rw [word_size vb]
    simp [bridge,ones,List.sum_replicate_nat];omega
  have hx : 0<B-1 := by omega
  have hy : 0<A+C := by omega
  have ea := Depth.labelled_pair hx hy (w:=word (bridge B (A-1) C))
  have eb := Depth.labelled_pair hx hy (w:=word (bridge (B-1) A C))
  rw [quadratic_eq hx hy la,bit_reverse _ _ hx (by omega),la,Nat.add_sub_cancel_left] at ea
  rw [quadratic_eq hx hy lb,bit_reverse _ _ hx (by omega),lb,Nat.add_sub_cancel_left] at eb
  have a : bit (word (bridge B (A-1) C)) (B-1)=0 :=
    (bit_bool _ _).resolve_right (mt (bridge_bit hx _ _ _).mp (by omega))
  have b : bit (word (bridge B (A-1) C)) (A+C)=0 :=
    (bit_bool _ _).resolve_right (mt (bridge_bit hy _ _ _).mp (by omega))
  have c : bit (word (bridge (B-1) A C)) (B-1)=1 :=
    (bridge_bit hx _ _ _).mpr (by omega)
  have d : bit (word (bridge (B-1) A C)) (A+C)=0 :=
    (bit_bool _ _).resolve_right (mt (bridge_bit hy _ _ _).mp (by omega))
  rw [a,b] at ea
  rw [c,d] at eb
  rw [Endpoints.testChi] at ea eb
  intro F h
  rcases Endpoints.sign_cases (word (bridge B (A-1) C)) with hs|hs <;>
    rw [hs] at ea <;> simp at ea <;> rw [←h,ea] at eb <;> simp at eb


theorem taller {A B C D : Nat} {α β : Row} (hp : BParams A B C D)
    (va : Valid α) (vb : Valid β) (hl : α.length=β.length)
    (he : TomNear α β (BShape A B C D)) : D+1<α.length := by
  apply Classical.byContradiction
  intro hn
  have hp₀ := hp
  obtain ⟨hb,ha,hc,hd⟩ := hp₀
  let g := bridge B (A-1) C
  let d := bridge (B-1) A C
  have vg : Valid g := small_valid (by omega) (by omega) _
  have vd : Valid d := small_valid (by omega) (by omega) _
  have hg : g.length=C+2 := by simp [g,bridge,ones]
  have hd' : d.length=C+2 := by simp [d,bridge,ones]
  have hne : ¬d.Perm g := by
    intro p
    have h := p.subset (show A ∈ d by simp [d,bridge])
    simp [g,bridge,ones,List.mem_replicate] at h;omega
  have test := lower_equal hp va vb hl he (by omega)
  have e := test _ (detect_sym g)
  have e' := test _ (detect_sym d)
  change _ = testRibbon (detect g) (word g) - testRibbon (detect g) (word d) at e
  change _ = testRibbon (detect d) (word g) - testRibbon (detect d) (word d) at e'
  rw [detect_eval vg (by omega),detect_eval vd (by omega)] at e e'
  simp only [lowered,detect,List.Perm.refl,ite_true,hne,show ¬g.Perm d from
    fun t => hne t.symm,ite_false] at e e'
  have p : (down α).Perm g := by grind
  have q : (down β).Perm d := by grind
  let F := Endpoints.probe (B-1) (A+C) 0
  have ef := test F (Endpoints.probe_perm _ _ _)
  have z (t : Row) (ht : t.length=C+2) : F t=0 := by
    unfold F Endpoints.probe
    apply ite_eq_right
    intro h
    have := h.length_eq
    simp [bridge,ones] at this;omega
  have h₁ := z (down α) (p.length_eq.trans hg)
  have h₂ := z (down β) (q.length_eq.trans hd')
  have nz := quad_distinct hp
  simp only [lowered,h₁,h₂,ite_self,Int.sub_zero] at ef
  exact nz (Int.sub_eq_zero.mp ef.symm)

theorem eval_vanish {s α : Row} (hs : s.length<α.length) :
    evaluate (expansion s) (detect α)=0 := by
  apply tot_zero
  rintro p hp
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
  have hl : (trim (entries (ends s) q.2)).length ≤ s.length := by
    exact Nat.le_trans (List.length_filter_le _ _) (by simp [entries];omega)
  have h : ¬(trim (entries (ends s) q.2)).Perm α := fun p => by have := p.length_eq;omega
  simp [detect,h]

theorem permute {A B C D : Nat} {α β : Row} (hp : BParams A B C D)
    (va : Valid α) (vb : Valid β) (hl : α.length=β.length)
    (he : TomNear α β (BShape A B C D)) : α.Perm β := by
  have ht := taller hp va vb hl he
  have hu : (BShape A B C D).length<α.length := by
    obtain ⟨_,_,_,_⟩ := hp
    simp [BShape,twos,ones];omega
  have e := eval_ribbon va vb he (represents _ (b_part hp)) _ (detect_sym α)
  rw [eval_vanish hu,detect_eval va (by omega),detect_eval vb (by omega)] at e
  have p : β.Perm α := by
    apply Classical.byContradiction;intro h
    simp [detect,h] at e
  exact p.symm


theorem both {A B C D : Nat} {α β : Row} (hp : BParams A B C D)
    (va : Valid α) (vb : Valid β) (hl : α.length=β.length)
    (he : TomNear α β (BShape A B C D)) :
    D+1<α.length ∧ A<(transpose α).length ∧ α.Perm β ∧
      (transpose α).Perm (transpose β) := by
  have h := (omegaB hp va vb).mp he
  rw [conjugate_B hp] at h
  have ex := equal_weights ((near_iff _ _ _).mp he)
  have hlt : (transpose α).length=(transpose β).length := by
    have := transpose_length va
    have := transpose_length vb
    omega
  have h' := taller hp.dual (transpose_valid _) (transpose_valid _) hlt h
  have hb := hp.1
  have ha := hp.2.1
  exact ⟨taller hp va vb hl he,by omega,permute hp va vb hl he,
    permute hp.dual (transpose_valid _) (transpose_valid _) hlt h⟩

theorem ordered {A B C D : Nat} {α β : Row} {w f : Word} (hp : BParams A B C D)
    (ho : Endpoints.Ordered α β (Endpoints.reference A B D C) w f)
    (va : Valid α) (vb : Valid β) (hl : α.length=β.length)
    (he : TomNear α β (BShape A B C D)) :
    w.count true=f.count true ∧ w.count true<B+C+D ∧ D<w.count true ∧
    (decode w).Perm (decode f) ∧ (decode (dual w)).Perm (decode (dual f)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := both hp va vb hl he
  have hsize : α.sum=A+B+C+D := by
    obtain ⟨hb,ha,hc,hd⟩ := hp
    rw [(equal_weights ((near_iff _ _ _).mp he)).1]
    simp [BShape,ones,twos,List.sum_replicate_nat]
    omega
  have ht := transpose_length va
  have ha := word_cuts va
  have hb := word_cuts vb
  rcases ho with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩
  · exact ⟨by omega,by omega,by omega,by rw [decode_word vb,decode_word va];exact h₃.symm,
      h₄.symm⟩
  · exact ⟨by omega,by omega,by omega,by rw [decode_word va,decode_word vb];exact h₃,h₄⟩

/-- B3, directly usable in the mixed-end classification. -/
theorem mixed {A B C D k : Nat} {α β : Row} {w f : Word} (hp : BParams A B C D)
    (m : Depth.Mixed α β A B C D w f k)
    (va : Valid α) (vb : Valid β) (hl : α.length=β.length)
    (he : TomNear α β (BShape A B C D)) :
    w.count true=f.count true ∧ w.count true<B+C+D ∧ D<w.count true ∧
    (decode w).Perm (decode f) ∧ (decode (dual w)).Perm (decode (dual f)) :=
  ordered hp m.order va vb hl he

end Tom41.Lengths
