module

public import TheoremP.SwitchCore
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Basic
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Injectivity of the entire switching transcript. Each block records positive
and negative edges by indices local to the reconstructed term. The chosen
branch is one bit per edge. Labels need only be injective on the admissible
domain, so negative labels can use the original augmented restriction. -/
noncomputable section
open Finset Classical
namespace TheoremP.Switch
variable {α K : Type} [DecidableEq α] [CommRing K] {l : ℕ}

structure Block (α : Type) (l : ℕ) where
  i : Fin l
  P : Finset α
  Q : Finset α
  Y : Finset α

def Block.found (b : Block α l) := b.P ∪ b.Q

def positives : List (Block α l) → Finset α
  | [] => ∅
  | b :: bs => b.P ∪ positives bs

def foundAll : List (Block α l) → Finset α
  | [] => ∅
  | b :: bs => b.found ∪ foundAll bs

lemma positive_subset (xs : List (Block α l)) : positives xs ⊆ foundAll xs := by
  induction xs with
  | nil => exact subset_rfl
  | cons b bs ih => exact union_subset_union subset_union_left ih

namespace DNF
variable {g : DNF α l} {F U : Finset α} {xs : List (Block α l)}

inductive Explains (g : DNF α l) :
    Finset α → Finset α → List (Block α l) → Prop
  | stop {F : Finset α} : Explains g F ∅ []
  | step {F U : Finset α} {b : Block α l} {bs : List (Block α l)}
      (progress : b.found.Nonempty)
      (distinct : Disjoint b.P b.Q)
      (select : b.Y ⊆ b.found)
      (fresh : Disjoint b.found U)
      (hp : b.P ⊆ g.pos b.i)
      (hq : b.Q ⊆ g.neg b.i)
      (locate : ∀ R ⊆ U, g.first b.i (F ∪ b.P ∪ R))
      (tail : Explains g (F ∪ b.Y) U bs) :
      Explains g F (b.found ∪ U) (b :: bs)

/-- A full transcript exists for every nonzero coefficient. -/
theorem trace_of_coeff (hne : coeff (g.value K) F U ≠ 0) :
    ∃ xs, g.Explains F U xs := by
  induction U using Finset.strongInductionOn generalizing F with
  | _ U ih =>
    by_cases hu : U.Nonempty
    · obtain ⟨i,hj,hd,hr,Y,hy,hne'⟩ := g.recover_block hne hu
      let b : Block α l := ⟨i,U ∩ g.pos i,U ∩ g.neg i,Y⟩
      have hsub : b.found ⊆ U := union_subset inter_subset_left inter_subset_left
      have lt : U \ b.found ⊂ U := by
        refine ⟨sdiff_subset,?_⟩
        obtain ⟨x,hx⟩ := hj
        intro h
        exact (mem_sdiff.mp (h (hsub hx))).2 hx
      obtain ⟨bs,hbs⟩ := ih (U \ b.found) lt hne'
      have hex := Explains.step (g:=g) (F:=F) (b:=b) hj hd hy disjoint_sdiff_self_right
        inter_subset_right inter_subset_right hr hbs
      rw [union_sdiff_of_subset hsub] at hex
      exact ⟨_,hex⟩
    · rw [not_nonempty_iff_eq_empty.mp hu]
      exact ⟨[],.stop⟩

lemma Explains.found (h : g.Explains F U xs) : foundAll xs = U := by
  induction h with
  | stop => rfl
  | step _ _ _ _ _ _ _ _ ih => simp only [foundAll,ih]

lemma Explains.cost (h : g.Explains F U xs) :
    (xs.map (fun b => b.P.card + b.Q.card)).sum = U.card ∧
    (xs.map (fun b => b.P.card)).sum = (positives xs).card := by
  induction h with
  | stop => simp [positives]
  | @step F U b bs _ dis _ fresh _ _ _ tail ih =>
    have hd : Disjoint b.P (positives bs) := fresh.mono
      (show b.P ⊆ b.found from subset_union_left)
      ((positive_subset bs).trans_eq tail.found)
    simp only [List.map_cons,List.sum_cons,ih.1,ih.2,positives,
      card_union_of_disjoint hd,card_union_of_disjoint fresh]
    rw [Block.found,card_union_of_disjoint dis]
    exact ⟨rfl,trivial⟩

/-- Edge names are compressed relative to a table of local enumerations. -/
structure Labels (g : DNF α l) where
  pos : Fin l → α → ℕ
  neg : Fin l → α → ℕ
  allow : Fin l → Finset α
  posInj : ∀ i, ∀ x ∈ (g.pos i), ∀ y ∈ (g.pos i), pos i x = pos i y → x = y
  negInj : ∀ i, ∀ x ∈ allow i, ∀ y ∈ allow i, neg i x = neg i y → x = y

def record (a : α → ℕ) (Y P : Finset α) :=
  P.image (fun x => (a x,decide (x ∈ Y)))

def pack (lab : Labels g) (b : Block α l) :=
  (record (lab.pos b.i) b.Y b.P,record (lab.neg b.i) b.Y b.Q)

lemma record_mem {a : α → ℕ} {Y P Y' P' D : Finset α}
    (inj : ∀ x ∈ D, ∀ y ∈ D, a x = a y → x = y)
    (h : record a Y P = record a Y' P') (hp : P ⊆ D) (hp' : P' ⊆ D)
    {x : α} (hx : x ∈ P) : x ∈ P' ∧ (x ∈ Y ↔ x ∈ Y') := by
  have hm : (a x,decide (x ∈ Y)) ∈ record a Y' P' :=
    h ▸ mem_image_of_mem _ hx
  obtain ⟨y,hy,he⟩ := mem_image.mp hm
  obtain ⟨e1,e2⟩ := Prod.mk.inj he
  have heq := inj y (hp' hy) x (hp hx) e1
  subst y
  exact ⟨hy,by simpa [iff_comm] using e2⟩

lemma unique_block {lab : Labels g} {a b : Block α l}
    (hi : a.i = b.i) (he : pack lab a = pack lab b)
    (ap : a.P ⊆ g.pos a.i) (bp : b.P ⊆ g.pos b.i)
    (aq : a.Q ⊆ lab.allow a.i) (bq : b.Q ⊆ lab.allow b.i)
    (ay : a.Y ⊆ a.found) (by' : b.Y ⊆ b.found) : a = b := by
  obtain ⟨i,P,Q,Y⟩ := a
  obtain ⟨j,P',Q',Y'⟩ := b
  change i=j at hi
  subst j
  simp only [pack,Prod.mk.injEq] at he
  have p := fun {x} hx => record_mem (lab.posInj i) he.1 ap bp (x:=x) hx
  have p' := fun {x} hx => record_mem (lab.posInj i) he.1.symm bp ap (x:=x) hx
  have q := fun {x} hx => record_mem (lab.negInj i) he.2 aq bq (x:=x) hx
  have q' := fun {x} hx => record_mem (lab.negInj i) he.2.symm bq aq (x:=x) hx
  have hP : P = P' := by ext x; exact ⟨fun h => (p h).1,fun h => (p' h).1⟩
  have hQ : Q = Q' := by ext x; exact ⟨fun h => (q h).1,fun h => (q' h).1⟩
  have hY : Y = Y' := by
    ext x
    constructor
    · intro h
      rcases mem_union.mp (ay h) with hp|hq
      · exact (p hp).2.mp h
      · exact (q hq).2.mp h
    · intro h
      rcases mem_union.mp (by' h) with hp|hq
      · exact (p' hp).2.mp h
      · exact (q' hq).2.mp h
  rw [hP,hQ,hY]


def Admits (lab : Labels g) (bs : List (Block α l)) :=
  ∀ b ∈ bs, b.Q ⊆ lab.allow b.i

private lemma erase_head {A B C : Finset α} (hd : Disjoint B (A ∪ C)) :
    (A ∪ (B ∪ C)) \ B = A ∪ C := by
  ext x
  rw [mem_sdiff,mem_union,mem_union,mem_union]
  constructor
  · rintro ⟨ha|hb|hc,hn⟩
    · exact Or.inl ha
    · exact (hn hb).elim
    · exact Or.inr hc
  · intro h
    have he : x ∉ B := fun hx => Finset.disjoint_left.mp hd hx (mem_union.mpr h)
    exact ⟨h.imp_right Or.inr,he⟩

/-- Given the initial augmented set and the local indices only, the full
uncompressed sequence of blocks is unique. -/
theorem trace_unique {lab : Labels g} {F' U' : Finset α} {xs' : List (Block α l)}
    (h : g.Explains F U xs) (h' : g.Explains F' U' xs')
    (hd : Disjoint F U) (hd' : Disjoint F' U')
    (ha : Admits lab xs) (ha' : Admits lab xs')
    (aug : F ∪ positives xs = F' ∪ positives xs')
    (key : xs.map (pack lab) = xs'.map (pack lab)) :
    xs = xs' := by
  induction h generalizing F' U' xs' with
  | stop =>
    cases h' with
    | stop => rfl
    | step => simp at key
  | @step F U b bs _ _ hy hf hp _ hc ht ih =>
    cases h' with
    | stop => simp at key
    | @step F' U' b' bs' _ _ hy' hf' hp' _ hc' ht' =>
      obtain ⟨k₁,k₂⟩ := List.cons.inj key
      have tu : positives bs ⊆ U := (positive_subset bs).trans_eq ht.found
      have tu' : positives bs' ⊆ U' := (positive_subset bs').trans_eq ht'.found
      have i₁ := hc _ tu
      have i₂ := hc' _ tu'
      rw [union_assoc] at i₁ i₂
      rw [positives,positives] at aug
      rw [aug] at i₁
      have eqi : b.i = b'.i := le_antisymm (i₁.2 _ i₂.1) (i₂.2 _ i₁.1)
      have eqb := unique_block eqi k₁ hp hp' (ha b (by simp)) (ha' b' (by simp)) hy hy'
      subst b'
      have dis : Disjoint (F ∪ b.Y) U :=
        disjoint_union_left.mpr ⟨hd.mono_right subset_union_right,hf.mono_left hy⟩
      have dis' : Disjoint (F' ∪ b.Y) U' :=
        disjoint_union_left.mpr ⟨hd'.mono_right subset_union_right,hf'.mono_left hy'⟩
      have aux : b.P ⊆ b.found := subset_union_left
      have d1 : Disjoint b.P (F ∪ positives bs) := disjoint_union_right.mpr
        ⟨hd.symm.mono_left (aux.trans subset_union_left), hf.mono aux tu⟩
      have d2 : Disjoint b.P (F' ∪ positives bs') := disjoint_union_right.mpr
        ⟨hd'.symm.mono_left (aux.trans subset_union_left), hf'.mono aux tu'⟩
      have eq := congrArg (fun X => X \ b.P) aug
      rw [erase_head d1,erase_head d2] at eq
      have next : F ∪ b.Y ∪ positives bs = F' ∪ b.Y ∪ positives bs' := by
        rw [union_right_comm,eq,union_right_comm]
      have rest := ih ht' dis dis' (fun a ha' => ha a (List.mem_cons_of_mem _ ha'))
        (fun a hb' => ha' a (List.mem_cons_of_mem _ hb')) next k₂
      rw [rest]

/-- The compressed data determine the original restriction and differentiated
set. This also applies to domain labels chosen from the initial augmented set. -/
theorem recover_pair {lab : Labels g} {F' U' : Finset α} {xs' : List (Block α l)}
    (h : g.Explains F U xs) (h' : g.Explains F' U' xs')
    (hd : Disjoint F U) (hd' : Disjoint F' U')
    (ha : Admits lab xs) (ha' : Admits lab xs')
    (aug : F ∪ positives xs = F' ∪ positives xs')
    (key : xs.map (pack lab) = xs'.map (pack lab)) :
    F = F' ∧ U = U' := by
  have e := trace_unique h h' hd hd' ha ha' aug key
  subst xs'
  have hU := h.found.symm.trans h'.found
  subst U'
  have hp := (positive_subset xs).trans_eq h.found
  have heq := congrArg (fun X => X \ positives xs) aug
  rw [union_sdiff_cancel_right (hd.mono_right hp),
      union_sdiff_cancel_right (hd'.mono_right hp)] at heq
  exact ⟨heq,rfl⟩

end DNF
end TheoremP.Switch
