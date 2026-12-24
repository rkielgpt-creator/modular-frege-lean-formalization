module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto

@[expose] public section

/-!
The reconstruction step of the weighted restriction argument.  Terms have
positive and negative coordinates.  A nonzero coefficient determines a
nonempty block to inspect.  The term is recoverable with an arbitrary subset
of the future discoveries already fixed to one.
-/
noncomputable section
open Finset Classical
namespace TheoremP.Switch
variable {α K : Type} [DecidableEq α] [CommRing K] {l : ℕ}

def coeff (f : Finset α → K) (F U : Finset α) : K :=
  ∑ T ∈ U.powerset, (-1 : K)^(U.card - T.card) * f (F ∪ T)

lemma coeff_insert {e : α} {U F : Finset α} (he : e ∉ U) (f : Finset α → K) :
    coeff f F (insert e U) = coeff f (insert e F) U - coeff f F U := by
  unfold coeff
  rw [sum_powerset_insert he,card_insert_of_notMem he,sub_eq_neg_add,← sum_neg_distrib]
  congr 1
  · apply sum_congr rfl
    intro T hT
    have := card_le_card (mem_powerset.mp hT)
    rw [show U.card+1-T.card=U.card-T.card+1 by omega,pow_succ]
    ring
  · apply sum_congr rfl
    intro T hT
    have ht : e ∉ T := fun h => he (mem_powerset.mp hT h)
    rw [card_insert_of_notMem ht,Nat.add_sub_add_right]
    have eq : F ∪ insert e T = insert e F ∪ T := by ext; simp
    rw [eq]

lemma coeff_const {U F : Finset α} (f : Finset α → K) (hu : U.Nonempty)
    (z : K) (h : ∀ T ⊆ U, f (F ∪ T) = z) : coeff f F U = 0 := by
  obtain ⟨e,he⟩ := hu
  rw [← insert_erase he,coeff_insert (notMem_erase _ _),sub_eq_zero]
  unfold coeff
  apply sum_congr rfl
  intro T hT
  have ht := (mem_powerset.mp hT).trans (erase_subset _ _)
  have eq : insert e F ∪ T = F ∪ insert e T := by ext; simp
  rw [eq, h T ht, h _ (insert_subset he ht)]

lemma split_nonzero {U J F : Finset α} {f : Finset α → K}
    (hd : Disjoint J U) (h : coeff f F (J ∪ U) ≠ 0) :
    ∃ Y ⊆ J, coeff f (F ∪ Y) U ≠ 0 := by
  induction J using Finset.induction_on generalizing F with
  | empty => exact ⟨∅,subset_rfl, by simpa using h⟩
  | @insert e J he ih =>
    obtain ⟨heU,hJU⟩ := disjoint_insert_left.mp hd
    rw [insert_union, coeff_insert (notMem_union.mpr ⟨he,heU⟩)] at h
    by_cases z : coeff f F (J ∪ U) = 0
    · rw [z,sub_zero] at h
      obtain ⟨Y,hy,hc⟩ := ih hJU h
      have eq : F ∪ insert e Y = insert e F ∪ Y := by ext; simp
      exact ⟨insert e Y,insert_subset_insert e hy, by rwa [eq]⟩
    · obtain ⟨Y,hy,hc⟩ := ih hJU z
      exact ⟨Y,hy.trans (subset_insert _ _),hc⟩

structure DNF (α : Type) (l : ℕ) where
  pos : Fin l → Finset α
  neg : Fin l → Finset α

namespace DNF
variable (g : DNF α l) {i : Fin l} {F U : Finset α}

def Sat (i : Fin l) (F : Finset α) : Prop :=
  g.pos i ⊆ F ∧ Disjoint (g.neg i) F

def first (i : Fin l) (F : Finset α) : Prop :=
  g.Sat i F ∧ ∀ a, g.Sat a F → i ≤ a

def value (K : Type) [CommRing K] (F : Finset α) : K :=
  if ∃ i, g.Sat i F then 1 else 0

lemma earliest (hne : coeff (g.value K) F U ≠ 0) (hu : U.Nonempty) :
    ∃ i, (∃ Y ⊆ U, g.Sat i (F ∪ Y)) ∧ ∀ a, (∃ Y ⊆ U, g.Sat a (F ∪ Y)) → i ≤ a := by
  let I := univ.filter (fun i => ∃ Y ⊆ U, g.Sat i (F ∪ Y))
  have hi : I.Nonempty := by
    by_contra h
    apply hne
    apply coeff_const _ hu 0
    intro T ht
    apply ite_eq_right
    rintro ⟨i,hi⟩
    exact h ⟨i,mem_filter.mpr ⟨mem_univ _,T,ht,hi⟩⟩
  exact ⟨I.min' hi,(mem_filter.mp (min'_mem I hi)).2,fun a ha =>
    min'_le I a (mem_filter.mpr ⟨mem_univ _,ha⟩)⟩

/-- The four conclusions record progress, disjoint signs, universal recovery,
and the existence of branch data keeping the derivative nonzero. -/
theorem recover_block (hne : coeff (g.value K) F U ≠ 0) (hu : U.Nonempty) :
    ∃ i, let P := U ∩ g.pos i
         let Q := U ∩ g.neg i
         let J := P ∪ Q
         J.Nonempty ∧ Disjoint P Q ∧
         (∀ R ⊆ U \ J, g.first i (F ∪ P ∪ R)) ∧
         (∃ Y ⊆ J, coeff (g.value K) (F ∪ Y) (U \ J) ≠ 0) := by
  obtain ⟨i,⟨Y,hy,hpos,hneg⟩,hi⟩ := g.earliest hne hu
  let P := U ∩ g.pos i
  let Q := U ∩ g.neg i
  let J := P ∪ Q
  have hP : P ⊆ U := inter_subset_left
  have hJ : J ⊆ U := union_subset hP inter_subset_left
  have hA : g.pos i ⊆ F ∪ P := by
    intro x hx
    rcases mem_union.mp (hpos hx) with h|h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_inter.mpr ⟨hy h,hx⟩)
  have hC : Disjoint (g.neg i) (F ∪ P) := by
    refine disjoint_union_right.mpr ⟨hneg.mono_right subset_union_left,?_⟩
    exact (hneg.mono_right hpos).mono_right inter_subset_right
  have hdis : Disjoint P Q :=
    (hC.mono_right subset_union_right).symm.mono_right inter_subset_right
  have every (R) (hr : R ⊆ U \ J) : g.first i (F ∪ P ∪ R) := by
    have hRU := hr.trans sdiff_subset
    refine ⟨⟨hA.trans subset_union_left,disjoint_union_right.mpr ⟨hC,?_⟩⟩,?_⟩
    · apply Finset.disjoint_left.mpr
      intro x hx
      exact fun h => (mem_sdiff.mp (hr h)).2 (mem_union_right _ (mem_inter.mpr ⟨hRU h,hx⟩))
    · intro a ha
      rw [union_assoc] at ha
      exact hi a ⟨P ∪ R,union_subset hP hRU,ha⟩
  have hj : J.Nonempty := by
    by_contra! h
    have hp : P = ∅ := eq_empty_of_forall_notMem fun x hx =>
      notMem_empty x (h ▸ (show x ∈ J from mem_union_left _ hx))
    apply hne
    apply coeff_const _ hu 1
    intro R hr
    have ht := (every R (by simpa [h] using hr)).1
    rw [hp,union_empty] at ht
    exact ite_eq_left ⟨i,ht⟩
  refine ⟨i,hj,hdis,every,?_⟩
  apply split_nonzero disjoint_sdiff_self_right
  rwa [union_sdiff_of_subset hJ]

end DNF
end TheoremP.Switch
