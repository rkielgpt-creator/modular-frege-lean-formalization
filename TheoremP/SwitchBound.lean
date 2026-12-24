module

public import TheoremP.SwitchCount
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! A weighted switching lemma for an arbitrary downward-closed family of
feasible edge sets. In the application these are partial matchings. -/
noncomputable section
open Finset Classical
namespace TheoremP.Switch.DNF
variable {α K : Type} [DecidableEq α] [CommRing K] {l j k q r : ℕ}
  {g : DNF α l} {F U : Finset α} {A N : ℝ}

def indexIn (D : Finset α) (e : α) :=
  if h : e ∈ D then (D.equivFin ⟨e,h⟩).val else 0

lemma index_lt {D : Finset α} {x : α} (hx : x ∈ D) : indexIn D x < D.card := by
  rw [indexIn,dite_eq_left hx]
  exact Fin.isLt _

lemma index_unique (D : Finset α) : ∀ x ∈ D, ∀ y ∈ D, indexIn D x = indexIn D y → x=y := by
  intro x hx y hy e
  rw [indexIn,indexIn,dite_eq_left hx,dite_eq_left hy] at e
  exact congrArg Subtype.val (D.equivFin.injective (Fin.ext e))

lemma Explains.residual {xs : List (Block α l)} (h : g.Explains F U xs) :
    ∀ b ∈ xs, b.Q ⊆ g.neg b.i ∧ b.Q ⊆ U ∧ Disjoint b.Q (positives xs) := by
  induction h with
  | stop => simp
  | @step F U b bs _ d _ fresh _ hq _ tail ih =>
    intro a ha
    rw [positives]
    rcases List.mem_cons.mp ha with rfl|ha
    · have hp := (positive_subset bs).trans_eq tail.found
      exact ⟨hq,subset_union_right.trans subset_union_left,
        disjoint_union_right.mpr ⟨d.symm,fresh.mono subset_union_right hp⟩⟩
    · obtain ⟨hn,hu,hd⟩ := ih a ha
      exact ⟨hn,hu.trans subset_union_right,
        disjoint_union_right.mpr ⟨fresh.symm.mono hu subset_union_left,hd⟩⟩

def candidates (g : DNF α l) (ok : Finset α → Prop) (F : Finset α) (i : Fin l) :=
  (g.neg i).filter fun e => e ∉ F ∧ ok (insert e F)

def canonical (g : DNF α l) (ok : Finset α → Prop) (F : Finset α) : Labels g where
  pos i := indexIn (g.pos i)
  neg i := indexIn (candidates g ok F i)
  allow i := candidates g ok F i
  posInj _ := index_unique _
  negInj _ := index_unique _

lemma admissible {xs : List (Block α l)} (h : g.Explains F U xs)
    {ok : Finset α → Prop} (hd : Disjoint F U)
    (feas : ∀ Y ⊆ F ∪ U, ok Y) :
    Admits (canonical g ok (F ∪ positives xs)) xs := by
  intro b hb e he
  obtain ⟨hn,hu,hpos⟩ := h.residual b hb
  refine mem_filter.mpr ⟨hn he,?_,feas _ ?_⟩
  · intro h'
    rcases mem_union.mp h' with hf|hp
    · exact disjoint_left.mp hd hf (hu he)
    · exact disjoint_left.mp hpos he hp
  · exact insert_subset (mem_union_right _ (hu he))
      (union_subset_union subset_rfl ((positive_subset xs).trans_eq h.found))

/-- Pairs need not include every choice. Forbidden-edge counts are required
only for the original restrictions retained in the sum. -/
theorem weighted_switch (g : DNF α l) (ok : Finset α → Prop)
    (down : ∀ {X Y}, X ⊆ Y → ok Y → ok X)
    (pairs : Finset (Finset α × Finset α)) (bins : ℕ → Finset (Finset α))
    (hpair : ∀ x ∈ pairs, Disjoint x.1 x.2 ∧ x.2.card = j ∧ coeff (g.value K) x.1 x.2 ≠ 0)
    (hfeas : ∀ x ∈ pairs, ok (x.1 ∪ x.2))
    (hsize : ∀ x ∈ pairs, x.1.card = r)
    (hpos : ∀ i, (g.pos i).card ≤ k)
    (hneg : ∀ x ∈ pairs, ∀ i, (candidates g ok x.1 i).card ≤ q)
    (hall : ∀ a Z, ok Z → Z.card = r+a → Z ∈ bins a)
    (hc : ∀ a, ((bins a).card : ℝ) ≤ N*A^a) (hn : 0 ≤ N) (ha : 0 ≤ A)
    (hb : 0 < 2*((k:ℝ)*A+q)) : (pairs.card : ℝ) ≤ N*(8*((k:ℝ)*A+q))^j := by
  apply derivative_count g pairs bins (canonical g ok) hpair _ hc hn ha hb
  intro x hx xs h
  have hsub := (positive_subset xs).trans_eq h.found
  have hd := (hpair _ hx).1
  refine ⟨hall _ _ (down (union_subset_union subset_rfl hsub) (hfeas _ hx)) ?_,
    admissible h hd (fun _ hs => down hs (hfeas _ hx)),?_,?_⟩
  · rw [card_union_of_disjoint (hd.mono_right hsub),hsize _ hx]
  · intro i e he
    exact (index_lt he).trans_le (hpos i)
  · intro i e he
    have hsmall : candidates g ok (x.1 ∪ positives xs) i ⊆ candidates g ok x.1 i := by
      intro u hu
      obtain ⟨hn,hnm,ho⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨hn,fun hu => hnm (mem_union_left _ hu),
        down (insert_subset_insert _ subset_union_left) ho⟩
    exact (index_lt he).trans_le ((card_le_card hsmall).trans (hneg x hx i))

end TheoremP.Switch.DNF
