module

public import TheoremP.MobiusRestriction

@[expose] public section

/-!
# From the restricted board to the full board (for the decoder's `ρ′` and layer count)

`Mobius.Restriction.extend M = ρ ∪ ρ.edge(M)` on the full board.  Main has
`Restriction.matching` (it is a matching when `M` is) and `Restriction.disjoint`.  Added here:

* `card_extend`: sizes add, `|ρ ∪ ρ.edge(M)| = |ρ| + |M|`.
* `extend_mono`, `extend_union`, `extend_injective`.
* `free_extend`: a restricted vertex is free in `ρ ∪ ρ.edge(M)` iff it is free in `M`.
* `extend_matching_card`: the two facts the layer count takes, together.

Written by the thread "Finish the formal stronger-exponent theorem" (account 3), 22 Dec 2026.
HELD, H10.
-/
namespace TheoremP.Mobius.Restriction
open Finset Matching Classical

variable {a b m n : ℕ} (r : Restriction a b m n)

/-- **Sizes add.** -/
theorem card_extend (M : Finset (E m n)) : (r.extend M).card = r.fixed.card + M.card := by
  unfold extend
  rw [card_union_of_disjoint (r.disjoint M), card_map]

theorem extend_mono {M M' : Finset (E m n)} (h : M ⊆ M') : r.extend M ⊆ r.extend M' :=
  union_subset_union_right (map_subset_map.mpr h)

theorem extend_union (M M' : Finset (E m n)) :
    r.extend (M ∪ M') = r.extend M ∪ (M'.map r.edge) := by
  unfold extend
  rw [map_union, union_assoc]

theorem extend_injective : Function.Injective r.extend := by
  intro M M' h
  unfold extend at h
  have h1 : (r.fixed ∪ M.map r.edge) \ r.fixed = (r.fixed ∪ M'.map r.edge) \ r.fixed := by
    rw [h]
  rw [union_sdiff_cancel_left (r.disjoint M), union_sdiff_cancel_left (r.disjoint M')] at h1
  exact map_injective r.edge h1

/-- **Freeness transfers.** -/
theorem free_extend (M : Finset (E m n)) (w : Vtx m n) :
    Free (r.extend M) (r.vertex w) ↔ Free M w := by
  unfold extend Free
  constructor
  · intro h e he hat
    exact h (r.edge e) (mem_union_right _ (mem_map_of_mem _ he)) ((r.incident e w).mpr hat)
  · intro h e he
    rcases mem_union.mp he with he | he
    · exact r.free w e he
    · obtain ⟨f, hf, rfl⟩ := mem_map.mp he
      exact fun hat => h f hf ((r.incident f w).mp hat)

/-- **The lifted set is a matching of size `|ρ| + |M|`.** -/
theorem extend_matching_card {M : Finset (E m n)} (hM : IsMatching M) :
    IsMatching (r.extend M) ∧ (r.extend M).card = r.fixed.card + M.card :=
  ⟨r.matching hM, r.card_extend M⟩

end TheoremP.Mobius.Restriction
