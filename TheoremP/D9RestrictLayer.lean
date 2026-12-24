module

public import TheoremP.D9Layer
public import TheoremP.CommonWeight

@[expose] public section

/-!
# `hlayer` (iii), the board part: a restricted matching pushed into the full board

For a restriction `r : Restriction (m+b) m (n+b) n` (`Last m n b`) whose fixed matching has
`m − n` edges, and a matching `Y` on the restricted board, `r.fixed ∪ Y.map r.edge` is a
matching of the full board with `m − n + |Y|` edges (`restrict_layer`): `r.edge` sends rows
and columns injectively onto the free ones (`row_free`, `col_free`), so the image is a
matching (`map_edge_matching`) all of whose endpoints are free in `r.fixed`, and the third
seat's `union_layer` counts it.  With `Y` = the commitment/answer edges of `T` and the
fictitious edges (`D9Enc`, second seat), this is clause (iii) of `hlayer`, once `Y` is shown
to be a matching of size `α`.

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Deferred
open Finset Classical Matching Switch.DNF

variable {m n b : ℕ}

lemma map_edge_matching (r : Restriction (m+b) m (n+b) n) {Y : Finset (E (n+b) n)}
    (hY : IsMatching Y) : IsMatching (Y.map r.edge) := by
  intro e he f hf
  obtain ⟨e', he', rfl⟩ := mem_map.mp he
  obtain ⟨f', hf', rfl⟩ := mem_map.mp hf
  simp only [Restriction.edge, Function.Embedding.prodMap, Function.Embedding.coeFn_mk,
    Prod.map_fst, Prod.map_snd, r.row.injective.eq_iff, r.col.injective.eq_iff]
  exact hY e' he' f' hf'

/-- **`hlayer` (iii), board part.** -/
theorem restrict_layer (r : Restriction (m+b) m (n+b) n)
    (hfix : r.fixed ∈ layer (m+b) m (m-n)) {Y : Finset (E (n+b) n)} (hY : IsMatching Y) :
    r.fixed ∪ Y.map r.edge ∈ layer (m+b) m (m - n + Y.card) := by
  have h := union_layer hfix (map_edge_matching r hY) fun y hy => by
    obtain ⟨y', _, rfl⟩ := mem_map.mp hy
    exact ⟨r.row_free y'.1, r.col_free y'.2⟩
  rwa [card_map] at h

/-- **`hfix`**: the fixed matching of a restriction `(m+b) × m → (n+b) × n` has `m − n` edges
(its columns are exactly the ones `r.col` does not enumerate). -/
theorem fixed_layer (r : Restriction (m+b) m (n+b) n) : r.fixed ∈ layer (m+b) m (m-n) := by
  rw [layer, mem_filter]
  refine ⟨mem_univ _, r.valid, ?_⟩
  have himg : r.fixed.image (fun e => e.2) = univ \ univ.map r.col := by
    ext c
    simp only [mem_image, mem_sdiff, mem_univ, mem_map, true_and, not_exists]
    constructor
    · rintro ⟨e, he, rfl⟩ j hj
      exact r.col_free j e he (by rw [hj]; rfl)
    · intro hc
      by_contra hn
      have hfree : Free r.fixed (.inr c) := fun e he hat => hn ⟨e, he, hat⟩
      obtain ⟨j, hj⟩ := r.cols c hfree
      exact hc j hj
  have hinj : Set.InjOn (fun e : E (m+b) m => e.2) ↑r.fixed := by
    intro e he f hf hef
    exact Prod.ext ((r.valid e he f hf).mpr hef) hef
  rw [← card_image_of_injOn hinj, himg, card_univ_diff, card_map, card_univ,
    Fintype.card_fin, Fintype.card_fin]

end TheoremP.Mobius.Deferred
