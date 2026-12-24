module

public import TheoremP.D9WordIdx

@[expose] public section

/-!
# Mismatch 3: `r.extend S` is determined by `ρ′` and decoded full-board edges

HELD (H10). Second Lean seat, P vs NP team (account 3), 23 Dec 2026. Trust: F once built.

The decoder's matchings in `passMFull` are `r.extend S` for restricted sets `S`. The decoder
does not know `r.fixed`, only `ρ′ = r.extend X` (X = all commitments and fictitious edges, as
residual edges) and the full-board images of the edges it has decoded.

* `extend_union`, `extend_sdiff`: the two one-line facts about `extend`.
* `extend_via`: `r.extend S = (ρ′ \ (X \ S).map r.edge) ∪ (S \ X).map r.edge` when
  `ρ′ = r.extend X`.
* `extend_det` (**mismatch 3**): two restrictions `r, r'` with the same `ρ′`, and with the same
  full-board images of `S \ X` and of `X \ S`, give the same `r.extend S`.

**Condition (reported).** This is not a one-line fact in the form "`r.extend D` is determined by
`ρ′ ∪ D`". It also needs the full-board images of the extras **outside** `S`
(`X \ S`): the identified earlier fictitious edges and the commitments not in the dense set.
Those are decoded before the stage, so the decoder has them. With that, the matching is
determined.
-/

noncomputable section
namespace TheoremP.Mobius
open Finset Classical Matching

variable {a b m n : ℕ}

namespace Restriction
variable (r : Restriction a b m n)

lemma extend_union (X D : Finset (E m n)) :
    r.extend (X ∪ D) = r.extend X ∪ D.map r.edge := by
  simp [extend, map_union, union_assoc]

lemma extend_sdiff (X Y : Finset (E m n)) :
    r.extend (X \ Y) = r.extend X \ Y.map r.edge := by
  ext e
  simp only [extend, mem_union, mem_sdiff, mem_map]
  constructor
  · rintro (hf | ⟨f, ⟨hfX, hfY⟩, rfl⟩)
    · refine ⟨Or.inl hf, ?_⟩
      rintro ⟨g, -, rfl⟩
      exact disjoint_left.1 (r.disjoint {g}) hf (by simp)
    · refine ⟨Or.inr ⟨f, hfX, rfl⟩, ?_⟩
      rintro ⟨g, hg, hgf⟩
      exact hfY (r.edge.injective hgf ▸ hg)
  · rintro ⟨hf | ⟨f, hfX, rfl⟩, hn⟩
    · exact Or.inl hf
    · exact Or.inr ⟨f, ⟨hfX, fun hfY => hn ⟨f, hfY, rfl⟩⟩, rfl⟩

/-- The decoder's formula for `r.extend S` from `ρ′ = r.extend X`. -/
theorem extend_via {ρ' : Finset (E a b)} {X : Finset (E m n)} (hρ : ρ' = r.extend X)
    (S : Finset (E m n)) :
    r.extend S = (ρ' \ (X \ S).map r.edge) ∪ (S \ X).map r.edge := by
  have h1 : S = (X \ (X \ S)) ∪ (S \ X) := by
    ext e; by_cases h : e ∈ X <;> by_cases h' : e ∈ S <;> simp [h, h']
  conv_lhs => rw [h1]
  rw [extend_union, extend_sdiff, hρ]

end Restriction

/-- **Mismatch 3.** The dense/diffuse matching `r.extend S` depends only on `ρ′` and on the
full-board images of `S \ X` and `X \ S`, not on the restriction itself. -/
theorem extend_det {r r' : Restriction a b m n} {X X' S S' : Finset (E m n)}
    (hρ : r.extend X = r'.extend X')
    (hin : (S \ X).map r.edge = (S' \ X').map r'.edge)
    (hout : (X \ S).map r.edge = (X' \ S').map r'.edge) :
    r.extend S = r'.extend S' := by
  rw [r.extend_via (X := X) rfl S, r'.extend_via (X := X') rfl S', hρ, hin, hout]

end TheoremP.Mobius
