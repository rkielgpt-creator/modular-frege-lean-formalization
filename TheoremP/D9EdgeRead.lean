module

public import TheoremP.D9StepsF
public import TheoremP.D9GoodLayer
public import TheoremP.D9ExtendDet

@[expose] public section

/-!
# `EdgeBaseF` from an edge reader and a base reader

HELD (H10). Second Lean seat, P vs NP team (account 3), 23 Dec 2026. Trust: F once built.

The edge-step decoder `edec` of `EdgeBaseF` splits into three parts.

1. **Length**: `jlen o`, read from the word, equals `|order|`.
2. **Edge reader** `er` (the replay): from `ρ′`, the word and the decoded prefix, it returns the
   next full-board edge step. This is where `stage_identified`, the commit, mark, partner,
   center and residual fields (`D9WordIdx`), and `extend_det` are used.
3. **Base reader**: from the decoded edges, the decoder computes the added edges `extras`
   (commitments and fictitious edges, as full-board edges). Then `ρ.fixed = ρ′ \ extras`, and
   `ρ = canon ρ.fixed` on `goodΩ` (`rho_of_fixed`).

* `edgeBaseF_of_readers`: (1) + (2) + (3) ⇒ `EdgeBaseF`.
* `canonOf`, `canonOf_fixed`: the base step's map `ρ.fixed ↦ ρ` on `goodΩ`.
* `rhoPrime_sdiff`: `ρ′ \ (added images) = embρ ρ` when they are disjoint
  (`rhoPrime_sdiff_ofRestriction`: always, for `EncData.ofRestriction`, by `r.disjoint`).
-/

noncomputable section
namespace TheoremP.Mobius.Deferred
open Finset Classical Matching TheoremP.Mobius.Stage

variable {γ W : Type} {a c M N : ℕ}

/-- **`EdgeBaseF` from the readers.** -/
theorem edgeBaseF_of_readers [DecidableEq (E M N)] (Dt : EncData γ a c M N W)
    (S : TreeSide γ a c (Vtx a c)) (Z : Set (Σ _ : γ, Finset (E a c)))
    (jlen : Finset (E M N) × W → ℕ)
    (er : Finset (E M N) × W → List (DStepF γ M N (Vtx a c)) → Option (DStepF γ M N (Vtx a c)))
    (extras : Finset (E M N) × W → List (DStepF γ M N (Vtx a c)) → Finset (E M N))
    (canonOf : Finset (E M N) → Option γ)
    (hj : ∀ y ∈ Inputs S Z, jlen (enc Dt S y) = (S.order y.1.1 y.1.2).length)
    (her : ∀ y ∈ Inputs S Z, ∀ i (hi : i < (S.order y.1.1 y.1.2).length),
      er (enc Dt S y) ((stepListF S Dt.emb y).take i) =
        some ((stepListF S Dt.emb y)[i]'(by simp [stepListF]; omega)))
    (hext : ∀ y ∈ Inputs S Z, (enc Dt S y).1 \
      extras (enc Dt S y) ((stepListF S Dt.emb y).take (S.order y.1.1 y.1.2).length) =
        Dt.embρ y.1.1)
    (hcan : ∀ y ∈ Inputs S Z, canonOf (Dt.embρ y.1.1) = some y.1.1) :
    EdgeBaseF Dt S Z := by
  refine ⟨fun o pre => if pre.length < jlen o then er o pre else
    (canonOf (o.1 \ extras o pre)).map DStepF.base, ?_⟩
  intro y hy i hi
  have hlen : ((stepListF S Dt.emb y).take i).length = i := by
    rw [List.length_take]; simp [stepListF]; omega
  simp only [hlen, hj y hy]
  by_cases hlt : i < (S.order y.1.1 y.1.2).length
  · rw [if_pos hlt]; exact her y hy i hlt
  · have hi' : i = (S.order y.1.1 y.1.2).length := by omega
    subst hi'
    rw [if_neg hlt, hext y hy, hcan y hy]
    simp only [Option.map_some, stepListF]
    congr 1
    rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
    simp

/-- `ρ′` minus the added edges is `embρ ρ`. -/
lemma rhoPrime_sdiff [DecidableEq (E M N)] (Dt : EncData γ a c M N W)
    (S : TreeSide γ a c (Vtx a c)) (y : Input γ a c (Vtx a c))
    (hd : Disjoint (Dt.embρ y.1.1) (((newCommits S y).map (Dt.emb y.1.1)).toFinset ∪
      ((fictEdges Dt y).map (Dt.emb y.1.1)).toFinset)) :
    rhoPrime Dt S y \ (((newCommits S y).map (Dt.emb y.1.1)).toFinset ∪
      ((fictEdges Dt y).map (Dt.emb y.1.1)).toFinset) = Dt.embρ y.1.1 := by
  unfold rhoPrime
  rw [union_assoc, union_sdiff_right]
  exact sdiff_eq_self_of_disjoint hd

/-- For `EncData.ofRestriction` the disjointness always holds (`r.disjoint`). -/
lemma rhoPrime_sdiff_ofRestriction {a' c' : ℕ}
    (centers : Restriction M N a' c' → Finset (E a' c') → List (Vtx a' c'))
    (word : Input (Restriction M N a' c') a' c' (Vtx a' c') → W)
    (S : TreeSide (Restriction M N a' c') a' c' (Vtx a' c'))
    (y : Input (Restriction M N a' c') a' c' (Vtx a' c')) :
    rhoPrime (EncData.ofRestriction centers word) S y \
      (((newCommits S y).map (y.1.1.edge)).toFinset ∪
        ((fictEdges (EncData.ofRestriction centers word) y).map (y.1.1.edge)).toFinset) =
      y.1.1.fixed := by
  apply rhoPrime_sdiff
  show Disjoint y.1.1.fixed _
  rw [disjoint_union_right]
  constructor
  · rw [disjoint_left]
    intro e he h
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
    exact disjoint_left.1 (y.1.1.disjoint {f}) he (by simp; rfl)
  · rw [disjoint_left]
    intro e he h
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
    exact disjoint_left.1 (y.1.1.disjoint {f}) he (by simp; rfl)

end TheoremP.Mobius.Deferred

namespace TheoremP.Mobius.Stage
open Finset Classical Matching Switch.DNF TheoremP.Light

variable {m n b : ℕ}

/-- The base step's map `ρ.fixed ↦ ρ`. -/
def canonOf (hn : n ≤ m) (Mf : Finset (E (m+b) m)) : Option (Restriction (m+b) m (n+b) n) :=
  if h : Mf ∈ layer (m+b) m (m-n) then some (canon hn Mf h) else none

/-- **On `goodΩ` the base step recovers ρ** (`rho_of_fixed`). -/
theorem canonOf_fixed {hn : n ≤ m} {Bad : Finset (Fin (m+b)) × Finset (Fin m) → Prop}
    {ρ : Restriction (m+b) m (n+b) n} (hρ : ρ ∈ goodΩ hn Bad) :
    canonOf hn ρ.fixed = some ρ := by
  unfold canonOf
  rw [dif_pos (mem_goodΩ hρ).1]
  exact congrArg some (rho_of_fixed hρ).symm

end TheoremP.Mobius.Stage
