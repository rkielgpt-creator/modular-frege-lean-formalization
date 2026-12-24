module

public import TheoremP.D9EdgeRead

@[expose] public section

/-!
# The added edges of `ρ′` from the decoded prefix (base step of `EdgeBaseF`)

HELD (H10). Second Lean seat, P vs NP team (account 3), 23 Dec 2026. Trust: F once built.

At the `base` step the decoder has the full-board edge steps of `T` (with tags) and, from the
replay, the full-board images of the slot centers. Then:

* the new commitments are the decoded edges with tag 1 (`take_order_commits`);
* the fictitious edges are the `ρ′` edges at center images (every fictitious edge sits at its
  center, `pairEdge`; no `ρ.fixed` edge does, `Restriction.free`).

`extrasOf cenF o pre` = (tag-1 decoded edges) ∪ (`ρ′` edges at the centers `cenF o pre`).
`extrasOf_correct`: if `cenF` returns the center images, then `ρ′ \ extrasOf … = ρ.fixed`.
This is the condition (3) `hext` of `edgeBaseF_of_readers`, with `canonOf_fixed`.
`edgeBaseF_of_er`: `EdgeBaseF` for `EncData.ofRestriction` on `goodΩ` from the edge reader,
`jlen` and the center replay `cenF` alone.
-/

noncomputable section
namespace TheoremP.Mobius.Deferred
open Finset Classical Matching TheoremP.Mobius.Stage

variable {γ W : Type} {a c M N : ℕ}

/-- The commitment edge of a decoded step (tag 1). -/
def DStepF.commitOf {β : Type} : DStepF γ M N β → Option (E M N)
  | .edge e t => if t.1 = 1 then some e else none
  | _ => none

/-- The decoder's added edges at the base step. -/
def extrasOf {β : Type} (cenF : Finset (E M N) × W → List (DStepF γ M N β) → List (Vtx M N))
    (o : Finset (E M N) × W) (pre : List (DStepF γ M N β)) : Finset (E M N) :=
  (pre.filterMap DStepF.commitOf).toFinset ∪ o.1.filter fun e => ∃ v ∈ cenF o pre, At v e

lemma fm_commitOf (l : List (E a c)) (f : E a c → E M N) (t : E a c → Fin 4 × Bool) :
    (l.map fun e => (DStepF.edge (f e) (t e) : DStepF γ M N (Vtx a c))).filterMap
      DStepF.commitOf = (l.filter fun e => (t e).1 = 1).map f := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases h : (t x).1 = 1
    · simp [List.filterMap_cons, DStepF.commitOf, h, ih, List.filter_cons]
    · simp [List.filterMap_cons, DStepF.commitOf, h, ih, List.filter_cons]

lemma take_order (S : TreeSide γ a c (Vtx a c)) (emb : γ → E a c → E M N)
    (y : Input γ a c (Vtx a c)) :
    (stepListF S emb y).take (S.order y.1.1 y.1.2).length =
      (S.order y.1.1 y.1.2).map (fun e => DStepF.edge (emb y.1.1 e) (S.tag y.1.1 y.1.2 e)) := by
  rw [stepListF, List.append_assoc, List.take_append_of_le_length (by simp)]
  rw [List.take_of_length_le (by simp)]

/-- The decoded tag-1 edges are the images of the new commitments. -/
lemma take_order_commits (S : TreeSide γ a c (Vtx a c)) (emb : γ → E a c → E M N)
    (y : Input γ a c (Vtx a c)) :
    ((stepListF S emb y).take (S.order y.1.1 y.1.2).length).filterMap DStepF.commitOf =
      (newCommits S y).map (emb y.1.1) := by
  rw [take_order, fm_commitOf]; rfl

lemma pairEdge_at {a' c' : ℕ} {v x : Vtx a' c'} {f : E a' c'} (h : pairEdge v x = some f) :
    At v f := by
  rcases v with v | v <;> rcases x with x | x <;> simp [pairEdge] at h <;> subst h <;> simp [At]

/-- **The added edges are identified.** -/
theorem extrasOf_correct {a' c' : ℕ}
    (centers : Restriction M N a' c' → Finset (E a' c') → List (Vtx a' c'))
    (word : Input (Restriction M N a' c') a' c' (Vtx a' c') → W)
    (S : TreeSide (Restriction M N a' c') a' c' (Vtx a' c'))
    (cenF : Finset (E M N) × W → List (DStepF (Restriction M N a' c') M N (Vtx a' c')) →
      List (Vtx M N))
    (y : Input (Restriction M N a' c') a' c' (Vtx a' c'))
    (hcen : cenF (enc (EncData.ofRestriction centers word) S y)
        ((stepListF S (EncData.ofRestriction centers word).emb y).take
          (S.order y.1.1 y.1.2).length) = (centers y.1.1 y.1.2).map y.1.1.vertex) :
    (enc (EncData.ofRestriction centers word) S y).1 \
      extrasOf cenF (enc (EncData.ofRestriction centers word) S y)
        ((stepListF S (EncData.ofRestriction centers word).emb y).take
          (S.order y.1.1 y.1.2).length) = y.1.1.fixed := by
  set Dt := EncData.ofRestriction centers word
  set r := y.1.1
  unfold extrasOf
  rw [hcen, take_order_commits]
  have hρ : (enc Dt S y).1 = r.fixed ∪ ((newCommits S y).map r.edge).toFinset ∪
      ((fictEdges Dt y).map r.edge).toFinset := rfl
  ext e
  simp only [mem_sdiff, mem_union, mem_filter, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨he, hn⟩
    rw [hρ] at he
    simp only [mem_union, List.mem_toFinset, List.mem_map] at he
    rcases he with (hf | ⟨f, hf, rfl⟩) | ⟨f, hf, rfl⟩
    · exact hf
    · exact absurd (Or.inl ⟨f, hf, rfl⟩) hn
    · exfalso
      apply hn
      right
      refine ⟨by rw [hρ]; simp only [mem_union, List.mem_toFinset, List.mem_map]
                 exact Or.inr ⟨f, hf, rfl⟩, ?_⟩
      obtain ⟨p, hp, hpe⟩ := List.mem_filterMap.1 hf
      refine ⟨r.vertex p.1, ⟨p.1, List.of_mem_zip hp |>.1, rfl⟩, ?_⟩
      rw [r.incident]
      exact pairEdge_at hpe
  · intro hf
    refine ⟨by rw [hρ]; exact mem_union_left _ (mem_union_left _ hf), ?_⟩
    rintro (⟨g, -, rfl⟩ | ⟨-, v, ⟨w, -, rfl⟩, hat⟩)
    · exact disjoint_left.1 (r.disjoint {g}) hf (by simp; rfl)
    · exact r.free w e hf hat

/-- **`EdgeBaseF` for `EncData.ofRestriction` on `goodΩ`** from `jlen`, the edge reader and the
center replay. -/
theorem edgeBaseF_of_er {m n b : ℕ} {hn : n ≤ m}
    {Bad : Finset (Fin (m+b)) × Finset (Fin m) → Prop}
    (centers : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → List (Vtx (n+b) n))
    (word : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → W)
    (S : TreeSide (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n))
    (Z : Set (Σ _ : Restriction (m+b) m (n+b) n, Finset (E (n+b) n)))
    (hZ : ∀ x ∈ Z, x.1 ∈ goodΩ hn Bad)
    (jlen : Finset (E (m+b) m) × W → ℕ)
    (er : Finset (E (m+b) m) × W → List (DStepF (Restriction (m+b) m (n+b) n) (m+b) m
      (Vtx (n+b) n)) → Option (DStepF (Restriction (m+b) m (n+b) n) (m+b) m (Vtx (n+b) n)))
    (cenF : Finset (E (m+b) m) × W → List (DStepF (Restriction (m+b) m (n+b) n) (m+b) m
      (Vtx (n+b) n)) → List (Vtx (m+b) m))
    (hj : ∀ y ∈ Inputs S Z,
      jlen (enc (EncData.ofRestriction centers word) S y) = (S.order y.1.1 y.1.2).length)
    (her : ∀ y ∈ Inputs S Z, ∀ i (hi : i < (S.order y.1.1 y.1.2).length),
      er (enc (EncData.ofRestriction centers word) S y)
        ((stepListF S (EncData.ofRestriction centers word).emb y).take i) =
        some ((stepListF S (EncData.ofRestriction centers word).emb y)[i]'(by
          simp [stepListF]; omega)))
    (hcen : ∀ y ∈ Inputs S Z, cenF (enc (EncData.ofRestriction centers word) S y)
        ((stepListF S (EncData.ofRestriction centers word).emb y).take
          (S.order y.1.1 y.1.2).length) = (centers y.1.1 y.1.2).map y.1.1.vertex) :
    EdgeBaseF (EncData.ofRestriction centers word) S Z :=
  edgeBaseF_of_readers _ S Z jlen er (extrasOf cenF) (canonOf hn) hj her
    (fun y hy => extrasOf_correct centers word S cenF y (hcen y hy))
    (fun y hy => canonOf_fixed (hZ _ hy.1))

end TheoremP.Mobius.Deferred

namespace TheoremP.Mobius.Deferred
open Finset Classical Matching TheoremP.Mobius.Stage

variable {γ W : Type} {a c M N : ℕ}

/-- `(ρ, T)` is a function of `enc y` on the inputs. -/
def PairDecodable [DecidableEq (E M N)] (Dt : EncData γ a c M N W)
    (S : TreeSide γ a c (Vtx a c)) (Z : Set (Σ _ : γ, Finset (E a c))) : Prop :=
  ∃ pdec : Finset (E M N) × W → Option (Σ _ : γ, Finset (E a c)),
    ∀ y ∈ Inputs S Z, pdec (enc Dt S y) = some y.1

lemma stepListF_take_nil (S : TreeSide γ a c (Vtx a c)) (emb : γ → E a c → E M N)
    (y : Input γ a c (Vtx a c)) {i : ℕ} (hi : i ≤ (S.order y.1.1 y.1.2).length) :
    (stepListF S emb ⟨y.1, []⟩)[i]'(by simp [stepListF]; omega) =
      (stepListF S emb y)[i]'(by simp [stepListF]; omega) := by
  simp only [stepListF, List.map_nil, List.append_nil]
  exact (List.getElem_append_left (by simp; omega)).symm

/-- **`EdgeBaseF` from decoding the pair.** The edge steps and `base` depend only on `(ρ, T)`, so
a decoder of `(ρ, T)` from `enc y` gives `EdgeBaseF`. (The non-star edges come in the order of
`T.toList`, so a decoder has to know the rest of `T` before it can emit them: the per-step
replay is exactly a decoder of `(ρ, T)`.) -/
theorem edgeBaseF_of_pair [DecidableEq (E M N)] (Dt : EncData γ a c M N W)
    (S : TreeSide γ a c (Vtx a c)) (Z : Set (Σ _ : γ, Finset (E a c)))
    (hP : PairDecodable Dt S Z) : EdgeBaseF Dt S Z := by
  obtain ⟨pdec, hp⟩ := hP
  refine ⟨fun o pre => match pdec o with
    | none => none
    | some x => (stepListF S Dt.emb ⟨x, []⟩)[pre.length]?, ?_⟩
  intro y hy i hi
  have hlen : ((stepListF S Dt.emb y).take i).length = i := by
    rw [List.length_take]; simp [stepListF]; omega
  simp only [hp y hy, hlen]
  rw [List.getElem?_eq_getElem (by simp [stepListF]; omega)]
  exact congrArg some (stepListF_take_nil S Dt.emb y hi)

end TheoremP.Mobius.Deferred
