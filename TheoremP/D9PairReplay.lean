module

public import TheoremP.D9Extras
public import TheoremP.D9Agree

@[expose] public section

/-!
# `PairDecodable` as an induction over the log's stages (the replay skeleton)

HELD (H10). Second Lean seat, P vs NP team (account 3), 23 Dec 2026. Trust: F once built.

Lead's rulings (01:07 UTC): marks ride on tag-0 positions, so the replay uses 4 of the 5 metadata
bits; per-event data is laid out chronologically; `sat` is the text's rule (`SatFactor`, first-ness form, l.108: the first augmented-free vertex of the
full-board saturated set by original degree; a named hypothesis, which the numerical seat checks); the end of
the path comes from `jlen` and the last-in-stage bit, with no stopping field.

**The replay.** The decoder carries a state `d : D` and runs one stage at a time with
`stepD o s d`, for `nstD o` stages. Its outputs are read off the final state:

* `tImgOf d`: the full-board image of `T`;
* `cmtOf d`: the images of the new commitments;
* `cenOf d`: the full-board images of the slot centers.

**The invariant** is a truth sequence `tr y s`: the decoder's state after `s` stages of `y`'s
witness log ("the prefix of T and the extras are decoded"). `pairDecodable_of_replay` needs:

* `hinit`: `tr y 0 = init`;
* `hstep` (**the stage lemma**): `stepD (enc y) s (tr y s) = tr y (s+1)` for `s < nst y`;
* `hn`: `nstD (enc y) = nst y` (from `jlen` and the last-in-stage bits);
* `hfin`: at `s = nst y` the outputs are `T.map ρ.edge`, `(newCommits).map ρ.edge` and
  `centers.map ρ.vertex`.

It concludes `PairDecodable` for `EncData.ofRestriction` on `goodΩ`. With `edgeBaseF_of_pair`
and `hinj_of_splitF`, this gives `hinj`. Open: `hstep`, which splits into the sat block
(`SatFactor`), `stage_identified_net`, commits (`commitField`), stars (`centerField`,
`partnerField`, `markIdx`) and residual answers (`resField`).
-/

noncomputable section
namespace TheoremP.Mobius.Deferred
open Finset Classical Matching TheoremP.Mobius.Stage

variable {W : Type}

/-- The extras from a commitment set and center images. -/
def extrasSet {M N : ℕ} (ρ' cmt : Finset (E M N)) (cen : List (Vtx M N)) : Finset (E M N) :=
  cmt ∪ ρ'.filter fun e => ∃ v ∈ cen, At v e

/-- `ρ′ \ extrasSet … = ρ.fixed` when the commitments and centers are the true images. -/
theorem extrasSet_correct {M N a' c' : ℕ}
    (centers : Restriction M N a' c' → Finset (E a' c') → List (Vtx a' c'))
    (word : Input (Restriction M N a' c') a' c' (Vtx a' c') → W)
    (S : TreeSide (Restriction M N a' c') a' c' (Vtx a' c'))
    (y : Input (Restriction M N a' c') a' c' (Vtx a' c')) :
    (enc (EncData.ofRestriction centers word) S y).1 \
      extrasSet (enc (EncData.ofRestriction centers word) S y).1
        ((newCommits S y).map y.1.1.edge).toFinset ((centers y.1.1 y.1.2).map y.1.1.vertex) =
      y.1.1.fixed := by
  set Dt := EncData.ofRestriction centers word
  set r := y.1.1
  unfold extrasSet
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
    · exact disjoint_left.1 (r.disjoint {g}) hf (by simp)
    · exact r.free w e hf hat

/-- Run the stage step `s` times. -/
def runD {O D : Type} (stepD : O → ℕ → D → D) (o : O) (init : D) : ℕ → D
  | 0 => init
  | s + 1 => stepD o s (runD stepD o init s)

lemma runD_eq {O D : Type} (stepD : O → ℕ → D → D) (o : O) (tr : ℕ → D) (N0 : ℕ)
    (h0 : tr 0 = runD stepD o (tr 0) 0)
    (hstep : ∀ s < N0, stepD o s (tr s) = tr (s+1)) :
    ∀ s ≤ N0, runD stepD o (tr 0) s = tr s := by
  intro s
  induction s with
  | zero => intro _; rfl
  | succ s ih =>
    intro hs
    rw [runD, ih (by omega), hstep s (by omega)]

/-- **`PairDecodable` from the stage-by-stage replay.** -/
theorem pairDecodable_of_replay {m n b : ℕ} {hn : n ≤ m}
    {Bad : Finset (Fin (m+b)) × Finset (Fin m) → Prop}
    (centers : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → List (Vtx (n+b) n))
    (word : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → W)
    (S : TreeSide (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n))
    (Z : Set (Σ _ : Restriction (m+b) m (n+b) n, Finset (E (n+b) n)))
    (hZ : ∀ x ∈ Z, x.1 ∈ goodΩ hn Bad)
    {D : Type} (init : D) (stepD : Finset (E (m+b) m) × W → ℕ → D → D)
    (nstD : Finset (E (m+b) m) × W → ℕ)
    (tImgOf cmtOf : D → Finset (E (m+b) m)) (cenOf : D → List (Vtx (m+b) m))
    (tr : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → ℕ → D)
    (nst : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → ℕ)
    (hinit : ∀ y ∈ Inputs S Z, tr y 0 = init)
    (hstep : ∀ y ∈ Inputs S Z, ∀ s < nst y,
      stepD (enc (EncData.ofRestriction centers word) S y) s (tr y s) = tr y (s+1))
    (hnst : ∀ y ∈ Inputs S Z, nstD (enc (EncData.ofRestriction centers word) S y) = nst y)
    (hfinT : ∀ y ∈ Inputs S Z, tImgOf (tr y (nst y)) = y.1.2.map y.1.1.edge)
    (hfinC : ∀ y ∈ Inputs S Z, cmtOf (tr y (nst y)) = ((newCommits S y).map y.1.1.edge).toFinset)
    (hfinV : ∀ y ∈ Inputs S Z, cenOf (tr y (nst y)) = (centers y.1.1 y.1.2).map y.1.1.vertex) :
    PairDecodable (EncData.ofRestriction centers word) S Z := by
  refine ⟨fun o =>
    let d := runD stepD o init (nstD o)
    match canonOf hn (o.1 \ extrasSet o.1 (cmtOf d) (cenOf d)) with
    | none => none
    | some ρ => some ⟨ρ, univ.filter fun e => ρ.edge e ∈ tImgOf d⟩, ?_⟩
  intro y hy
  have hrun : runD stepD (enc (EncData.ofRestriction centers word) S y) init
      (nstD (enc (EncData.ofRestriction centers word) S y)) = tr y (nst y) := by
    rw [hnst y hy, ← hinit y hy]
    exact runD_eq stepD _ (tr y) (nst y) rfl (hstep y hy) _ le_rfl
  simp only [hrun, hfinC y hy, hfinV y hy, hfinT y hy]
  rw [extrasSet_correct centers word S y, canonOf_fixed (hZ _ hy.1)]
  congr 1
  ext e
  simp

/-- **`hinj` from the replay**: `pairDecodable_of_replay` ⇒ `edgeBaseF_of_pair` ⇒ `hinj_of_splitF`. -/
theorem hinj_of_pair {γ : Type} {a c M N : ℕ} [DecidableEq (E M N)] (Dt : EncData γ a c M N W)
    (S : TreeSide γ a c (Vtx a c)) (Z : Set (Σ _ : γ, Finset (E a c))) (hO : S.OrderOK Z)
    (hemb : ∀ ρ, Function.Injective (Dt.emb ρ)) (flen : γ → Finset (E a c) → ℕ)
    (hlen : ∀ y ∈ Inputs S Z, y.2.length = flen y.1.1 y.1.2)
    (hP : PairDecodable Dt S Z) (hF : FictDecodable Dt S Z) :
    Set.InjOn (enc Dt S) (Inputs S Z) :=
  hinj_of_splitF Dt S Z hO hemb flen hlen (edgeBaseF_of_pair Dt S Z hP) hF

/-- **`SatFactor`, first-ness form** (lead's ruling 01:18 UTC, option (ii), MS l.108; the
numerical seat checks it on the toys and redefines `sat` by the text's rule). The decoder computes
the full-board saturated set `satF xs` by **original** degree in the union of the processed
original `C(J)`s (`xs` = the full-board sources of the processed terms), drops the vertices covered
by the augmented matching, and takes the first one left in a fixed order `ord`. `SatFactor` says
that the encoder's `k`-th saturation center is exactly that vertex, with `aug ρ st k` the
augmented matching (on the full board, known to the decoder) just before the `k`-th answer. -/
def SatFactor {m n b : ℕ}
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (satF : List (Term (m+b) m) → Finset (Vtx (m+b) m)) (ord : List (Vtx (m+b) m))
    (aug : Restriction (m+b) m (n+b) n → State (n+b) n → ℕ → Finset (E (m+b) m)) : Prop :=
  ∀ ρ st (xs : List (Term (m+b) m)), st.processed = xs.map (Term.pull ρ) →
    ∀ k (hk : k < (sat ρ st).length),
      ord.find? (fun v => decide (v ∈ satF xs ∧ Free (aug ρ st k) v)) =
        some (ρ.vertex (sat ρ st)[k])

/-- The decoder's saturation center, read without any word data. -/
def satCenter {M N : ℕ} (satF : List (Term M N) → Finset (Vtx M N)) (ord : List (Vtx M N))
    (xs : List (Term M N)) (R : Finset (E M N)) : Option (Vtx M N) :=
  ord.find? fun v => decide (v ∈ satF xs ∧ Free R v)

/-- Under `SatFactor`, `satCenter` returns the `k`-th saturation center's image. -/
theorem satCenter_eq {m n b : ℕ}
    {sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n)}
    {satF : List (Term (m+b) m) → Finset (Vtx (m+b) m)} {ord : List (Vtx (m+b) m)}
    {aug : Restriction (m+b) m (n+b) n → State (n+b) n → ℕ → Finset (E (m+b) m)}
    (hS : SatFactor sat satF ord aug) {ρ : Restriction (m+b) m (n+b) n} {st : State (n+b) n}
    {xs : List (Term (m+b) m)} (hx : st.processed = xs.map (Term.pull ρ)) {k : ℕ}
    (hk : k < (sat ρ st).length) :
    satCenter satF ord xs (aug ρ st k) = some (ρ.vertex (sat ρ st)[k]) :=
  hS ρ st xs hx k hk

end TheoremP.Mobius.Deferred
