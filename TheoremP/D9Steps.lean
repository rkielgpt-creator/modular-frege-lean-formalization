module

public import TheoremP.D9Inj

@[expose] public section

/-!
# The decoder's step list (for H-inj), definitions

HELD (H10). Second Lean seat, P vs NP team (account 3), 22 Dec 2026. Trust: definitions.

The decoder re-runs the encoder (`MixedSwitching.md`, "Decoder"). For an input
`((ρ, T), choices)` its steps are, in order:

1. one step `edge e t` per edge `e` of `T`, in the decoder's order, with the tag `t : Fin 4` of
   the constants seat's alphabet (`D9Words`: 0 fictitious, 1 new commitment, 2 exceptional,
   3 residual);
2. a step `base ρ` (moved before the fictitious steps, 22 Dec: the centers of the fictitious
   slots are read off the tree path of `(ρ, T)`, so `ρ` is decoded first);
3. one step `fict c` per fictitious choice, where the choice list is an element of the
   fictitious transcripts of the pair. With the constants seat's `D9FictState` this is
   `fictTranscripts ρ (Uprior ρ T) (C ρ T) (todo ρ T)`;

Boards as in `DecoderCode`: `ρ` in an abstract type `γ` (`Ω : Finset γ`), `T` on `E a c`
(`E (n+b) n` there), labels in `β`; the code's inputs are
`Σ _ : (Σ _ : γ, Finset (E a c)), List β` and `inputs_eq` identifies `Inputs` with the set
`↑(X.sigma fict)` of `DecoderCode.hinj` for `fict = fictSet`.

`TreeSide` has the decoder's order on `T`, the tags and `fictSet`, the fictitious-choice set
of a pair over an abstract label type `β`. The decoder's fictitious state is left abstract:
it can be the third seat's per-center `DState β` or the constants seat's `FictState`
(`fictTranscripts`), whichever the seats agree on. Hand-proof note (third seat): each
simultaneous block has its own saturation state, and centers are on either side. `stepList` is the transcript `tr` of `injOn_of_transcript` (`D9Inj`).
-/

namespace TheoremP.Mobius.Deferred
open Finset Matching

variable {γ β : Type} {a c : ℕ}

/-- The tree-side data of a pair `(ρ, T)` that the step list uses: `ρ : γ`, `T` on `E a c`,
fictitious labels in `β`. The decoder's fictitious state (the common per-center `DState β`)
enters only through `fictSet`. -/
structure TreeSide (γ : Type) (a c : ℕ) (β : Type) where
  /-- the edges of `T` in the decoder's order -/
  order : γ → Finset (E a c) → List (E a c)
  /-- the tag of each edge of `T` (`D9Words`) and its seed/tree bit (`D9Union`: `true` for an
  edge of the seed `E′`) -/
  tag : γ → Finset (E a c) → E a c → Fin 4 × Bool
  /-- the fictitious-choice lists of the pair (the transcripts of the decoder's state) -/
  fictSet : γ → Finset (E a c) → Finset (List β)

/-- One step of the decoder. -/
inductive DStep (γ : Type) (a c : ℕ) (β : Type) where
  | edge (e : E a c) (t : Fin 4 × Bool)
  | fict (l : β)
  | base (ρ : γ)

/-- The code's inputs, as in `DecoderCode`. -/
abbrev Input (γ : Type) (a c : ℕ) (β : Type) := Σ _ : (Σ _ : γ, Finset (E a c)), List β

/-- **The step list** of an input `((ρ, T), choices)`. -/
def stepList (S : TreeSide γ a c β) (y : Input γ a c β) : List (DStep γ a c β) :=
  (S.order y.1.1 y.1.2).map (fun e => DStep.edge e (S.tag y.1.1 y.1.2 e)) ++
    [DStep.base y.1.1] ++ y.2.map DStep.fict

/-- The inputs over a set of pairs. -/
def Inputs (S : TreeSide γ a c β) (Z : Set (Σ _ : γ, Finset (E a c))) : Set (Input γ a c β) :=
  {y | y.1 ∈ Z ∧ y.2 ∈ S.fictSet y.1.1 y.1.2}

/-- `Inputs` is the set of `DecoderCode.hinj` with `fict = fictSet`. -/
lemma inputs_eq (S : TreeSide γ a c β) (X : Finset (Σ _ : γ, Finset (E a c))) :
    ((X.sigma fun x => S.fictSet x.1 x.2 : Finset (Input γ a c β)) : Set (Input γ a c β)) =
      Inputs S ↑X := by
  ext y; simp [Inputs]

/-- The order lists exactly the edges of `T`. -/
def TreeSide.OrderOK (S : TreeSide γ a c β) (Z : Set (Σ _ : γ, Finset (E a c))) : Prop :=
  ∀ x ∈ Z, (S.order x.1 x.2).toFinset = x.2

def DStep.edgeOf : DStep γ a c β → Option (E a c)
  | .edge e _ => some e
  | _ => none
/-- The seed edges of a step list. -/
def DStep.seedOf : DStep γ a c β → Option (E a c)
  | .edge e t => if t.2 then some e else none
  | _ => none
def DStep.fictOf : DStep γ a c β → Option β
  | .fict l => some l
  | _ => none
def DStep.baseOf : DStep γ a c β → Option γ
  | .base ρ => some ρ
  | _ => none

lemma stepList_edges (S : TreeSide γ a c β) (y : Input γ a c β) :
    (stepList S y).filterMap DStep.edgeOf = S.order y.1.1 y.1.2 := by
  simp [stepList, List.filterMap_append, List.filterMap_map, DStep.edgeOf, Function.comp_def]

lemma stepList_ficts (S : TreeSide γ a c β) (y : Input γ a c β) :
    (stepList S y).filterMap DStep.fictOf = y.2 := by
  simp [stepList, List.filterMap_append, List.filterMap_map, DStep.fictOf, Function.comp_def,
    List.filterMap_cons]

lemma stepList_base (S : TreeSide γ a c β) (y : Input γ a c β) :
    (stepList S y).filterMap DStep.baseOf = [y.1.1] := by
  simp [stepList, List.filterMap_append, List.filterMap_map, DStep.baseOf, Function.comp_def]

/-- The **discovered** seed edges of a pair (the seed edges that lie in `T`; `⊆ E′`). Latent seed
edges are not in `P`, `T` or `ρ′` and are never decoded: the decoder recovers only `(ρ, T)`. -/
def TreeSide.SeedOK (S : TreeSide γ a c β) (dseed : γ → Finset (E a c) → Finset (E a c))
    (Z : Set (Σ _ : γ, Finset (E a c))) : Prop :=
  ∀ x ∈ Z, ((S.order x.1 x.2).filter fun e => (S.tag x.1 x.2 e).2).toFinset = dseed x.1 x.2

/-- **The bit-true edges are the discovered seed edges**, in order: a function of the step
list's edge steps alone, so later steps may depend on them. They are a subset of `E′`, not
all of it; the decoder never recovers `E′` itself, only `(ρ, T)`. -/
lemma stepList_seed (S : TreeSide γ a c β) (y : Input γ a c β) :
    (stepList S y).filterMap DStep.seedOf =
      (S.order y.1.1 y.1.2).filter fun e => (S.tag y.1.1 y.1.2 e).2 := by
  simp only [stepList, List.filterMap_append, List.filterMap_map]
  have h1 : ∀ l : List β, List.filterMap (DStep.seedOf ∘ (DStep.fict : β → DStep γ a c β)) l = [] := by
    intro l; induction l with
    | nil => rfl
    | cons b l ih => simpa [DStep.seedOf] using ih
  rw [h1]
  simp only [List.filterMap_cons, DStep.seedOf, List.filterMap_nil, List.append_nil]
  generalize S.order y.1.1 y.1.2 = L
  induction L with
  | nil => rfl
  | cons e L ih =>
    rw [List.filterMap_cons, List.filter_cons, ← ih]
    by_cases h : (S.tag y.1.1 y.1.2 e).2 <;> simp [h, DStep.seedOf]

lemma stepList_seed_set (S : TreeSide γ a c β) {dseed : γ → Finset (E a c) → Finset (E a c)}
    {Z : Set (Σ _ : γ, Finset (E a c))} (hS : S.SeedOK dseed Z) {y : Input γ a c β}
    (hy : y ∈ Inputs S Z) :
    ((stepList S y).filterMap DStep.seedOf).toFinset = dseed y.1.1 y.1.2 := by
  rw [stepList_seed]; exact hS _ hy.1

/-- **The step list determines the input.** -/
theorem stepList_injOn (S : TreeSide γ a c β) (Z : Set (Σ _ : γ, Finset (E a c)))
    (hO : S.OrderOK Z) : Set.InjOn (stepList S) (Inputs S Z) := by
  rintro ⟨⟨ρ, T⟩, l⟩ ⟨hZ, -⟩ ⟨⟨ρ', T'⟩, l'⟩ ⟨hZ', -⟩ h
  have hb := congrArg (List.filterMap DStep.baseOf) h
  have he := congrArg (List.filterMap DStep.edgeOf) h
  have hf := congrArg (List.filterMap DStep.fictOf) h
  rw [stepList_base, stepList_base, List.cons.injEq] at hb
  rw [stepList_edges, stepList_edges] at he
  rw [stepList_ficts, stepList_ficts] at hf
  simp only at hb he hf
  obtain rfl := hb.1
  have h1 := hO _ hZ
  have h2 := hO _ hZ'
  simp only at h1 h2
  have hT : T = T' := by rw [← h1, ← h2, he]
  subst hT; subst hf
  rfl

/-- **H-inj from the step decoder**, for the set of `DecoderCode.hinj`. -/
theorem hinj_of_steps {O : Type} (S : TreeSide γ a c β) (X : Finset (Σ _ : γ, Finset (E a c)))
    (hO : S.OrderOK ↑X) (enc : Input γ a c β → O) (out : List (DStep γ a c β) → O)
    (henc : ∀ y ∈ Inputs S ↑X, enc y = out (stepList S y))
    (dec : O → List (DStep γ a c β) → Option (DStep γ a c β))
    (hdec : ∀ y ∈ Inputs S ↑X, ∀ i (h : i < (stepList S y).length),
      dec (out (stepList S y)) ((stepList S y).take i) = some (stepList S y)[i])
    (hend : ∀ y ∈ Inputs S ↑X, dec (out (stepList S y)) (stepList S y) = none) :
    Set.InjOn enc ↑(X.sigma fun x => S.fictSet x.1 x.2) := by
  rw [inputs_eq]
  exact injOn_of_transcript (Inputs S ↑X) enc (stepList S) (stepList_injOn S _ hO) out henc dec
    hdec hend

/-- `hinj_of_steps` with the decoder reading `enc y` directly (no path-free `out`). -/
theorem hinj_of_steps' {O : Type} (S : TreeSide γ a c β) (Z : Set (Σ _ : γ, Finset (E a c)))
    (hO : S.OrderOK Z) (enc : Input γ a c β → O)
    (dec : O → List (DStep γ a c β) → Option (DStep γ a c β))
    (hdec : ∀ y ∈ Inputs S Z, ∀ i (h : i < (stepList S y).length),
      dec (enc y) ((stepList S y).take i) = some (stepList S y)[i])
    (hend : ∀ y ∈ Inputs S Z, dec (enc y) (stepList S y) = none) :
    Set.InjOn enc (Inputs S Z) := by
  intro y hy y' hy' he
  apply stepList_injOn S Z hO hy hy'
  exact prefix_decoder_aux (fun _ => enc y) dec (hdec y hy) (hend y hy)
    (fun i h => by simpa [he] using hdec y' hy' i h) (by simpa [he] using hend y' hy') rfl
    (stepList S y) [] (stepList S y') rfl rfl

end TheoremP.Mobius.Deferred
