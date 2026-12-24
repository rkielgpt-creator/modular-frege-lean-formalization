module

public import TheoremP.D9StepsFict
public import TheoremP.MobiusRestriction
public import TheoremP.D9Words

@[expose] public section

/-!
# The concrete encoder `enc` of `DecoderCode` (definitions)

HELD (H10). Second Lean seat, P vs NP team (account 3), 22 Dec 2026. Trust: definitions.

`enc y = (ρ′, word)` for an input `y = ((ρ, T), l)` (`Input`, `D9Steps`):

* `ρ′ = embρ ρ ∪ emb(new commitments of T) ∪ emb(fictitious edges)`. The new commitments are
  the edges of `T` with tag `1` (`D9Words`). The fictitious edges are `pairEdge ws[i] l[i]` for
  the centers `ws` of the pair's slots (`centersAux` of the path's log), in the same order as
  the choices `l`.
* `word` is the word of `D9Words`, a parameter here.

The board maps (`embρ : γ → Finset (E M N)` and `emb : E a c → E M N`, with
`E M N = E (m+b) m` in `DecoderCode`) and the centers are parameters (`EncData`). The centers
come from the tree path, not from `stepList`, because a `fict` step carries only its label.
That is why `enc` is defined per input and is not a path-free `out ∘ stepList`.
-/

namespace TheoremP.Mobius.Deferred
open Finset Matching

variable {γ W : Type} {a c M N : ℕ}

/-- The parameters of the encoder. -/
structure EncData (γ : Type) (a c M N : ℕ) (W : Type) where
  /-- `ρ` on the board of `ρ′` -/
  embρ : γ → Finset (E M N)
  /-- edges of `T`'s board on the board of `ρ′` (depends on `ρ`: `ρ.edge`) -/
  emb : γ → E a c → E M N
  /-- the centers of the pair's slots, in the decoder's order (`centersAux` of the path) -/
  centers : γ → Finset (E a c) → List (Vtx a c)
  /-- the word of the pair and choices (`D9Words`) -/
  word : Input γ a c (Vtx a c) → W

/-- The new commitments of `T`: its edges with tag `1`. -/
def newCommits (S : TreeSide γ a c (Vtx a c)) (y : Input γ a c (Vtx a c)) : List (E a c) :=
  (S.order y.1.1 y.1.2).filter fun e => (S.tag y.1.1 y.1.2 e).1 = 1

/-- The fictitious edges: `pairEdge ws[i] l[i]`. -/
def fictEdges (Dt : EncData γ a c M N W) (y : Input γ a c (Vtx a c)) : List (E a c) :=
  ((Dt.centers y.1.1 y.1.2).zip y.2).filterMap fun p => pairEdge p.1 p.2

/-- **`ρ′`.** -/
def rhoPrime [DecidableEq (E M N)] (Dt : EncData γ a c M N W) (S : TreeSide γ a c (Vtx a c))
    (y : Input γ a c (Vtx a c)) : Finset (E M N) :=
  Dt.embρ y.1.1 ∪ ((newCommits S y).map (Dt.emb y.1.1)).toFinset ∪
    ((fictEdges Dt y).map (Dt.emb y.1.1)).toFinset

/-- **The encoder**, `enc y = (ρ′, word)`, in the shape of `DecoderCode.enc`. -/
def enc [DecidableEq (E M N)] (Dt : EncData γ a c M N W) (S : TreeSide γ a c (Vtx a c))
    (y : Input γ a c (Vtx a c)) : Finset (E M N) × W :=
  (rhoPrime Dt S y, Dt.word y)

/-- **The constants seat's maps** (`MobiusRestriction`): `γ = Restriction M N a c` (`Last m n b`
in `DecoderCode`), `ρ ↦ ρ.fixed`, edges by `ρ.edge`. Then
`rhoPrime y = ρ.fixed ∪ (newCommits).map ρ.edge ∪ (fictEdges).map ρ.edge`, which is
`ρ.extend` of the new commitments and fictitious edges. -/
def EncData.ofRestriction
    (centers : Restriction M N a c → Finset (E a c) → List (Vtx a c))
    (word : Input (Restriction M N a c) a c (Vtx a c) → W) :
    EncData (Restriction M N a c) a c M N W :=
  ⟨fun r => r.fixed, fun r e => r.edge e, centers, word⟩

/-! ## The word of `D9Words`, from the tags and seed bits -/

section Word
open Classical

/-- Counting over `Fin |l|` is counting in the list. -/
lemma card_filter_getElem {α : Type} (p : α → Prop) [DecidablePred p] :
    ∀ l : List α, (univ.filter fun i : Fin l.length => p l[i]).card = l.countP p
  | [] => by simp
  | x :: l => by
    have ih := card_filter_getElem p l
    rw [card_filter] at ih ⊢
    erw [Fin.sum_univ_succ]
    have h2 : ∀ i : Fin l.length, (x :: l)[(i.succ : Fin (x :: l).length)] = l[i] := fun i => rfl
    have h0 : (x :: l)[(0 : Fin (x :: l).length)] = x := rfl
    simp only [h2, h0]
    rw [ih, List.countP_cons]
    by_cases hx : p x <;> simp [hx]; omega

/-- The parts of the word not read off the tags: the 5 metadata bits per edge, and the
indices of exceptional and residual edges. -/
structure WordParams (γ : Type) (a c j N₂ L : ℕ) where
  bits : Input γ a c (Vtx a c) → E a c → Fin 32
  ex : Input γ a c (Vtx a c) → Fin j → Fin N₂
  res : Input γ a c (Vtx a c) → Fin j → Fin L

/-- The tag at position `i` of `T`'s order. -/
def tagAt (S : TreeSide γ a c (Vtx a c)) (y : Input γ a c (Vtx a c)) {j : ℕ} (i : Fin j) :
    Fin 4 :=
  match (S.order y.1.1 y.1.2)[i.1]? with
  | some e => (S.tag y.1.1 y.1.2 e).1
  | none => 0

/-- **The word** of an input: its tag pattern, per-edge metadata with the seed bit, and the
indices. -/
def mkWord {j N₂ L : ℕ} (S : TreeSide γ a c (Vtx a c)) (Wp : WordParams γ a c j N₂ L)
    (y : Input γ a c (Vtx a c)) : Word j N₂ L :=
  ⟨tagAt S y, fun i => match (S.order y.1.1 y.1.2)[i.1]? with
      | some e => (Wp.bits y e, (S.tag y.1.1 y.1.2 e).2)
      | none => (0, false),
    fun i => Wp.ex y i.1, fun i => Wp.res y i.1⟩

/-- The edges of `T` with tag `t`. -/
def withTag (S : TreeSide γ a c (Vtx a c)) (y : Input γ a c (Vtx a c)) (t : Fin 4) :
    List (E a c) :=
  (S.order y.1.1 y.1.2).filter fun e => (S.tag y.1.1 y.1.2 e).1 = t

lemma tagCount_tagAt (S : TreeSide γ a c (Vtx a c)) (y : Input γ a c (Vtx a c)) {j : ℕ}
    (hj : (S.order y.1.1 y.1.2).length = j) (t : Fin 4) :
    tagCount (tagAt S y (j := j)) t = (withTag S y t).length := by
  subst hj
  unfold tagCount withTag
  rw [← List.countP_eq_length_filter]
  have := card_filter_getElem (fun e => (S.tag y.1.1 y.1.2 e).1 = t) (S.order y.1.1 y.1.2)
  rw [← this]
  congr 1
  apply Finset.filter_congr
  intro i _
  simp [tagAt, List.getElem?_eq_getElem i.2]

/-- **Counting spec, `wordA`**: the fictitious count of the word is the number of tag-0 edges. -/
theorem wordA_mkWord {j N₂ L : ℕ} (S : TreeSide γ a c (Vtx a c)) (Wp : WordParams γ a c j N₂ L)
    (y : Input γ a c (Vtx a c)) (hj : (S.order y.1.1 y.1.2).length = j) :
    wordA (mkWord S Wp y) = (withTag S y 0).length :=
  show tagCount (tagAt S y) 0 = _ from tagCount_tagAt S y hj 0

/-- **Counting spec, `wordα`**: tag-0 edges plus new commitments (tag 1). -/
theorem wordα_mkWord {j N₂ L : ℕ} (S : TreeSide γ a c (Vtx a c)) (Wp : WordParams γ a c j N₂ L)
    (y : Input γ a c (Vtx a c)) (hj : (S.order y.1.1 y.1.2).length = j) :
    wordα (mkWord S Wp y) = (withTag S y 0).length + (newCommits S y).length := by
  show tagCount (tagAt S y) 0 + tagCount (tagAt S y) 1 = _
  rw [tagCount_tagAt S y hj 0, tagCount_tagAt S y hj 1]
  rfl

/-- **The constants seat's `hA` and `hα`**, from the tree-side facts: one slot per tag-0 edge and
one fictitious edge per tag-0 edge. -/
theorem counting_spec {j N₂ L : ℕ} (Dt : EncData γ a c M N W) (S : TreeSide γ a c (Vtx a c))
    (Wp : WordParams γ a c j N₂ L) (y : Input γ a c (Vtx a c))
    (hj : (S.order y.1.1 y.1.2).length = j) (slots : ℕ)
    (hslots : slots = (withTag S y 0).length)
    (hfict : (fictEdges Dt y).length = (withTag S y 0).length) :
    slots = wordA (mkWord S Wp y) ∧
      (fictEdges Dt y).length + (newCommits S y).length = wordα (mkWord S Wp y) := by
  rw [wordA_mkWord S Wp y hj, wordα_mkWord S Wp y hj, hfict]
  exact ⟨hslots, rfl⟩

end Word

/-! ## The extended word (lead's ruling, PR 892): star partners and center/commit indices

The `D9Words` alphabet has no field for a star answer's actual partner (MixedSwitching
l. 106), nor for the O(t) center/commit index (l. 120), so `enc` collides on toy instances.
`WordX` adds a `Fin N₂` partner index on tag-0 positions, and a `Fin Q` center/commit index on
tag-0 and tag-1 positions. `D9Words` is unchanged: `WordX.toWord` forgets the new fields, and
the counting spec carries over through it. -/

section WordX
open Classical

/-- The extended word. -/
abbrev WordX (j N₂ L Q : ℕ) :=
  Σ τ : Fin j → Fin 4, WordData j N₂ L τ × ({i // τ i = 0} → Fin N₂) ×
    ({i // τ i = 0 ∨ τ i = 1} → Fin Q)

/-- Forget the new fields. -/
def WordX.toWord {j N₂ L Q : ℕ} (w : WordX j N₂ L Q) : Word j N₂ L := ⟨w.1, w.2.1⟩

/-- The extended words: those whose `D9Words` part is a word. -/
noncomputable def wordsX (j N₂ L Q : ℕ) : Finset (WordX j N₂ L Q) :=
  univ.filter fun w => w.toWord ∈ words j N₂ L

/-- The extra parameters: the star partner index and the center/commit index per position. -/
structure WordParamsX (γ : Type) (a c j N₂ L Q : ℕ) extends WordParams γ a c j N₂ L where
  partner : Input γ a c (Vtx a c) → Fin j → Fin N₂
  cidx : Input γ a c (Vtx a c) → Fin j → Fin Q

/-- **The extended word** of an input. -/
def mkWordX {j N₂ L Q : ℕ} (S : TreeSide γ a c (Vtx a c)) (Wp : WordParamsX γ a c j N₂ L Q)
    (y : Input γ a c (Vtx a c)) : WordX j N₂ L Q :=
  ⟨tagAt S y, (mkWord S Wp.toWordParams y).2, fun i => Wp.partner y i.1, fun i => Wp.cidx y i.1⟩

lemma mkWordX_toWord {j N₂ L Q : ℕ} (S : TreeSide γ a c (Vtx a c))
    (Wp : WordParamsX γ a c j N₂ L Q) (y : Input γ a c (Vtx a c)) :
    (mkWordX S Wp y).toWord = mkWord S Wp.toWordParams y := rfl

/-- The counting spec for the extended word (`wordA`, `wordα` of its `D9Words` part). -/
theorem counting_specX {j N₂ L Q : ℕ} (Dt : EncData γ a c M N W) (S : TreeSide γ a c (Vtx a c))
    (Wp : WordParamsX γ a c j N₂ L Q) (y : Input γ a c (Vtx a c))
    (hj : (S.order y.1.1 y.1.2).length = j) (slots : ℕ)
    (hslots : slots = (withTag S y 0).length)
    (hfict : (fictEdges Dt y).length = (withTag S y 0).length) :
    slots = wordA (mkWordX S Wp y).toWord ∧
      (fictEdges Dt y).length + (newCommits S y).length = wordα (mkWordX S Wp y).toWord :=
  counting_spec Dt S Wp.toWordParams y hj slots hslots hfict

end WordX

end TheoremP.Mobius.Deferred
