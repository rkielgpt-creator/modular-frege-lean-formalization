module

public import TheoremP.D9StepsF

@[expose] public section

/-!
# Word indices on the text's indexing (MS l.36–40, 102–106)

HELD (H10). Second Lean seat, P vs NP team (account 3), 23 Dec 2026. Trust: F once built.

**Why.** The numerical seat found an H-inj collision across ρ. Its cause was that `mkWordX`'s
partner and center/commit indices were taken on the **residual board** of ρ, which the decoder
does not know until the `base` step. So the same index named different edges for different ρ,
under the same `ρ′`. The lead's ruling follows the text: every index is taken in a list that
the decoder computes from `ρ′`, the decoded prefix and the full-board family, and each edge is
read off `ρ′`.

This file gives the generic mechanism and the concrete candidate lists.

* `IdxField O P X`: candidate lists `cands : O → P → List X`, with `O` what the decoder sees of
  `enc` (`ρ′`) and `P` its decoded prefix. `IdxField.idx` is the index written into the word, and
  `IdxField.read` is the decoder's lookup.
  - `IdxField.read_idx`: the decoder recovers the true value.
  - `IdxField.idx_sound`: **no collision.** Two inputs with the same `ρ′` and the same decoded
    prefix whose values have the same index have the same value. This holds for different ρ.
* `edgeAt R w`: the unique `R` edge at `w`. `edgeAt_eq`: in a matching it is the edge at `w`.
* Concrete lists (all on the full board, all from `ρ′`, the prefix and the family):
  - **Commit** (`commitCands J = J.H` of the full-board term just identified). The edge is
    `edgeAt ρ′ w`: `commit_read`. The range is `|H(J)|` (`O(k)`).
  - **Mark**: the same list, for the spurious full-board term (range `≤ 819200t` by the family's
    dense-set bound). The marked fictitious edge is `edgeAt ρ′ w`.
  - **Star / exceptional partner** (`freeOpp ρ′ w`: the opposite-side labels free in `ρ′`).
    `freeOpp_mem` is the text's reason (the partner is free in `ρ′`). `card_freeCols` and
    `card_freeRows` give the size bound: at most the side size minus `|ρ′|`.
  - **Star center**: a class index, then an index in the class's population list
    `pop i` (an `IdxField` with `P` holding the class).
  - **Exceptional center**: no index. It comes from the saturation rule, a decoder function.
  - **Residual answers** (`resCands R C`: the `C` edges with both endpoints free in the augmented
    matching `R`). `resCands_mem`.
-/

noncomputable section
namespace TheoremP.Mobius.Deferred
open Finset Classical Matching TheoremP.Mobius.Stage

/-! ## The generic index field -/

/-- An index field: the decoder's candidate list from what it sees (`O`) and its prefix (`P`). -/
structure IdxField (O P X : Type) where
  cands : O → P → List X

/-- Clamp into `Fin N`. -/
def toIdx (N : ℕ) [NeZero N] (k : ℕ) : Fin N := if h : k < N then ⟨k, h⟩ else 0

namespace IdxField
variable {O P X : Type} (F : IdxField O P X)

/-- The index the encoder writes. -/
def idx (N : ℕ) [NeZero N] (o : O) (p : P) (x : X) : Fin N := toIdx N ((F.cands o p).idxOf x)

/-- The decoder's lookup. -/
def read {N : ℕ} (o : O) (p : P) (k : Fin N) : Option X := (F.cands o p)[k.1]?

lemma idx_val {N : ℕ} [NeZero N] {o : O} {p : P} {x : X} (hx : x ∈ F.cands o p)
    (hN : (F.cands o p).length ≤ N) : (F.idx N o p x).1 = (F.cands o p).idxOf x := by
  unfold idx toIdx
  rw [dif_pos ((List.idxOf_lt_length_of_mem hx).trans_le hN)]

/-- **The decoder recovers the value.** -/
theorem read_idx {N : ℕ} [NeZero N] {o : O} {p : P} {x : X} (hx : x ∈ F.cands o p)
    (hN : (F.cands o p).length ≤ N) : F.read o p (F.idx N o p x) = some x := by
  unfold read
  rw [F.idx_val hx hN]
  exact List.getElem?_idxOf hx

/-- **No collision**: the value is determined by `(o, p)` and the index, whatever else differs
between the two inputs (in particular ρ). -/
theorem idx_sound {N : ℕ} [NeZero N] {o : O} {p : P} {x x' : X} (hx : x ∈ F.cands o p)
    (hx' : x' ∈ F.cands o p) (hN : (F.cands o p).length ≤ N)
    (h : F.idx N o p x = F.idx N o p x') : x = x' := by
  have h1 := F.read_idx hx hN
  rw [h, F.read_idx hx' hN] at h1
  exact (Option.some.inj h1).symm

/-- The word field of an input: index of the true value in the decoder's list. -/
def param {In : Type} {j : ℕ} (N : ℕ) [NeZero N] (obs : In → O) (pre : In → Fin j → P)
    (val : In → Fin j → X) : In → Fin j → Fin N :=
  fun y i => F.idx N (obs y) (pre y i) (val y i)

/-- **Cross-input soundness of a word field.** If two inputs have the same observation and
prefix at position `i`, and the same field value there, their true values agree. -/
theorem param_sound {In : Type} {j : ℕ} {N : ℕ} [NeZero N] (obs : In → O)
    (pre : In → Fin j → P) (val : In → Fin j → X) {y y' : In} {i : Fin j}
    (ho : obs y = obs y') (hp : pre y i = pre y' i)
    (hx : val y i ∈ F.cands (obs y) (pre y i)) (hx' : val y' i ∈ F.cands (obs y') (pre y' i))
    (hN : (F.cands (obs y) (pre y i)).length ≤ N)
    (h : F.param N obs pre val y i = F.param N obs pre val y' i) : val y i = val y' i := by
  unfold param at h
  rw [← ho, ← hp] at hx' h
  exact F.idx_sound hx hx' hN h

end IdxField

/-! ## Reading an edge off `ρ′` -/

variable {M N : ℕ}

/-- The unique edge of `R` at `w`. -/
def edgeAt (R : Finset (E M N)) (w : Vtx M N) : Option (E M N) :=
  if h : ∃ e ∈ R, At w e then some h.choose else none

lemma at_unique' {R : Finset (E M N)} (hm : IsMatching R) {w : Vtx M N} {e f : E M N}
    (he : e ∈ R) (hf : f ∈ R) (hew : At w e) (hfw : At w f) : e = f := by
  by_contra hne
  exact not_matching_of_at he hf hew hfw hne hm

/-- In a matching, `edgeAt` returns the edge at `w`. -/
lemma edgeAt_eq {R : Finset (E M N)} (hm : IsMatching R) {w : Vtx M N} {e : E M N}
    (he : e ∈ R) (hw : At w e) : edgeAt R w = some e := by
  have h : ∃ e ∈ R, At w e := ⟨e, he, hw⟩
  unfold edgeAt
  rw [dif_pos h]
  exact congrArg some (at_unique' hm h.choose_spec.1 he h.choose_spec.2 hw)

/-! ## Commit and mark: dense-vertex indices of the full-board term -/

/-- The commit (and mark) candidates: the dense vertices of the full-board term. -/
def commitCands (J : Term M N) : List (Vtx M N) := J.H.toList

/-- The commit field: the decoder sees `ρ′` and the identified full-board term. -/
def commitField : IdxField (Finset (E M N)) (Term M N) (Vtx M N) := ⟨fun _ J => commitCands J⟩

lemma commitCands_length (J : Term M N) : (commitCands J).length = J.H.card := by
  simp [commitCands]

/-- **The commit is read off `ρ′`**: a commit edge `e ∈ ρ′` at a dense vertex `w` of the
identified term is recovered from `w`'s index in `H(J)`. The range is `|H(J)|`. -/
theorem commit_read {ρ' : Finset (E M N)} (hm : IsMatching ρ') (J : Term M N) {w : Vtx M N}
    {e : E M N} (hw : w ∈ J.H) (he : e ∈ ρ') (hat : At w e) {Q : ℕ} [NeZero Q]
    (hQ : J.H.card ≤ Q) :
    ∃ k : Fin Q, commitField.read ρ' J k = some w ∧ edgeAt ρ' w = some e :=
  ⟨commitField.idx Q ρ' J w,
    commitField.read_idx (by simpa [commitField, commitCands] using hw)
      (by simpa [commitField, commitCands_length] using hQ),
    edgeAt_eq hm he hat⟩

/-! ## Partners: opposite-side labels free in `ρ′` -/

/-- The columns free in `R`. -/
def freeCols (R : Finset (E M N)) : Finset (Fin N) := univ.filter fun c => ∀ e ∈ R, e.2 ≠ c
/-- The rows free in `R`. -/
def freeRows (R : Finset (E M N)) : Finset (Fin M) := univ.filter fun v => ∀ e ∈ R, e.1 ≠ v

/-- The partner candidates of a center `w`: the opposite-side labels free in `R`. -/
def freeOpp (R : Finset (E M N)) : Vtx M N → List (Vtx M N)
  | .inl _ => (freeCols R).toList.map Sum.inr
  | .inr _ => (freeRows R).toList.map Sum.inl

/-- The partner field (star answers and exceptional answers). -/
def partnerField : IdxField (Finset (E M N)) (Vtx M N) (Vtx M N) := ⟨freeOpp⟩

/-- The partner of `w` is among the `R`-free opposite labels when it is free in `R`. -/
lemma freeOpp_mem {R : Finset (E M N)} {w b : Vtx M N} {e : E M N}
    (hpe : pairEdge w b = some e) (hfree : Free R b) : b ∈ freeOpp R w := by
  rcases w with v | c <;> rcases b with v' | c' <;> simp [pairEdge] at hpe
  · simp only [freeOpp, List.mem_map, Finset.mem_toList, freeCols, mem_filter, mem_univ,
      true_and, Sum.inr.injEq, exists_eq_right]
    intro f hf hfc
    exact hfree f hf hfc
  · simp only [freeOpp, List.mem_map, Finset.mem_toList, freeRows, mem_filter, mem_univ,
      true_and, Sum.inl.injEq, exists_eq_right]
    intro f hf hfc
    exact hfree f hf hfc

/-- **Size of the free columns**: `|free cols| + |R| ≤ N` for a matching `R`. -/
theorem card_freeCols {R : Finset (E M N)} (hm : IsMatching R) :
    (freeCols R).card + R.card ≤ N := by
  have hinj : Set.InjOn Prod.snd (R : Set (E M N)) := fun e he f hf h =>
    Prod.ext ((hm e he f hf).2 h) h
  have hd : Disjoint (freeCols R) (R.image Prod.snd) := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    obtain ⟨e, he, rfl⟩ := mem_image.1 hc'
    exact (mem_filter.1 hc).2 e he rfl
  have := card_union_of_disjoint hd
  rw [card_image_of_injOn hinj] at this
  rw [← this]
  simpa using card_le_univ (freeCols R ∪ R.image Prod.snd)

/-- **Size of the free rows**: `|free rows| + |R| ≤ M` for a matching `R`. -/
theorem card_freeRows {R : Finset (E M N)} (hm : IsMatching R) :
    (freeRows R).card + R.card ≤ M := by
  have hinj : Set.InjOn Prod.fst (R : Set (E M N)) := fun e he f hf h =>
    Prod.ext h ((hm e he f hf).1 h)
  have hd : Disjoint (freeRows R) (R.image Prod.fst) := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    obtain ⟨e, he, rfl⟩ := mem_image.1 hc'
    exact (mem_filter.1 hc).2 e he rfl
  have := card_union_of_disjoint hd
  rw [card_image_of_injOn hinj] at this
  rw [← this]
  simpa using card_le_univ (freeRows R ∪ R.image Prod.fst)

lemma freeOpp_length_le {R : Finset (E M N)} (hm : IsMatching R) (w : Vtx M N) :
    (freeOpp R w).length + R.card ≤ max M N := by
  rcases w with v | c
  · simp only [freeOpp, List.length_map, Finset.length_toList]
    exact (card_freeCols hm).trans (le_max_right _ _)
  · simp only [freeOpp, List.length_map, Finset.length_toList]
    exact (card_freeRows hm).trans (le_max_left _ _)

/-! ## Star centers: class index, then an index in the class's population -/

/-- The star-center field: the prefix part carries the class index `i`, and the list is the
class's original population, computed by the decoder. -/
def centerField {P : Type} (pop : Finset (E M N) → P → ℕ → List (Vtx M N)) :
    IdxField (Finset (E M N)) (P × ℕ) (Vtx M N) := ⟨fun o p => pop o p.1 p.2⟩

/-! ## Residual answers: free neighbours of `C` in the augmented matching -/

/-- The residual candidates: edges of `C` with both endpoints free in the augmented
matching `R`. -/
def resCands (R C : Finset (E M N)) : List (E M N) :=
  (C.filter fun e => Free R (.inl e.1) ∧ Free R (.inr e.2)).toList

/-- The residual field: `P` carries the stage's `C` (from the identified full-board term). -/
def resField : IdxField (Finset (E M N)) (Finset (E M N)) (E M N) := ⟨resCands⟩

lemma resCands_mem {R C : Finset (E M N)} {e : E M N} (hC : e ∈ C)
    (h1 : Free R (.inl e.1)) (h2 : Free R (.inr e.2)) : e ∈ resCands R C := by
  simp [resCands, hC, h1, h2]

lemma resCands_length (R C : Finset (E M N)) : (resCands R C).length ≤ C.card := by
  simp only [resCands, Finset.length_toList]
  exact card_filter_le _ _

/-! ## The mark field: a dense-vertex index `< Qw` of the spurious term, plus an orientation -/

/-- The center of a marked fictitious edge, from its orientation bit (`true`: the row end). -/
def orientCenter (f : E M N) : Bool → Vtx M N
  | true => .inl f.1
  | false => .inr f.2

/-- The orientation bit of a fictitious edge with center `w`. -/
def orientBit (w : Vtx M N) : Bool := w.isLeft

lemma orientCenter_bit {f : E M N} {w : Vtx M N} (hw : At w f) :
    orientCenter f (orientBit w) = w := by
  rcases w with v | c <;> simp [At] at hw <;> simp [orientBit, orientCenter, hw]

/-- The mark field's word entry: `Fin Qw` index of the marked dense vertex in `H(x)` of the
spurious full-board term `x`, and the orientation of the marked fictitious edge. -/
def markIdx (Qw : ℕ) [NeZero Qw] (ρ' : Finset (E M N)) (x : Term M N) (w cen : Vtx M N) :
    Fin Qw × Bool :=
  (commitField.idx Qw ρ' x w, orientBit cen)

/-- **The mark is read off `ρ′`** (lead, 00:48 UTC): from the index `< Qw` of a dense vertex `w`
of the spurious full-board term `x` (`|H(x)| ≤ Qw`, e.g. `Qw = 819200t`) and the orientation
bit, the decoder recovers `w`, the marked fictitious edge `f = edgeAt ρ′ w`, and its center. -/
theorem mark_read {ρ' : Finset (E M N)} (hm : IsMatching ρ') (x : Term M N) {w cen : Vtx M N}
    {f : E M N} (hw : w ∈ x.H) (hf : f ∈ ρ') (hat : At w f) (hcen : At cen f) {Qw : ℕ}
    [NeZero Qw] (hQ : x.H.card ≤ Qw) :
    commitField.read ρ' x (markIdx Qw ρ' x w cen).1 = some w ∧ edgeAt ρ' w = some f ∧
      orientCenter f (markIdx Qw ρ' x w cen).2 = cen :=
  ⟨commitField.read_idx (by simpa [commitField, commitCands] using hw)
      (by simpa [commitField, commitCands_length] using hQ),
    edgeAt_eq hm hf hat, orientCenter_bit hcen⟩

end TheoremP.Mobius.Deferred
