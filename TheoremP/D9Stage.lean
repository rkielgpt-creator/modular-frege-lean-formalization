module

public import TheoremP.D9Trunc
public import TheoremP.D9Bottom

@[expose] public section

/-!
# The concrete stage tree of MixedSwitching (bare definition, port items 2–3)

`MixedSwitching.md` §Tree, for a **fixed** seed `E` and a fixed `U ⊆ E` (the hand proof
follows the reveal branches for fixed `U` and only afterwards takes the alternating sum;
the individual tree is `U = E`).  Built as a `TTree` (`D9Trunc.lean`), so `trunc_identity`
with the cut `mcut k` applies, and the decoder (item 2, `D9Decoder.lean`) can read off the
stages, candidates, class queries, sequential tests and cuts.

The board here is the **restricted** board `E m n` (ρ already removed, main's
`Mobius.Restriction`).  Policy data that comes from other seats' files is a parameter:
* `query st J` — the simultaneous class query's selected free vertices (AdaptiveSharp;
  class selection is the third Lean seat's `D9Classes`);
* `sat st` — the saturation queries completed before an ordinary stage.

Node rules (§Tree, last paragraphs):
* a star answer incompatible with `P ∪ E` is `dead` (exactly zero, `D9Valid.dead_of_conflict`);
  one meeting `B` is cut into a `discarded` leaf (zero below `k`; its higher terms are tail
  supports that item 2 counts);
* every leaf carries its `State`, whose `log` records each step and a snapshot of `(P, B)` at
  every cut (the decoder's path data);
* in a sequential test an edge of `E` is `force`d present; an edge conflicting with `P ∪ E`
  is recorded `absent`; otherwise a two-way `test`;
* every block ends with a `cut` (node-wise truncation), and each sequential test of step 3 is
  its own block, so block heights are at most the star-block length (≤ 100t); cutoff (`|P| ≥ k`) is a `cut` into a
  `cutoff` leaf, whose value is zero after the cut.

This file is **definitions only** (pushed early for the decoder seat); no identity is claimed
here.  Written by the thread "Check the research companion against the repo" (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Matching Classical MvPolynomial ModFrege

variable {m n : ℕ}

/-- One term of the ordered family: dense part `H` with allowed edges `A w`, and the
diffuse forbidden set `C`. -/
structure Term (m n : ℕ) where
  H : Finset (Vtx m n)
  A : Vtx m n → Finset (E m n)
  C : Finset (E m n)

/-- One recorded step of a path (for the decoder, item 2). -/
inductive Step (m n : ℕ)
  | commit (e : E m n)                   -- step 1, forced latent `E` edge
  | star (w : Vtx m n) (e : E m n)       -- star answer `e` at centre `w` (class query)
  | sat (w : Vtx m n) (e : E m n)        -- saturation answer
  | present (e : E m n)                  -- sequential test, present
  | absent (e : E m n)                   -- sequential test, absent (or recorded absent)
  | force (e : E m n)                    -- sequential test, forced present (`E` edge)
  | cut (P B : Finset (E m n))           -- block end, snapshot of the path state
  | stage (j : ℕ)                        -- start of an ordinary stage on candidate `j`

/-- The (untruncated) polynomial of a term: the dense allowed-star product `D_J`
(`allowedProd`, D9Bottom) times the diffuse unhit factor `∏_{c ∈ C}(1 − X_c)`.  The odd
child `B_i` is linked to its term by `B_i ≡ rename x (termPoly J_i)` at a named level, with
**no** outside factor; the leaf facts are stated under `z₀ = X_E` for a fixed `U`. -/
def termPoly {p : ℕ} [Fact p.Prime] (J : Term m n) : Poly p (E m n) :=
  allowedProd J.A J.H * ∏ c ∈ J.C, (1 - X c)

/-- Path state: discovered matching `P` (tagged `E`-edges are `P ∩ E`), absent tests `B`,
the stage counter, the terms processed so far (their `C` sets form the saturation graph,
MixedSwitching §Tree), and the step log. -/
structure State (m n : ℕ) where
  P : Finset (E m n)
  B : Finset (E m n)
  stage : ℕ
  processed : List (Term m n)
  log : List (Step m n)

/-- Leaf labels. -/
inductive Outcome
  | success (j : ℕ)   -- index of the first successful term
  | failure           -- no candidate
  | cutoff            -- `|P| ≥ k` (value zero after the cut)
  | exhausted         -- out of fuel (never reached for fuel ≥ k+1, §Tree)
  | discarded         -- a star answer meeting `B` (zero below `k`; higher terms are tails)

/-- Leaves carry the outcome and the full path state (with its log). -/
abbrev Label (m n : ℕ) := Outcome × State m n

/-- `e` conflicts with the matching `M`: shares a vertex with a different edge of `M`. -/
def Conflicts (e : E m n) (M : Finset (E m n)) : Prop :=
  ∃ f ∈ M, f ≠ e ∧ ∃ w, At w e ∧ At w f

/-- A vertex is free for `P` if no edge of `P` covers it. -/
def FreeV (P : Finset (E m n)) (w : Vtx m n) : Prop := ∀ e ∈ P, ¬ At w e

/-- Revealed bit of a discovered `E` edge, for the fixed `U`. -/
def bitZero (Eset U : Finset (E m n)) (st : State m n) (e : E m n) : Prop :=
  e ∈ st.P ∧ e ∈ Eset ∧ e ∉ U

/-- The covering `E` edges of `H(J)`: edges of `E` at a vertex of `H` that are allowed. -/
def covering (Eset : Finset (E m n)) (J : Term m n) : Finset (E m n) :=
  Eset.filter fun e => ∃ w ∈ J.H, At w e ∧ e ∈ J.A w

/-- Eligibility of a term (§Tree, the three bullets). -/
def Eligible (Eset U : Finset (E m n)) (st : State m n) (J : Term m n) : Prop :=
  (∀ w ∈ J.H, ∃ e ∈ Eset, At w e ∧ e ∈ J.A w) ∧
  (∀ e ∈ covering Eset J, ¬ bitZero Eset U st e) ∧
  Disjoint J.C st.P

/-- The first eligible term, with its index. -/
def candidate (Eset U : Finset (E m n)) (st : State m n) :
    List (Term m n) → ℕ → Option (ℕ × Term m n)
  | [], _ => none
  | J :: Js, i => if Eligible Eset U st J then some (i, J) else candidate Eset U st Js (i+1)

/-- Still enabled and unhit after the stage (step 4). -/
def Decided (Eset U : Finset (E m n)) (st : State m n) (J : Term m n) : Prop :=
  Eligible Eset U st J ∧ ∀ w ∈ J.H, ∃ e ∈ st.P ∩ U, At w e ∧ e ∈ J.A w

variable (Eset U : Finset (E m n)) (k : ℕ)

/-- Step 1, commitment block: force every latent covering `E` edge. -/
def commit : List (E m n) → State m n → (State m n → TTree m n (Label m n)) → TTree m n (Label m n)
  | [], st, K => K st
  | e :: es, st, K =>
    if e ∈ st.P then commit es st K
    else .force e (commit es { st with P := insert e st.P, log := .commit e :: st.log } K)

/-- Step 2 (and saturation), a block of sequential stars at the selected free vertices.
Answers incompatible with `P ∪ E` are `dead`; answers meeting `B` are cut into a
`discarded` leaf. -/
def starBlock (isSat : Bool) : List (Vtx m n) → State m n →
    (State m n → TTree m n (Label m n)) → TTree m n (Label m n)
  | [], st, K => K st
  | w :: ws, st, K =>
    if FreeV st.P w then
      .star w fun e =>
        let s : Step m n := if isSat then Step.sat w e else Step.star w e
        let st' : State m n := { st with P := insert e st.P, log := s :: st.log }
        if At w e ∧ ¬ Conflicts e (st.P ∪ Eset) then
          if e ∈ st.B then .cut (.leaf (.discarded, st'))
          else starBlock isSat ws st' K
        else .dead
    else starBlock isSat ws st K

/-- Step 3, sequential tests of the remaining free edges of `C(J)`. -/
def testBlock : List (E m n) → State m n → (State m n → TTree m n (Label m n)) →
    TTree m n (Label m n)
  | [], st, K => K st
  | e :: es, st, K =>
    -- each sequential test is its own block: cut (and cutoff check) after it, so the block
    -- height stays 1 although a stage may test up to `cn` edges (referee, PR 746 §3)
    let next : State m n → TTree m n (Label m n) := fun st' =>
      let st'' : State m n := { st' with log := .cut st'.P st'.B :: st'.log }
      .cut (if k ≤ st'.P.card then .leaf (.cutoff, st'') else testBlock es st'' K)
    if e ∈ st.P ∨ e ∈ st.B then testBlock es st K
    else if e ∈ Eset then
      .force e (next { st with P := insert e st.P, log := .force e :: st.log })
    else if Conflicts e (st.P ∪ Eset) then
      .absent e (next { st with B := insert e st.B, log := .absent e :: st.log })
    else .test e (next { st with B := insert e st.B, log := .absent e :: st.log })
                 (next { st with P := insert e st.P, log := .present e :: st.log })

/-- A block followed by its cut, with the cutoff check after the full block. -/
def endBlock (K : State m n → TTree m n (Label m n)) (st : State m n) :
    TTree m n (Label m n) :=
  let st' : State m n := { st with log := .cut st.P st.B :: st.log }
  .cut (if k ≤ st.P.card then .leaf (.cutoff, st') else K st')

/-- **The stage tree.**  `fuel` bounds the number of stages (`k + 1` suffice, §Tree). -/
def tree (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    ℕ → State m n → TTree m n (Label m n)
  | 0, st => .cut (.leaf (if k ≤ st.P.card then .cutoff else .exhausted, st))
  | fuel+1, st0 =>
    starBlock Eset true (sat st0) st0 <| endBlock k fun st =>
    match candidate Eset U st family 0 with
    | none => .cut (.leaf (.failure, st))
    | some (i, J) =>
      commit ((covering Eset J).toList) { st with log := .stage i :: st.log } <|
        endBlock k fun st1 =>
      starBlock Eset false (query st1 J) st1 <| endBlock k fun st2 =>
      testBlock Eset k (J.C.toList) st2 <| endBlock k fun st3 =>
      if Decided Eset U st3 J then .cut (.leaf (.success i, st3))
      else tree family query sat fuel
        { st3 with stage := st3.stage + 1, processed := J :: st3.processed }

/-- The support of a path state (MixedSwitching §Supports): `T = P ∪ Q`, with `Q` the edges of
`B` compatible with `P`. -/
def support (P B : Finset (E m n)) : Finset (E m n) :=
  P ∪ B.filter fun b => ¬ Conflicts b P

/-- The `(P, B)` snapshots at the cuts of a path, read off its log (most recent first). -/
def cutSnapshots : List (Step m n) → List (Finset (E m n) × Finset (E m n))
  | [] => []
  | .cut P B :: l => (P, B) :: cutSnapshots l
  | _ :: l => cutSnapshots l

/-- **Superseded by `pathFamily`** (too small: misses `P ∪ B′` for proper `B′ ⊆ B`).  One
support per cut snapshot plus the leaf's own state. -/
def pathSupports (st : State m n) : List (Finset (E m n)) :=
  support st.P st.B :: (cutSnapshots st.log).map fun q => support q.1 q.2

/-- **All supports at one snapshot** (constants seat's correction): the value entering a cut
is `X_P ∏_{b∈B}(1 − X_b)` truncated, whose matching monomials are `P ∪ B′` for **every**
`B′ ⊆ B` compatible with `P`; the overshoot at the cut is those with `k ≤ |P ∪ B′|`.
(`P` already contains the answers of the block, so the star-block answers are included.) -/
def allSupports (P B : Finset (E m n)) : Finset (Finset (E m n)) :=
  ((B.filter fun b => ¬ Conflicts b P).powerset.image fun B' => P ∪ B').filter
    fun T => IsMatching T ∧ k ≤ T.card

/-- The support family of a leaf's path: `allSupports` at every cut snapshot and at the
leaf's own state (for a `discarded` leaf the answer is already in `P`). -/
def pathFamily (st : State m n) : Finset (Finset (E m n)) :=
  allSupports k st.P st.B ∪
    ((cutSnapshots st.log).map fun q => allSupports k q.1 q.2).foldr (· ∪ ·) ∅

/-- The root: empty path, stage 0, `k + 1` stages of fuel. -/
def root (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    TTree m n (Label m n) :=
  tree Eset U k family query sat (k+1) ⟨∅, ∅, 0, [], []⟩

/-! ### All cut snapshots of the tree (the global support family)

A cut all of whose descendants are `dead` has no leaf below it, so a family built from the
leaves' logs misses it (third Lean seat).  `snaps*` mirror `commit`, `starBlock`, `testBlock`,
`endBlock`, `tree` node for node and collect the `(P, B)` of **every** cut node. -/

abbrev CutList (m n : ℕ) := List (Finset (E m n) × Finset (E m n))

def commitS : List (E m n) → State m n → (State m n → CutList m n) → CutList m n
  | [], st, K => K st
  | e :: es, st, K =>
    if e ∈ st.P then commitS es st K
    else commitS es { st with P := insert e st.P, log := .commit e :: st.log } K

def starBlockS (isSat : Bool) : List (Vtx m n) → State m n → (State m n → CutList m n) →
    CutList m n
  | [], st, K => K st
  | w :: ws, st, K =>
    if FreeV st.P w then
      (edgesAt w).toList.flatMap fun e =>
        let s : Step m n := if isSat then Step.sat w e else Step.star w e
        let st' : State m n := { st with P := insert e st.P, log := s :: st.log }
        if At w e ∧ ¬ Conflicts e (st.P ∪ Eset) then
          if e ∈ st.B then [(st'.P, st.B)]   -- the discarded answer's cut (answer in P)
          else starBlockS isSat ws st' K
        else []
    else starBlockS isSat ws st K

def testBlockS : List (E m n) → State m n → (State m n → CutList m n) → CutList m n
  | [], st, K => K st
  | e :: es, st, K =>
    let next : State m n → CutList m n := fun st' =>
      let st'' : State m n := { st' with log := .cut st'.P st'.B :: st'.log }
      (st'.P, st'.B) :: (if k ≤ st'.P.card then [] else testBlockS es st'' K)
    if e ∈ st.P ∨ e ∈ st.B then testBlockS es st K
    else if e ∈ Eset then next { st with P := insert e st.P, log := .force e :: st.log }
    else if Conflicts e (st.P ∪ Eset) then
      next { st with B := insert e st.B, log := .absent e :: st.log }
    else next { st with B := insert e st.B, log := .absent e :: st.log } ++
         next { st with P := insert e st.P, log := .present e :: st.log }

def endBlockS (K : State m n → CutList m n) (st : State m n) : CutList m n :=
  let st' : State m n := { st with log := .cut st.P st.B :: st.log }
  (st.P, st.B) :: (if k ≤ st.P.card then [] else K st')

def treeS (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    ℕ → State m n → CutList m n
  | 0, st => [(st.P, st.B)]
  | fuel+1, st0 =>
    starBlockS Eset true (sat st0) st0 <| endBlockS k fun st =>
    match candidate Eset U st family 0 with
    | none => [(st.P, st.B)]
    | some (i, J) =>
      commitS ((covering Eset J).toList) { st with log := .stage i :: st.log } <|
        endBlockS k fun st1 =>
      starBlockS Eset false (query st1 J) st1 <| endBlockS k fun st2 =>
      testBlockS Eset k (J.C.toList) st2 <| endBlockS k fun st3 =>
      if Decided Eset U st3 J then [(st3.P, st3.B)]
      else treeS family query sat fuel
        { st3 with stage := st3.stage + 1, processed := J :: st3.processed }

/-- **The global support family**: `allSupports` at every cut node of `root`. -/
def globalFamily (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    Finset (Finset (E m n)) :=
  ((treeS Eset U k family query sat (k+1) ⟨∅, ∅, 0, [], []⟩).map
    fun q => allSupports k q.1 q.2).foldr (· ∪ ·) ∅

end TheoremP.Mobius.Stage
