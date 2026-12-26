module

public import FregeChallengeCoreV2
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# Independent Appendix C mathematical statement interface

These definitions are the published physical matching restriction and
support family, copied from their original mathematical definitions.
The source-query and saturation policies are written literally empty
in the endpoint because the solution additionally proves exact
equality with those original policies for the constructed collection.
The challenge imports no solution module.
-/

open Classical Finset
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 1024

namespace TheoremP.Matching
variable {m n : ℕ}
abbrev E (m n : ℕ) := Fin m × Fin n

/-- A vertex of the board: a row or a column. -/
abbrev Vtx (m n : ℕ) := Fin m ⊕ Fin n

/-- The edge `e` is incident to the vertex `w`. -/
def At (w : Vtx m n) (e : E m n) : Prop :=
  match w with
  | .inl v => e.1 = v
  | .inr c => e.2 = c

/-- A partial matching: two edges share a row iff they share a column. -/
def IsMatching (M : Finset (E m n)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, (e.1 = f.1 ↔ e.2 = f.2)

/-- `w` is free in `M`. -/
def Free (M : Finset (E m n)) (w : Vtx m n) : Prop := ∀ e ∈ M, ¬ At w e

def edgesAt (w : Vtx m n) : Finset (E m n) := univ.filter (At w)

end TheoremP.Matching

namespace TheoremP.Mobius
open Matching
variable {m n a b : ℕ}
structure Restriction (a b m n : ℕ) where
  fixed : Finset (E a b)
  valid : IsMatching fixed
  row : Fin m ↪ Fin a
  col : Fin n ↪ Fin b
  row_free : ∀ i, Free fixed (.inl (row i))
  col_free : ∀ j, Free fixed (.inr (col j))
  rows : ∀ i, Free fixed (.inl i) → ∃ i', row i' = i
  cols : ∀ j, Free fixed (.inr j) → ∃ j', col j' = j

namespace Restriction
variable (r : Restriction a b m n)

def edge := r.row.prodMap r.col
def vertex := r.row.sumMap r.col
def extend (M : Finset (E m n)) := r.fixed ∪ M.map r.edge

def residual (J : Finset (E a b)) := J.preimage r.edge r.edge.injective.injOn
def heavy (H : Finset (Vtx a b)) := H.preimage r.vertex r.vertex.injective.injOn

end Restriction
end TheoremP.Mobius

namespace TheoremP.Light
variable {α β : Type} [DecidableEq α] [DecidableEq β]
def nbr (G : Finset (α × β)) (x : α) (Y : Finset β) : Finset β := Y.filter fun y => (x, y) ∈ G

/-- The neighbours of the column `y` in `X`. -/
def nbc (G : Finset (α × β)) (y : β) (X : Finset α) : Finset α := X.filter fun x => (x, y) ∈ G

end TheoremP.Light

namespace TheoremP.Light.Classes
open TheoremP.Light
variable {α β : Type} [DecidableEq α] [DecidableEq β]
def heavy (J : Finset (α × β)) (X : Finset α) (Y : Finset β) (θ : ℝ) : Finset α :=
  X.filter fun x => θ < ((nbr J x Y).card : ℝ)

def tr (J : Finset (α × β)) : Finset (β × α) := J.map (Equiv.prodComm α β).toEmbedding

def heavyCol (J : Finset (α × β)) (X : Finset α) (Y : Finset β) (θ : ℝ) : Finset β :=
  heavy (tr J) Y X θ

end TheoremP.Light.Classes

namespace TheoremP.Mobius
open Matching
inductive TTree (m n : ℕ) (α : Type) : Type
  | leaf : α → TTree m n α
  | dead : TTree m n α
  | test : E m n → TTree m n α → TTree m n α → TTree m n α
  | star : Vtx m n → (E m n → TTree m n α) → TTree m n α
  | force : E m n → TTree m n α → TTree m n α
  | absent : E m n → TTree m n α → TTree m n α
  | cut : TTree m n α → TTree m n α

end TheoremP.Mobius

namespace TheoremP.Mobius.Stage
open Matching
variable {m n : ℕ}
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

def allSupports (P B : Finset (E m n)) : Finset (Finset (E m n)) :=
  ((B.filter fun b => ¬ Conflicts b P).powerset.image fun B' => P ∪ B').filter
    fun T => IsMatching T ∧ k ≤ T.card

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

namespace TheoremP.Mobius.Stage
open Matching
variable {n b : ℕ}
def smallIdx (n b k : ℕ) : Finset (Σ _ : Finset (E (n+b) n), Finset (E (n+b) n)) :=
  (univ.filter fun E' : Finset (E (n+b) n) => IsMatching E' ∧ E'.card < k).sigma
    fun E' => E'.powerset

def supportFamily (n b ks kt D : ℕ) (fam : List (Term (n+b) n))
    (query : State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : State (n+b) n → List (Vtx (n+b) n)) : Finset (Finset (E (n+b) n)) :=
  ((smallIdx n b ks).biUnion fun i => globalFamily i.1 i.2 kt fam query sat).filter
    fun T => 2 * T.card ≤ D

end TheoremP.Mobius.Stage

namespace TheoremP.Mobius.Stage
open Matching TheoremP.Light TheoremP.Light.Classes
def denseV {M B : ℕ} (J : Finset (E (M+B) M)) : Finset (Vtx (M+B) M) :=
  (heavy J univ univ ((M:ℝ)/100)).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    (heavyCol J univ univ ((M:ℝ)/100)).map ⟨Sum.inr, Sum.inr_injective⟩

end TheoremP.Mobius.Stage

namespace TheoremP.Mobius.Leaves
open Matching Stage
variable {m n:ℕ}
def termOf (Jset : Finset (E m n)) (Hs : Finset (Vtx m n)) : Term m n :=
  ⟨Hs, fun w => edgesAt w \ Jset, Jset.filter fun e => ∀ w ∈ Hs, e ∉ edgesAt w⟩

end TheoremP.Mobius.Leaves

namespace TheoremP.Mobius.Stage
open Matching
variable {a b m n:ℕ}
def Term.pull (r : Restriction a b m n) (J : Term a b) : Term m n :=
  ⟨r.heavy J.H, fun w => r.residual (J.A (r.vertex w)), r.residual J.C⟩

/-- `r` does not kill `J`. -/
def Alive (r : Restriction a b m n) (J : Term a b) : Prop :=
  (∀ w ∈ J.H, ∀ e ∈ r.fixed, At w e → e ∈ J.A w) ∧ Disjoint r.fixed J.C

def aliveFamily (r : Restriction a b m n) (Fb : List (Term a b)) : List (Term m n) :=
  (Fb.filter fun x => decide (Alive r x)).map (Term.pull r)

end TheoremP.Mobius.Stage

namespace TheoremP.Graded.Tail
open Matching
variable {m n:ℕ}
def weightSum (S : Finset (Finset (E m n))) : ℝ :=
  ∑ X ∈ S, (3/(n:ℝ))^X.card

end TheoremP.Graded.Tail

namespace FregeAppendixC
abbrev SizedSet (X : Type) (k : ℕ) := {A : Finset X // A.card=k}

abbrev Half (X : Type) (M : ℕ) := SizedSet X M

def contains {X : Type} {M : ℕ} (x : X) (A : Half X M) : Prop := x ∈ A.1

abbrev RandomTerm (R C : Type) (w M : ℕ) := SizedSet R w × (R→Half C M)

end FregeAppendixC

namespace TheoremP.Mobius.Stage
open Matching FregeAppendixC
variable {M n b w L:ℕ}
abbrev OriginalTerm (M b w : ℕ) := RandomTerm (Fin (2*M+b)) (Fin (2*M)) w M
abbrev FirstR (M b : ℕ) := Restriction (2*M+b) (2*M) (M+b) M
abbrev SecondR (M n b : ℕ) := Restriction (M+b) M (n+b) n

def appendixForbidden (T : OriginalTerm M b w) : Finset (E (2*M+b) (2*M)) :=
  univ.filter fun e=>e.1∈T.1.1 ∧ ¬ contains e.2 (T.2 e.1)

def appendixFirstTerm (ρ : FirstR M b) (T : OriginalTerm M b w) : Term (M+b) M :=
  Leaves.termOf (ρ.residual (appendixForbidden T)) (denseV (ρ.residual (appendixForbidden T)))

def appendixFamily (ρ : FirstR M b) (τ : SecondR M n b)
    (a:Fin L→OriginalTerm M b w) : List (Term (n+b) n) :=
  aliveFamily τ (((List.ofFn a).filter fun T=>decide (Disjoint ρ.fixed (appendixForbidden T))).map
    (appendixFirstTerm ρ))

open ModTree
def appendixTreeTerm (p:ℕ) (T:OriginalTerm M b w) : Tree p (E (2*M+b) (2*M)) :=
  .neg (.dis ((appendixForbidden T).toList.map Tree.var))

def appendixTreeList (p:ℕ) (a:Fin L→OriginalTerm M b w) : Tree p (E (2*M+b) (2*M)) :=
  .dis (List.ofFn fun i=>appendixTreeTerm p (a i))

theorem appendixCEmptyPolicies (a p : ℕ) :
    ∃ r₀:ℕ, ∀ r≥r₀, ∀ M n b D : ℕ,
      let t:=6*(r+1)
      let k:=2^20*t
      let w:=t/100
      n≤t^a → 2^269*t^2≤n → 1≤b → b≤n → n≤M →
      (M:ℝ)/n≤(1/2^42:ℝ)*t → 2*k≤D →
      ∃ L:ℕ,∃ families:Fin (2^(t/20))→Fin L→OriginalTerm M b w,
        ModTree.size (List.ofFn fun j=>appendixTreeList p (families j))≤2^r ∧
        ∀ (ρ:FirstR M b) (τ:SecondR M n b), ∃ j:Fin (2^(t/20)),
          ∀ fam:List (Term (n+b) n), fam.Perm (appendixFamily ρ τ (families j)) →
          ((n:ℝ)/3)^k≤(((supportFamily n b (2*k) k D fam (fun _ _=>[]) (fun _=>[])).filter fun S=>S.card=k).card:ℝ) ∧
          1≤TheoremP.Graded.Tail.weightSum (supportFamily n b (2*k) k D fam
            (fun _ _=>[]) (fun _=>[])):= by
  sorry

end TheoremP.Mobius.Stage

