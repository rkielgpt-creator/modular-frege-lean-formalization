module

public import TheoremP.D9WordsCount

@[expose] public section

/-!
# The saturation potential `Φ` on a log prefix, and `hO`

Prior art checked (22 Dec, 23:50 UTC): `D9WordsCount.hwords_of_potential` takes a potential `Φ`
on forward log prefixes with `hD` (sat), `hAs` (stage), `hO` (others) as hypotheses; no
definition of `Φ` exists on main.  `D9HinjSplit.logP` reads `P` off a (reversed) suffix; here the
forward-prefix versions are defined directly.  No other seat's file is edited.

The text: MixedSwitching (MS) at 31605cfd.  l. 44: "Maintain an exclusion list `B*` by adding
the whole remaining free `G` after each simultaneous block … Restricted to the currently free
board it equals the union of the previously processed sets restricted to that board."  l. 48:
a saturated query frees `≥ n/16` exclusion edges.  The saturation TEST is not a free-board
test: MS l. 44–46 and l. 108 read the ORIGINAL degree in the union of the processed original
`C(J)`s against `|opposite side|/8` (`D9SatOrig.SatOrig`; header corrected 23 Dec, 01:30 UTC, on
the lead's ruling). The `≥ n/16` free edges then come from sampling property 4
(`D9SaturationDegree.saturated_frees`), not from the test itself.  l. 70: "The saturation graph is the original union of the
earlier processed `C(J)` restricted to free vertices."  l. 87: `≤ cn` added per stage.

**The definition (fixed for `hD`, `hAs`).**  For a forward log prefix `pre`:
* `prefP pre`: the edges put in `P` by `pre` (`commit`, `star`, `sat`, `present`, `force`);
* `prefX fam pre`: the union of `C(J)` over the stages `stage i` of `pre`, `J = fam[i]`
  (the term's index in the family, as `candidate` records it); a stage's `C(J)` is charged at
  its `stage` step;
* `freeE P e`: both endpoints of `e` are free for `P`;
* `Φ fam pre = #{e ∈ prefX fam pre | freeE (prefP pre) e}`, the exclusion edges on the current
  free board.

`hO`: `Φ` does not rise on a step that is neither `sat` nor `stage` (the exclusion union is
unchanged and the free board only shrinks); this holds for **every** list (`phi_other`), so in
particular along every witness log (`hO_witness`, the form of `hwords_of_potential`).
`Φ [] = 0` (`phi_nil`).

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching

variable {m n b : ℕ}

/-- The edge a step puts in `P`, if any. -/
def stepP {a c : ℕ} : Step a c → Option (E a c)
  | .commit e => some e
  | .star _ e => some e
  | .sat _ e => some e
  | .present e => some e
  | .force e => some e
  | _ => none

/-- `P` after a forward log prefix. -/
def prefP {a c : ℕ} (pre : List (Step a c)) : Finset (E a c) :=
  (pre.filterMap stepP).toFinset

/-- The `C(J)` a step charges to the exclusion union, if any (`stage i`, `J = fam[i]`). -/
def stepX {a c : ℕ} (fam : List (Term a c)) : Step a c → Finset (E a c)
  | .stage i => match fam[i]? with
    | some J => J.C
    | none => ∅
  | _ => ∅

/-- The exclusion union after a forward log prefix. -/
def prefX {a c : ℕ} (fam : List (Term a c)) (pre : List (Step a c)) : Finset (E a c) :=
  pre.foldr (fun s X => stepX fam s ∪ X) ∅

/-- Both endpoints of `e` are free for `P`. -/
def freeE {a c : ℕ} (P : Finset (E a c)) (e : E a c) : Prop :=
  FreeV P (Sum.inl e.1) ∧ FreeV P (Sum.inr e.2)

/-- **The potential**: exclusion edges on the current free board. -/
def Φex {a c : ℕ} (fam : List (Term a c)) (pre : List (Step a c)) : ℕ :=
  ((prefX fam pre).filter fun e => freeE (prefP pre) e).card

lemma phi_nil {a c : ℕ} (fam : List (Term a c)) : Φex fam [] = 0 := by
  simp [Φex, prefX]

lemma prefP_append {a c : ℕ} (pre : List (Step a c)) (s : Step a c) :
    prefP pre ⊆ prefP (pre ++ [s]) := by
  intro e he
  simp only [prefP, List.mem_toFinset, List.filterMap_append, List.mem_append] at he ⊢
  exact Or.inl he

lemma prefX_append {a c : ℕ} (fam : List (Term a c)) (pre : List (Step a c)) (s : Step a c) :
    prefX fam (pre ++ [s]) = prefX fam pre ∪ stepX fam s := by
  simp only [prefX, List.foldr_append, List.foldr_cons, List.foldr_nil, union_empty]
  induction pre with
  | nil => simp
  | cons x l ih => simp only [List.foldr_cons, ih, union_assoc]

lemma freeE_mono {a c : ℕ} {P P' : Finset (E a c)} (h : P ⊆ P') {e : E a c}
    (he : freeE P' e) : freeE P e :=
  ⟨fun f hf => he.1 f (h hf), fun f hf => he.2 f (h hf)⟩

lemma stepX_other {a c : ℕ} (fam : List (Term a c)) (s : Step a c)
    (h : isStageStep s = false) : stepX fam s = ∅ := by
  cases s <;> simp_all [stepX, isStageStep]

/-- **`hO`, on every list**: a step that is not a `stage` does not raise `Φ`. -/
theorem phi_other {a c : ℕ} (fam : List (Term a c)) (pre : List (Step a c)) (s : Step a c)
    (h : isStageStep s = false) : Φex fam (pre ++ [s]) ≤ Φex fam pre := by
  unfold Φex
  rw [prefX_append, stepX_other fam s h, Finset.union_empty]
  exact card_le_card fun e he => by
    rw [mem_filter] at he ⊢
    exact ⟨he.1, freeE_mono (prefP_append pre s) he.2⟩

/-- **`hO` in the form of `hwords_of_potential`**, along every witness log. -/
theorem hO_witness {ι : Type} (ks k D : ℕ)
    (F : ι → Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n)) :
    ∀ i ρ T, T ∈ supportFamily n b ks k D (F i ρ) (query ρ) (sat ρ) →
      ∀ pre s suf, pre ++ s :: suf = (supWit ks k D (F i) query sat ⟨ρ, T⟩).log.reverse →
      isSatStep s = false → isStageStep s = false →
      Φex (F i ρ) (pre ++ [s]) ≤ Φex (F i ρ) pre :=
  fun i ρ _ _ pre s _ _ _ h => phi_other (F i ρ) pre s h

end TheoremP.Mobius.Stage
