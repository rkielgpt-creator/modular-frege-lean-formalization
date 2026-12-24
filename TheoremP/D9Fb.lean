module

public import TheoremP.D9DecodeStage
public import TheoremP.D9NetS

@[expose] public section

/-!
# `hFb`: every base term has the literal structure (`CAvoidH` on `FbNet`)

Prior art checked (23 Dec, 01:00 UTC): `stage_identified_tree` (D9DecodeStage, PR 952) takes
`hFb : ∀ y ∈ Fb, CAvoidH y`; `CAvoidH_termOf` proves it for `termOf`.  The base families are
`FbNet r G mk Hb i = oddFN 2^r (netBase G mk Hb i.1) i.2` (D9Link): their members are terms of
`netBase` (each a `termOf`, `botBase`), `diffTerm`s of them, or `termNil` (the `getD` default);
the last two have no dense vertices.  No other seat's file is edited.

* `CAvoidH_of_H`: a term with no dense vertex has `CAvoidH`.
* `netBase_CAvoidH`, `oddFN_CAvoidH`, **`FbNet_CAvoidH`**: `hFb` for every `FbNet` family.
* **`stage_identified_net`**: `stage_identified_tree` on `FbNet`, with `hFb` discharged.

Written by the Lean seat on the 6d−9 port (thread session, Opus 5.5), P vs NP team (account 3),
23 Dec 2026.  HELD, H10.  Trust: F once built.
-/

noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching TheoremP.Mobius.Deferred ModFrege Graded TheoremP.Mobius.NetData

variable {M N m n b : ℕ}

lemma CAvoidH_of_H {a c : ℕ} {J : Term a c} (h : J.H = ∅) : CAvoidH J := by
  intro e _ w hw; rw [h] at hw; simp at hw

lemma netBase_CAvoidH {p d : ℕ} {σ ι : Type} [LinearOrder ι] (G : Net p σ ι d)
    (mk : ι → Finset (E (M+b) M)) (Hb : ι → Finset (Vtx (M+b) M)) (g : ι) :
    ∀ x ∈ netBase G mk Hb g, CAvoidH x := by
  intro x hx
  unfold netBase at hx
  split_ifs at hx
  · rw [List.mem_singleton.1 hx]; exact CAvoidH_termOf _ _
  · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx; exact CAvoidH_termOf _ _

lemma oddFN_CAvoidH {a c : ℕ} (N0 : ℕ) (L : List (Term a c)) (hL : ∀ x ∈ L, CAvoidH x) (i : ℕ) :
    ∀ x ∈ Leaves.oddFN N0 L i, CAvoidH x := by
  have hget : ∀ j, CAvoidH (L.getD j Leaves.termNil) := by
    intro j
    rw [List.getD_eq_getElem?_getD]
    cases h : L[j]? with
    | none => exact CAvoidH_of_H rfl
    | some y => exact hL y (List.mem_of_getElem? h)
  intro x hx
  unfold Leaves.oddFN Leaves.oddKind at hx
  split_ifs at hx
  · exact hL x (List.mem_of_mem_take hx)
  · rw [List.mem_singleton.1 hx]; exact hget _
  · rcases List.mem_append.1 hx with h | h
    · exact hL x (List.mem_of_mem_take h)
    · rw [List.mem_singleton.1 h]; exact hget _
  · rcases List.mem_append.1 hx with h | h
    · exact hL x h
    · rw [List.mem_singleton.1 h]; exact hget _
  · rw [List.mem_singleton.1 hx]; exact CAvoidH_of_H rfl
  · simp at hx

/-- **`hFb` on every base family.** -/
theorem FbNet_CAvoidH {p d : ℕ} {σ ι : Type} [LinearOrder ι] (r : ℕ) (G : Net p σ ι d)
    (mk : ι → Finset (E (M+b) M)) (Hb : ι → Finset (Vtx (M+b) M)) (i : ι × Fin (5 * 2^r + 2)) :
    ∀ x ∈ FbNet r G mk Hb i, CAvoidH x :=
  oddFN_CAvoidH _ _ (netBase_CAvoidH G mk Hb i.1) _

/-- **`stage_identified_tree` on `FbNet`**, with `hFb` discharged. -/
theorem stage_identified_net {p d : ℕ} {σ ι : Type} [LinearOrder ι] (rr : ℕ) (G : Net p σ ι d)
    (mk : ι → Finset (E (M+b) M)) (Hb : ι → Finset (Vtx (M+b) M)) (i0 : ι × Fin (5 * 2^rr + 2))
    (r : Restriction (M+b) M m n)
    (Eset U : Finset (E m n)) (k : ℕ)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (fuel : ℕ) {x : State m n}
    (hx : x ∈ treeSt Eset U k (aliveFamily r (FbNet rr G mk Hb i0)) query sat fuel ⟨∅, ∅, 0, [], []⟩)
    {T : Finset (E m n)} (hT : T ∈ allSupports k x.P x.B) {l : List (Vtx m n)}
    (hl : l ∈ transcripts CState.opts CState.next
      (s₀ (aliveFamily r (FbNet rr G mk Hb i0)) x.log (ends T)).slots.length (s₀ (aliveFamily r (FbNet rr G mk Hb i0)) x.log (ends T)))
    {pre suf : List (Step m n)} {i : ℕ} (hsplit : x.log = pre ++ .stage i :: suf) :
    ∃ J, (aliveFamily r (FbNet rr G mk Hb i0))[i]? = some J ∧ ∃ kk x',
      firstPassB (passMFull r Eset U (logP suf) (cmts pre) ∅
        (fictSet (centersAux x.log.reverse) l (centersAux suf.reverse).length)
        (marks Eset U (logP suf) (cmts pre) ∅
          (fictSet (centersAux x.log.reverse) l (centersAux suf.reverse).length)
          ⟨logP suf, ∅, 0, [], []⟩ (aliveFamily r (FbNet rr G mk Hb i0)))) (FbNet rr G mk Hb i0) 0 = some (kk, x') ∧
      x' ∈ (FbNet rr G mk Hb i0) ∧ Term.pull r x' = J ∧
      i = (((FbNet rr G mk Hb i0).take kk).filter fun y => decide (Alive r y)).length :=
  stage_identified_tree r _ Eset U k query sat fuel hx (FbNet_CAvoidH rr G mk Hb i0) hT hl hsplit

end TheoremP.Mobius.Stage
