module

public import TheoremP.D9StageInv
public import TheoremP.D9Leaves
public import TheoremP.MobiusSupport

@[expose] public section

/-!
# Failure leaves of the stage tree: no eligible term, hence the fixed-`U` target vanishes

Input `rest` of `hf_of_leaves` (`D9USumOut`), failure part.

* `candidate_none`: `candidate … = none` means no term of the family is `Eligible`.
* `tree_failure`, `root_failure`: at every failure leaf of the stage tree, no term of the
  family is eligible at the leaf's state (induction over the tree, block lemmas of
  `D9StageInv`).
* `root_failure_exact`: with the second Lean seat's `root_inv` (`Above` at the leaves) and
  `fail_exact`: at every failure leaf of `Stage.root`, for every term `J` of the family,
  `X_E · acc · en_U(J) · ∏_{c ∈ C(J)} (1 − X_c)` vanishes on every matching.

Written by the third Lean seat (thread session, Fable 5.2), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset MvPolynomial Matching Classical ModFrege
set_option linter.unusedSectionVars false
variable {m n : ℕ}

lemma candidate_none (Eset U : Finset (E m n)) (st : State m n) :
    ∀ (fam : List (Term m n)) (i : ℕ), candidate Eset U st fam i = none →
      ∀ J ∈ fam, ¬ Eligible Eset U st J
  | [], _, _ => fun _ hJ => by simp at hJ
  | J :: Js, i, h => by
    unfold candidate at h
    by_cases hel : Eligible Eset U st J
    · simp [hel] at h
    · simp only [hel, ↓reduceIte] at h
      intro J' hJ'
      rcases List.mem_cons.mp hJ' with rfl | hJ'
      · exact hel
      · exact candidate_none Eset U st Js (i+1) h J' hJ'

/-- **At a failure leaf no term of the family is eligible.** -/
theorem tree_failure (Eset U : Finset (E m n)) (k : ℕ) (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    ∀ (fuel : ℕ) (st0 : State m n),
      Leaves (fun x => x.1 = .failure → ∀ J ∈ family, ¬ Eligible Eset U x.2 J)
        (tree Eset U k family query sat fuel st0) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st0
    unfold tree
    intro h
    by_cases hk : k ≤ st0.P.card <;> simp [hk] at h
  | succ fuel ih =>
    intro st0
    have hQ : ∀ (o : Outcome) (st' : State m n), o ≠ .failure →
        (o, st').1 = .failure → ∀ J ∈ family, ¬ Eligible Eset U (o, st').2 J :=
      fun o st' ho h => absurd h ho
    unfold tree
    refine starBlock_leaves Eset true _ st0 _ (fun s _ => hQ _ s (by simp)) ?_
    intro sA _
    refine endBlock_leaves Eset k _ sA (fun s _ => hQ _ s (by simp)) ?_
    intro st _ _ _
    cases hcand : candidate Eset U st family 0 with
    | none => exact fun _ => candidate_none Eset U st family 0 hcand
    | some r =>
      obtain ⟨i, J⟩ := r
      dsimp only
      refine commit_leaves Eset _ (fun e he => (mem_filter.mp (mem_toList.mp he)).1) _ _ ?_
      intro sC _ _
      refine endBlock_leaves Eset k _ sC (fun s _ => hQ _ s (by simp)) ?_
      intro st1 _ _ _
      refine starBlock_leaves Eset false _ st1 _ (fun s _ => hQ _ s (by simp)) ?_
      intro sS _
      refine endBlock_leaves Eset k _ sS (fun s _ => hQ _ s (by simp)) ?_
      intro st2 _ _ _
      refine testBlock_leaves Eset k _ st2 _ (fun s _ => hQ _ s (by simp)) ?_
      intro sT _
      refine endBlock_leaves Eset k _ sT (fun s _ => hQ _ s (by simp)) ?_
      intro st3 _ _ _
      by_cases hdec : Decided Eset U st3 J
      · simp only [hdec, ↓reduceIte]
        exact hQ _ st3 (by simp)
      · simp only [hdec, ↓reduceIte]
        exact ih _

theorem root_failure (Eset U : Finset (E m n)) (k : ℕ) (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    Leaves (fun x => x.1 = .failure → ∀ J ∈ family, ¬ Eligible Eset U x.2 J)
      (root Eset U k family query sat) :=
  tree_failure Eset U k family query sat (k+1) _

variable {p : ℕ} [Fact p.Prime]

/-- A leaf property that ignores the value holds along every accumulated value. -/
lemma Leaves.atLeaves (q : Poly p (E m n) → Poly p (E m n)) {Q : Label m n → Prop} :
    ∀ (t : TTree m n (Label m n)), Leaves Q t → ∀ acc : Poly p (E m n),
      Leaves.AtLeaves q (fun a _ => Q a) acc t
  | .leaf _, h, _ => h
  | .dead, _, _ => trivial
  | .test _ s t, h, _ => ⟨Leaves.atLeaves q s h.1 _, Leaves.atLeaves q t h.2 _⟩
  | .star _ f, h, _ => fun e _ => Leaves.atLeaves q (f e) (h e) _
  | .force _ t, h, _ => Leaves.atLeaves q t h _
  | .absent _ t, h, _ => Leaves.atLeaves q t h _
  | .cut t, h, _ => Leaves.atLeaves q t h _

lemma atLeaves_and (q : Poly p (E m n) → Poly p (E m n))
    {Q Q' : Label m n → Poly p (E m n) → Prop} :
    ∀ (t : TTree m n (Label m n)) (acc : Poly p (E m n)), Leaves.AtLeaves q Q acc t →
      Leaves.AtLeaves q Q' acc t → Leaves.AtLeaves q (fun a P => Q a P ∧ Q' a P) acc t
  | .leaf _, _, h, h' => ⟨h, h'⟩
  | .dead, _, _, _ => trivial
  | .test _ s t, _, h, h' => ⟨atLeaves_and q s _ h.1 h'.1, atLeaves_and q t _ h.2 h'.2⟩
  | .star _ f, _, h, h' => fun e he => atLeaves_and q (f e) _ (h e he) (h' e he)
  | .force _ t, _, h, h' => atLeaves_and q t _ h h'
  | .absent _ t, _, h, h' => atLeaves_and q t _ h h'
  | .cut t, _, h, h' => atLeaves_and q t _ h h'

/-- **Failure leaves of `Stage.root`**: for every term `J` of the family, the fixed-`U`
target `en_U(J) · ∏_{c ∈ C(J)} (1 − X_c)` is killed by `X_E · acc` on every matching. -/
theorem root_failure_exact {Eset U : Finset (E m n)} (hU : U ⊆ Eset) (k : ℕ)
    (family : List (Term m n)) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) :
    Leaves.AtLeaves (TTree.mcut k) (fun a (P : Poly p (E m n)) => a.1 = .failure →
      ∀ J ∈ family, ∀ M, IsMatching M →
        table (mon Eset * P * (C (Leaves.enU U J) * Leaves.unhit J.C)) M = 0) 1
      (root Eset U k family query sat) := by
  have h1 := Leaves.root_inv (p := p) Eset U k family query sat
  have h2 := Leaves.atLeaves (p := p) (TTree.mcut k) _
    (root_failure Eset U k family query sat) 1
  refine Leaves.AtLeaves.mono _ (fun a P h hf J hJ => ?_) _ _ (atLeaves_and _ _ _ h1 h2)
  exact Leaves.fail_exact hU h.1.1 (h.2 hf J hJ)

open Graded in
/-- The same in graded form, at every level: the failure part of input `rest` of
`hf_of_leaves`, with `ℓ = rename x (unhit J.C)`.  No degree bound is needed, since the
vanishing is exact under the edge map. -/
theorem root_failure_zeroAt {σ : Type} {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ}
    (hx : EdgeMap S x) {Eset U : Finset (E m n)} (hU : U ⊆ Eset) (k : ℕ)
    (family : List (Term m n)) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) {J : Term m n} (hJ : J ∈ family)
    (v : Alg (ZMod p) m n) (a : ℕ) :
    Leaves.AtLeaves (TTree.mcut k) (fun l (P : Poly p (E m n)) =>
      Leaves.isFailure (p := p) l = 0 ∨
      ZeroAt S v a (rename x (mon Eset) * (C (Leaves.enU U J) * rename x (Leaves.unhit J.C)) *
        rename x P)) 1 (root Eset U k family query sat) := by
  refine Leaves.AtLeaves.mono _ (fun l P h => ?_) _ _
    (root_failure_exact (p := p) hU k family query sat)
  by_cases hf : l.1 = .failure
  · right
    have h0 := hx.identity (P := mon Eset * P * (C (Leaves.enU U J) * Leaves.unhit J.C))
      le_rfl (fun M hM _ => h hf J hJ M hM)
    have e : rename x (mon Eset) * (C (Leaves.enU U J) * rename x (Leaves.unhit J.C)) *
        rename x P = rename x (mon Eset * P * (C (Leaves.enU U J) * Leaves.unhit J.C)) := by
      simp only [map_mul, rename_C]
      ring
    rw [ZeroAt, e, h0, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  · left
    obtain ⟨o, st⟩ := l
    cases o <;> simp_all [Leaves.isFailure, Leaves.failW]

end TheoremP.Mobius.Stage
