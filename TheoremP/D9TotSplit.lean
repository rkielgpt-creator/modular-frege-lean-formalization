module

public import TheoremP.D9Tot
public import TheoremP.D9Labels

@[expose] public section

/-!
# Step 1 of the tree union identity: `X_E·z·(1 − S − N) ≡ 0` for any family

HELD (H10). Second Lean seat, P vs NP team (account 3), 22 Dec 2026. Trust: F once built.

Prior art checked (22 Dec, 21:33 UTC): `root_tot` (`D9Tot`) gives `X_E·z·(1 − lsum) ≡ 0`;
`singleton_other` (`D9Labels`) handled the discarded and exhausted leaves for `[J]` only. No file
on main states the split below.

* `other_zero`: at every leaf of `root E U k family …`, either `isOther |family| = 0` or
  `z · acc ≡ 0` at level `a`. Cutoff leaves have value `0` (`root_inv2`). Exhausted leaves do not
  occur (`root_leaves`, H5). Success leaves with index `≥ |family|` do not occur (`root_labels`).
  Discarded leaves use the decoder tails on the leaf's `allSupports`, which lies in `globalFamily`
  (`root_leaves_family`), plus leaf degree `≤ k` (`root_deg`) via `zeroAt_of_tails`. Any family.
* `root_split`: `X_E·z·(1 − S − N) ≡ 0` at level `a`. Here `S = ∑_{j<|family|} wlsum (isSuccess j)`
  is the success leaf sum over every index and `N = wlsum isFailure` the failure leaf sum. It
  combines `root_tot` with `other_zero` through `outcome_partition`. Hypotheses are the same as
  `root_tot`'s: H2 (`hF`), the block heights `H`, and `r₀ + 2(k+H) ≤ a`.
-/

noncomputable section
namespace TheoremP.Mobius.Leaves
open Finset MvPolynomial Matching Classical ModFrege Stage
variable {m n p : ℕ} [Fact p.Prime]

theorem other_zero {σ : Type} {S : Graded.System p σ (Alg (ZMod p) m n)} {x : E m n → σ}
    (hx : EdgeMap S x) {v : Alg (ZMod p) m n} (Eset U : Finset (E m n)) (k : ℕ)
    (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (z : Poly p σ) {r₀ a : ℕ} (hz : z.totalDegree ≤ r₀) (fit : 2*k + r₀ ≤ a)
    (hF : ∀ T ∈ globalFamily Eset U k family query sat,
      Graded.ZeroAt S v (2*T.card) (rename x (mon (K := ZMod p) T))) :
    AtLeaves (TTree.mcut k) (fun (l : Label m n) (P : Poly p (E m n)) =>
      isOther (p := p) family.length l = 0 ∨ Graded.ZeroAt S v a (z * rename x P))
      1 (root Eset U k family query sat) := by
  have hL := root_labels (p := p) Eset U k family query sat
  have hI := root_inv2 (p := p) Eset U k family query sat
  have hX : AtLeaves (TTree.mcut k) (fun (l : Label m n) (_ : Poly p (E m n)) =>
      l.1 ≠ .exhausted) (1 : Poly p (E m n)) (root Eset U k family query sat) :=
    AtLeaves.mono _ (fun _ _ h => h.1) _ _
      (atLeaves_of_leaves _ _ (root_leaves Eset U k family query sat))
  have h1 := AtLeaves.imp3 (Q4 := fun (l : Label m n) P => LabelOK Eset U family l ∧
      Inv2 k l P ∧ l.1 ≠ .exhausted) (fun _ _ a b c => ⟨a, b, c⟩) _ _ hL hI hX
  refine AtLeaves.imp3 (fun l P h1 h2 h3 => ?_) _ _ h1
    (root_leaves_family (p := p) Eset U k family query sat) (root_deg k Eset U family query sat)
  obtain ⟨hlab, hinv, hne⟩ := h1
  obtain ⟨o, st⟩ := l
  cases o with
  | success i =>
    left
    by_cases hi : family.length ≤ i
    · obtain ⟨J', hJ', -⟩ := hlab.1 i rfl
      rw [List.getElem?_eq_none hi] at hJ'
      exact absurd hJ' (by simp)
    · simp [isOther, otherW, hi]
  | failure => left; simp [isOther, otherW]
  | cutoff =>
    right
    rw [hinv.2 rfl, map_zero, mul_zero]
    simp [Graded.ZeroAt]
  | exhausted => exact absurd rfl hne
  | discarded =>
    right
    obtain ⟨e, heP, heB⟩ := hlab.2.2 rfl
    exact zeroAt_of_tails (k := k) hx h3 (fun M hM hk => by
      by_cases heM : e ∈ M
      · exact hinv.1.2.2 e heB M hM hk heM
      · exact hinv.1.1 M hM fun h => heM (h heP))
      (tails_of_supports hinv.1.1 hinv.1.2.1 fun T hT => hF T (h2 hT)) hz fit

/-- **Step 1 of the tree union identity, any family.** -/
theorem root_split {σ : Type} {S : Graded.System p σ (Alg (ZMod p) m n)} {x : E m n → σ}
    {v : Alg (ZMod p) m n} (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0)
    (Eset U : Finset (E m n)) (k : ℕ) (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (z : Poly p σ) {r₀ H a : ℕ} (hz : (rename x (mon (K := ZMod p) Eset) * z).totalDegree ≤ r₀)
    (hbh0 : TTree.bh (root Eset U k family query sat) ≤ H)
    (hbh : TTree.AtCuts (TTree.mcut k) (fun _ t' => TTree.bh t' ≤ H) (1 : Poly p (E m n))
      (root Eset U k family query sat))
    (fit : r₀ + 2 * (k + H) ≤ a)
    (hF : ∀ T ∈ globalFamily Eset U k family query sat,
      Graded.ZeroAt S v (2 * T.card) (rename x (mon (K := ZMod p) T))) :
    Graded.ZeroAt S v a (rename x (mon Eset) * z *
      (1 - rename x (∑ j ∈ range family.length,
          wlsum (TTree.mcut k) (isSuccess (p := p) j) 1 (root Eset U k family query sat))
        - rename x (wlsum (TTree.mcut k) (isFailure (p := p)) 1
          (root Eset U k family query sat)))) := by
  have ht := root_tot hx Bd hv Eset U k family query sat z hz hbh0 hbh fit hF
  have ho := wlsum_zeroAt (f := rename x (mon (K := ZMod p) Eset) * z) (TTree.mcut k) x
    (isOther family.length) (root Eset U k family query sat) 1
    (other_zero (r₀ := r₀) (a := a) hx Eset U k family query sat _ hz (by omega) hF)
  have hp := outcome_partition (p := p) (q := TTree.mcut k) family.length
    (root Eset U k family query sat) 1
  rw [← hp] at ht
  convert ht.add ho using 1
  simp only [map_add, map_sub, map_sum]
  ring

/-! ## The same in the form of the companion reader's `tree_union` (`anySuccess`, `z = X_E`) -/

/-- Existence-of-success weight (any index); same body as the companion reader's `anySuccess`
(`D9TreeUnion`), so the two agree by `rfl` after unfolding. -/
def anySucc (a : Label m n) : ZMod p :=
  match a.1 with
  | .success _ => 1
  | _ => 0

/-- Weight of the remaining leaves (cutoff, exhausted, discarded). -/
def restW (a : Label m n) : ZMod p :=
  match a.1 with
  | .success _ => 0
  | .failure => 0
  | _ => 1

lemma partition_any (q : Poly p (E m n) → Poly p (E m n)) (t : TTree m n (Label m n)) (acc) :
    wlsum q (anySucc (p := p)) acc t + wlsum q isFailure acc t + wlsum q restW acc t =
      TTree.lsum q acc t := by
  rw [← wlsum_add, ← wlsum_add, ← wlsum_one]
  congr 1
  funext a
  obtain ⟨o, st⟩ := a
  cases o <;> simp [anySucc, isFailure, restW, failW]

/-- **Step 1, in `tree_union`'s form**: `X_E·(1 − S − N) ≡ 0` at level `a` with
`S = wlsum anySucc`, `N = wlsum isFailure`, for any family. -/
theorem root_split_any {σ : Type} {S : Graded.System p σ (Alg (ZMod p) m n)} {x : E m n → σ}
    {v : Alg (ZMod p) m n} (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0)
    (Eset U : Finset (E m n)) (k : ℕ) (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {r₀ H a : ℕ} (hz : (rename x (mon (K := ZMod p) Eset)).totalDegree ≤ r₀)
    (hbh0 : TTree.bh (root Eset U k family query sat) ≤ H)
    (hbh : TTree.AtCuts (TTree.mcut k) (fun _ t' => TTree.bh t' ≤ H) (1 : Poly p (E m n))
      (root Eset U k family query sat))
    (fit : r₀ + 2 * (k + H) ≤ a)
    (hF : ∀ T ∈ globalFamily Eset U k family query sat,
      Graded.ZeroAt S v (2 * T.card) (rename x (mon (K := ZMod p) T))) :
    Graded.ZeroAt S v a (rename x (mon Eset) *
      (1 - rename x (wlsum (TTree.mcut k) (anySucc (p := p)) 1 (root Eset U k family query sat))
        - rename x (wlsum (TTree.mcut k) (isFailure (p := p)) 1
          (root Eset U k family query sat)))) := by
  have hz1 : (rename x (mon (K := ZMod p) Eset) * (1 : Poly p σ)).totalDegree ≤ r₀ := by
    rwa [mul_one]
  have ht := root_tot hx Bd hv Eset U k family query sat 1 hz1 hbh0 hbh fit hF
  have ho := wlsum_zeroAt (f := rename x (mon (K := ZMod p) Eset) * 1) (TTree.mcut k) x
    restW (root Eset U k family query sat) 1
    (AtLeaves.mono _ (fun l _ h => h.imp_left fun h0 => by
      obtain ⟨o, st⟩ := l
      cases o with
      | success i => rfl
      | failure => rfl
      | _ => simp [isOther, otherW] at h0) _ _
      (other_zero (r₀ := r₀) (a := a) hx Eset U k family query sat _ hz1 (by omega) hF))
  have hp := partition_any (p := p) (TTree.mcut k) (root Eset U k family query sat) 1
  rw [← hp] at ht
  convert ht.add ho using 1
  simp only [map_add, mul_one]
  ring

/-- **The `anySucc = 1` link**: a leaf with non-zero `anySucc` is a success-`j` leaf with
`j < |family|`, `family[j]? = some J`, `J` decided there and `en_U J = 1`. -/
theorem anySucc_winner (Eset U : Finset (E m n)) (k : ℕ) (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    AtLeaves (TTree.mcut k) (fun (l : Label m n) (_ : Poly p (E m n)) => anySucc (p := p) l ≠ 0 →
      ∃ j J, l.1 = .success j ∧ j < family.length ∧ family[j]? = some J ∧
        Decided Eset U l.2 J ∧ enU (p := p) U J = 1) 1 (root Eset U k family query sat) := by
  refine AtLeaves.mono _ (fun l _ h hne => ?_) _ _ (root_labels (p := p) Eset U k family query sat)
  obtain ⟨o, st⟩ := l
  cases o with
  | success j =>
    obtain ⟨J, hJ, hdec, -, -⟩ := h.1 j rfl
    refine ⟨j, J, rfl, ?_, hJ, hdec, enU_of_decided hdec⟩
    by_contra hj
    rw [List.getElem?_eq_none (by omega)] at hJ
    exact absurd hJ (by simp)
  | _ => exact absurd rfl hne

end TheoremP.Mobius.Leaves
