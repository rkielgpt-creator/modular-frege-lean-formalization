module

public import TheoremP.D9RootValid
public import TheoremP.D9CutFamily
public import TheoremP.D9Tails

@[expose] public section

/-!
# The truncation identity for the stage tree (`tot` of `hf_of_leaves`)

Prior art checked (22 Dec, 21:25 UTC): `hf_of_leaves` (third Lean seat, `D9USumOut.lean`) takes
`tot` as a hypothesis; no file on main or on the port branches states it.  Inputs used:
`trunc_identity_at` and `cut_degree` (`D9Trunc`), `root_validAt` (H1, `D9RootValid`),
`root_cuts_family` (second Lean seat, `D9CutFamily`), `tails_of_family` (constants seat,
`D9Tails`), `mcut_tail`.

`root_tot`: for every family, every `z` and every board,
`X_E · z · (1 − lsum (mcut k) 1 (root …)) ≡ 0` at level `j`, given
* (H2) `ZeroAt S v (2|T|) X_T` for every `T` in `globalFamily` (the decoder's tails), and
* block heights at most `H` (at the root and after every cut), with `r₀ + 2(k+H) ≤ j`.
`root_tot_hf` is the same in exactly the form `hf_of_leaves` takes (`z = C en * ℓ`).
Named hypotheses left: H2 (`hF`) and the block-height bound `H` (`hbh0`, `hbh`).

Written by the thread "Check the research companion against the repo" (account 3),
22 Dec 2026.  Trust: F once built.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius
open Finset MvPolynomial Matching Classical ModFrege Graded Module Stage
variable {m n p : ℕ} [Fact p.Prime] {σ : Type}

namespace TTree
variable {α : Type} (q : Poly p (E m n) → Poly p (E m n))

lemma AtCuts.and {Q₁ Q₂ : Poly p (E m n) → TTree m n α → Prop} (t : TTree m n α) :
    ∀ {acc}, AtCuts q Q₁ acc t → AtCuts q Q₂ acc t → AtCuts q (fun a t' => Q₁ a t' ∧ Q₂ a t') acc t := by
  induction t with
  | leaf a => intro acc _ _; trivial
  | dead => intro acc _ _; trivial
  | test e t0 t1 ih0 ih1 => intro acc h1 h2; exact ⟨ih0 h1.1 h2.1, ih1 h1.2 h2.2⟩
  | star w c ih => intro acc h1 h2 e he; exact ih e (h1 e he) (h2 e he)
  | force e t ih => intro acc h1 h2; exact ih h1 h2
  | absent e t ih => intro acc h1 h2; exact ih h1 h2
  | cut t ih => intro acc h1 h2; exact ⟨⟨h1.1, h2.1⟩, ih h1.2 h2.2⟩

lemma AtCuts.mono' {Q₁ Q₂ : Poly p (E m n) → TTree m n α → Prop}
    (hQ : ∀ a t', Q₁ a t' → Q₂ a t') (t : TTree m n α) :
    ∀ {acc}, AtCuts q Q₁ acc t → AtCuts q Q₂ acc t := by
  induction t with
  | leaf a => intro acc _; trivial
  | dead => intro acc _; trivial
  | test e t0 t1 ih0 ih1 => intro acc h; exact ⟨ih0 h.1, ih1 h.2⟩
  | star w c ih => intro acc h e he; exact ih e (h e he)
  | force e t ih => intro acc h; exact ih h
  | absent e t ih => intro acc h; exact ih h
  | cut t ih => intro acc h; exact ⟨hQ _ _ h.1, ih h.2⟩

end TTree

variable {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ} {v : Alg (ZMod p) m n}

/-- **`tot`**: the truncation identity for the stage tree under the outside factor `X_E`. -/
theorem root_tot (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0)
    (Eset U : Finset (E m n)) (k : ℕ) (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (z : Poly p σ) {r₀ H j : ℕ} (hz : (rename x (mon (K := ZMod p) Eset) * z).totalDegree ≤ r₀)
    (hbh0 : TTree.bh (root Eset U k family query sat) ≤ H)
    (hbh : TTree.AtCuts (TTree.mcut k) (fun _ t' => TTree.bh t' ≤ H) (1 : Poly p (E m n))
      (root Eset U k family query sat))
    (fit : r₀ + 2 * (k + H) ≤ j)
    (hF : ∀ T ∈ globalFamily Eset U k family query sat,
      ZeroAt S v (2 * T.card) (rename x (mon (K := ZMod p) T))) :
    ZeroAt S v j (rename x (mon Eset) * z *
      (1 - rename x (TTree.lsum (TTree.mcut k) 1 (root Eset U k family query sat)))) := by
  have hdeg : TTree.AtCuts (TTree.mcut k) (fun acc _ => acc.totalDegree ≤ k + H)
      (1 : Poly p (E m n)) (root Eset U k family query sat) :=
    TTree.cut_degree (TTree.mcut k) (fun P => (trunc_degree _ k).trans (Nat.sub_le _ _)) _
      (by rw [totalDegree_one]; omega) hbh
  have hall := TTree.AtCuts.and (TTree.mcut k) _
    (TTree.AtCuts.and (TTree.mcut k) _ hdeg hbh) (Leaves.root_cuts_family Eset U k family query sat)
  have hcuts : TTree.AtCuts (TTree.mcut k) (fun acc t' => r₀ + k + TTree.bh t' ≤ j ∧
      ZeroAt S v j (rename x (mon Eset) * z * rename x (TTree.mcut k acc - acc)))
      (1 : Poly p (E m n)) (root Eset U k family query sat) := by
    refine TTree.AtCuts.mono' (TTree.mcut k) ?_ _ hall
    rintro acc t' ⟨⟨hd, hb⟩, P, B, ha, hw, hs⟩
    exact ⟨by omega, TTree.mcut_tail hx (tails_of_family ha hw hs hF) hd hz (by omega)⟩
  have hz' : (rename x (mon (K := ZMod p) Eset) * z * rename x (1 : Poly p (E m n))).totalDegree ≤ r₀ := by
    rw [map_one, mul_one]; exact hz
  have hid := TTree.trunc_identity_at (TTree.mcut k) Bd hv (rename x (mon Eset)) z hz
    (fun P => TTree.mcut_degree k P) _
    (root_validAt hx Eset U k family query sat) hz' (by omega) hcuts
  have h0 := (ZeroAt.cube (by simp) : ZeroAt S v j (0 : Poly p σ)).sub hid
  convert h0 using 1
  rw [map_one]; ring

/-- `tot` of `hf_of_leaves` / `single_of_leaves`, in exactly their shape (`z = C en * ℓ`). -/
theorem root_tot_hf (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0)
    (Eset U : Finset (E m n)) (kt : ℕ) (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (en : ZMod p) (ℓ : Poly p σ) {r₀ H a : ℕ}
    (hz : (rename x (mon (K := ZMod p) Eset) * (C en * ℓ)).totalDegree ≤ r₀)
    (hbh0 : TTree.bh (root Eset U kt family query sat) ≤ H)
    (hbh : TTree.AtCuts (TTree.mcut kt) (fun _ t' => TTree.bh t' ≤ H) (1 : Poly p (E m n))
      (root Eset U kt family query sat))
    (fit : r₀ + 2 * (kt + H) ≤ a)
    (hF : ∀ T ∈ globalFamily Eset U kt family query sat,
      ZeroAt S v (2 * T.card) (rename x (mon (K := ZMod p) T))) :
    ZeroAt S v a (rename x (mon Eset) * (C en * ℓ) *
      (1 - rename x (TTree.lsum (TTree.mcut kt) 1 (root Eset U kt family query sat)))) :=
  root_tot hx Bd hv Eset U kt family query sat _ hz hbh0 hbh fit hF

end TheoremP.Mobius
