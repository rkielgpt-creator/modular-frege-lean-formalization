module

public import TheoremP.D9Leaves

@[expose] public section

/-!
# The fixed-`(E, U)` success outputs of the stage tree

HELD (H10). Second Lean seat, P vs NP team. For the U-sum link (items 5–6): `fOut … j` is the
success-`j` leaf sum of the fixed-`(E, U)` stage tree `Stage.root` under the matching cut
`mcut k`, starting from the value `1`; the outside factor `X_E` is not included.
`fOut_eq`: the same with the indicator written on the outcome.
-/

noncomputable section
namespace TheoremP.Mobius.Leaves
open Finset MvPolynomial Matching Classical ModFrege Stage

variable {m n p : ℕ} [Fact p.Prime]

/-- **The success-`j` output of the fixed-`(E, U)` tree.** -/
def fOut (Eset U : Finset (E m n)) (k : ℕ) (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (j : ℕ) : Poly p (E m n) :=
  wlsum (TTree.mcut k) (isSuccess j) 1 (root Eset U k family query sat)

lemma fOut_eq (Eset U : Finset (E m n)) (k : ℕ) (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (j : ℕ) :
    fOut (p := p) Eset U k family query sat j =
      wlsum (TTree.mcut k) (fun l : Label m n => if l.1 = .success j then 1 else 0) 1
        (root Eset U k family query sat) := by
  unfold fOut
  congr 1
  funext l
  obtain ⟨o, st⟩ := l
  cases o <;> simp [isSuccess, succW]

end TheoremP.Mobius.Leaves
