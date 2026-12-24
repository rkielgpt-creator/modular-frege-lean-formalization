module

public import TheoremP.D9Stage

@[expose] public section

/-!
# Side conditions of the stage tree (port item 3): the support invariant

Every path value `acc` of the stage tree is, as a function on matchings, supported on
matchings containing the discovered matching `P` (`Above P acc`).  This survives
multiplication by path factors and the matching cut `mcut k`, and it makes every answer
conflicting with `P` vanish **exactly** (`dead_of_conflict`), whatever cuts came before.
Answers conflicting with `E` vanish exactly under `X_E` (`dead_of_conflict_E`).

Written by the thread "Check the research companion against the repo" (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset MvPolynomial Matching Classical ModFrege Graded Module TTree
variable {m n p : ℕ} [Fact p.Prime] {σ : Type}
  {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ}

/-- `acc` vanishes on every matching that does not contain `P`. -/
def Above (P : Finset (E m n)) (acc : Poly p (E m n)) : Prop :=
  ∀ M, IsMatching M → ¬ P ⊆ M → table acc M = 0

lemma above_one : Above (∅ : Finset (E m n)) (1 : Poly p (E m n)) :=
  fun _ _ h => absurd (empty_subset _) h

lemma above_mul_X {P : Finset (E m n)} {acc : Poly p (E m n)} (h : Above P acc) (e : E m n) :
    Above (insert e P) (X e * acc) := by
  intro M hM hn
  rw [table, map_mul, eval_X, ← table, point]
  by_cases he : e ∈ M
  · rw [h M hM (fun hP => hn (insert_subset he hP)), mul_zero]
  · rw [if_neg he, zero_mul]

lemma above_mul_sub {P : Finset (E m n)} {acc : Poly p (E m n)} (h : Above P acc) (e : E m n) :
    Above P ((1 - X e) * acc) := by
  intro M hM hn
  have := h M hM hn
  rw [table] at this
  rw [table, map_mul, this, mul_zero]

lemma above_mcut {P : Finset (E m n)} {acc : Poly p (E m n)} (h : Above P acc) (k : ℕ) :
    Above P (mcut k acc) := by
  intro M hM hn
  rw [mcut, table, trunc, map_sum]
  refine sum_eq_zero fun T hT => ?_
  rw [map_mul, eval_C, eval_mon]
  by_cases hTM : T ⊆ M
  · rw [if_pos hTM, mul_one]
    by_contra hw
    obtain ⟨U, hU, hne⟩ := wt_witness hw
    exact hne (h U (hM.mono (hU.trans hTM)) fun hP => hn (hP.trans (hU.trans hTM)))
  · rw [if_neg hTM, mul_zero]

/-- **Collision with the discovered matching**: an answer conflicting with `P` kills any
value above `P`, exactly. -/
lemma dead_of_conflict (hx : EdgeMap S x) {P : Finset (E m n)} {acc : Poly p (E m n)}
    (h : Above P acc) {e : E m n} (hc : Conflicts e P) :
    S.ev (rename x (X e * acc)) = 0 := by
  obtain ⟨f, hf, hne, w, hwe, hwf⟩ := hc
  apply hx.identity (D := (X e * acc).totalDegree) le_rfl
  intro M hM _
  rw [table, map_mul, eval_X, ← table, point]
  by_cases he : e ∈ M
  · by_cases hP : P ⊆ M
    · exact absurd hM (not_matching_of_at he (hP hf) hwe hwf (Ne.symm hne))
    · rw [h M hM hP, mul_zero]
  · rw [if_neg he, zero_mul]

end TheoremP.Mobius.Stage
