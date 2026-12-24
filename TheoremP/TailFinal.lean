module

public import TheoremP.TailCaps
public import TheoremP.TailDirect

@[expose] public section
/-! The optimizer, the original control estimates and a fixed-labelling
tail subspace of prescribed codimension, on the same matching board. -/
noncomputable section
namespace TheoremP.Graded.Tail
open RankApprox Module LinearMap Submodule Finset Classical Matching

theorem controlled_tail (p : ℕ) [Fact p.Prime] (a D η S : ℕ)
    (hη : 1 ≤ η) (hD : 16*η ≤ D) (hB : 65536*D ≤ p^a)
    (hlog : 65536*(η:ℝ)*Real.log (2*((p^a : ℕ) : ℝ)) ≤ ((p^a : ℕ) : ℝ))
    (hS : 65536*(η:ℝ)*Real.log (2*((S:ℝ)+1)) ≤ ((p^a : ℕ) : ℝ)) :
    let b := p^a
    let n := 2*(16384*b*η^2)^2
    ∃ K H κ : ℕ, K+D ≤ n ∧ 100000*(S+1)^6*κ ≤ H ∧
      (∀ {σ : Type} (E : System p σ (Alg (ZMod p) (n+b) n)),
      (∀ s, E.A s = A (ZMod p) (K+s)) →
      (∀ s, E.R s = R (ZMod p) (K+s)) → Control E D η H κ) ∧
      ∀ (W : Submodule (ZMod p) (Alg (ZMod p) (n+b) n)),
        W ≤ A (ZMod p) K → ∀ F : Finset (Finset (Matching.E (n+b) n)),
        (∀ X ∈ F, IsMatching X ∧ 2*X.card ≤ D) → weightSum F ≤ 1/100 →
        ∃ T : Submodule (ZMod p) (Alg (ZMod p) (n+b) n), 100 * gap W T ≤ H ∧
          ∀ v ∈ T, ∀ X ∈ F, mulSet X v ∈ R (ZMod p) (K+2*X.card) := by
  intro b n
  obtain ⟨K,H,κ,hKD,hc,hctl,hscale⟩ := all_scales p a D η S hη hD hB hlog hS
  refine ⟨K,H,κ,hKD,hc,hctl,?_⟩
  intro W hw F hf hwf
  have hd : D ≤ n := Nat.le_trans (Nat.le_add_left _ _) hKD
  let T := ⨅ X ∈ F, dropTail p K X
  have hx := tail_direct p K hw F (H:=H) (by omega) hη (by positivity)
    (fun X hX => ⟨(hf X hX).1,(hf X hX).2.trans hd⟩)
    (fun X hX => hscale X.card (by have := (hf X hX).2; omega))
  refine ⟨T,?_,?_⟩
  · have h1 := hx.trans (mul_le_mul_of_nonneg_left hwf (Nat.cast_nonneg H))
    have h2 : 100 * (gap W T : ℝ) ≤ H := by change (gap W T : ℝ) ≤ _ at h1; linarith only [h1]
    exact_mod_cast h2
  · intro v hv X hX
    exact (show T ≤ dropTail p K X from iInf_le_of_le X (iInf_le _ hX)) hv

end TheoremP.Graded.Tail
