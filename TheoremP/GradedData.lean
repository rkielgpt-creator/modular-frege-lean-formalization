module

public import TheoremP.GradedParameters
public import TheoremP.GradedSystem

@[expose] public section

/-!
# From the tilted matching bounds to integral dimensions

The base is measured by the image of A_K modulo R_{K+D}.  The loss
between any intermediate level and the final one is the gap of the
intersection of that intermediate space with the final relation space.
-/

noncomputable section
namespace TheoremP.Graded
open RankApprox Matching Module

lemma matching_gap (p : ℕ) [Fact p.Prime] (m n s t : ℕ) :
    gap (A (ZMod p) (m := m) (n := n) s) (R (ZMod p) t) = qDim p m n s t := by
  have he := finrank_map_mkQ_add (A (ZMod p) (m := m) (n := n) s) (R (ZMod p) t)
  unfold qDim gap
  omega

lemma matching_loss (p : ℕ) [Fact p.Prime] (m n s t : ℕ) (hst : s ≤ t) :
    gap (A (ZMod p) (m := m) (n := n) s ⊓ R (ZMod p) t) (R (ZMod p) s) =
      kerDim p m n s t := by
  have he := gap_step (W := A (ZMod p) (m := m) (n := n) s)
    (B := R (ZMod p) t) (C := R (ZMod p) s)
  rw [inf_eq_right.mpr (R_mono hst), matching_gap, matching_gap] at he
  unfold kerDim
  omega

theorem graded_data (p : ℕ) [Fact p.Prime] (a D η S : ℕ)
    (hη : 1 ≤ η) (hD : 16*η ≤ D) (hB : 65536*D ≤ p^a)
    (hlog : 65536*(η:ℝ)*Real.log (2*((p^a : ℕ) : ℝ)) ≤ ((p^a : ℕ) : ℝ))
    (hS : 65536*(η:ℝ)*Real.log (2*((S:ℝ)+1)) ≤ ((p^a : ℕ) : ℝ)) :
    let b := p^a
    let n := 2*(16384*b*η^2)^2
    ∃ K H κ : ℕ, 100000*(S+1)^6*κ ≤ H ∧
      ∀ {σ : Type} (E : System p σ (Alg (ZMod p) (n+b) n)),
      (∀ s, E.A s = A (ZMod p) (K+s)) →
      (∀ s, E.R s = R (ZMod p) (K+s)) → Control E D η H κ := by
  intro b n
  obtain ⟨K, _, hH, hbase, htop, hloss⟩ :=
    graded_caps p a D η S hη hD hB hlog hS
  let H := HH n b K
  let L := 100000*(S+1)^6
  have hL : 0 < L := by unfold L; positivity
  refine ⟨K,H,H/L,Nat.mul_div_le _ _,?_⟩
  intro σ E hA hR
  refine ⟨hH,?_,?_,?_⟩
  · rw [hA,hR,Nat.add_zero,matching_gap]
    have hb : (9:ℝ)*HH n b K ≤ 10*(qDim p (n+b) n K (K+D):ℝ) := by
      linarith only [hbase]
    exact_mod_cast hb
  · rw [hA,hR,matching_gap]
    have ht : (5:ℝ)*qDim p (n+b) n (K+η) (K+η) ≤ 6*(HH n b K:ℝ) := by
      linarith only [htop]
    exact_mod_cast ht
  · intro s hs
    rw [hA,hR,hR, matching_loss p _ _ _ _ (by omega), Nat.le_div_iff_mul_le hL]
    have he := (le_div_iff₀ (by positivity)).mp (hloss s hs)
    unfold L H
    exact_mod_cast he

end TheoremP.Graded
