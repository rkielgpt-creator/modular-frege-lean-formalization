module

public import TheoremP.LocalComplete

@[expose] public section
/-! The scale R^(d−1) for a base at depth two. A conditional theorem.
The remaining hypothesis Low is on the actual gates, not on rewritten proofs. -/
noncomputable section
namespace TheoremP.Graded.LocalGate
open RankApprox ModFrege MvPolynomial Module Finset Classical
variable {p d r t L η Δ H κ : ℕ} [Fact p.Prime] {σ V ι : Type}
  [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
  [Fintype ι] {E : System p σ V} {W Z S : Submodule (ZMod p) V}

theorem depth_two_suffices (G : Net p σ ι d)
    (hd : 2 ≤ d) (hL : 1 ≤ L)
    (ht : t = 6*(r+1)) (hη : η = L*(rate p t)^(d-2))
    (hΔ : Δ = L*(rate p t)^(d-1))
    (hs : Fintype.card ι ≤ 2^r)
    (hc : Control E (16*Δ) η H κ) (win : GoodWindow E (16*Δ) η H W Z)
    (hκ : 100000*(2^r+1)^6*κ ≤ H)
    (htail : 100*gap W S ≤ H)
    (A : ι → Poly p σ)
    (low : Low G E W S t (limitCost r (finrank (ZMod p) W) κ) Δ 2 (L*rate p t) A)
    {F : CNF σ} (inp : E.Input F) : ¬ Refutation G F := by
  let R := rate p t
  have hr : 1 ≤ R := positive (by omega) p
  let scale := fun i : ℕ => L*R^(max 1 (i-1))
  have hmono : Monotone scale := by
    intro i j hij
    exact Nat.mul_le_mul_left L (Nat.pow_le_pow_right hr (by omega))
  have hpos (i : ℕ) : 1 ≤ scale i :=
    Nat.mul_pos hL (pow_pos hr _)
  have top : scale d = Δ := by
    unfold scale
    rw [max_eq_right (by omega),hΔ]
  have base (j : ℕ) (hj : j ≤ 2) : L*rate p t ≤ scale j := by
    unfold scale
    rw [max_eq_left (by omega),pow_one]
  have step (j : ℕ) (hj : 2 < j) (hle : j ≤ d) :
      scale (j-1) ≤ η ∧ rate p t * scale (j-1) ≤ scale j := by
    refine ⟨?_,?_⟩
    · rw [hη]
      exact Nat.mul_le_mul_left L (Nat.pow_le_pow_right hr (by omega))
    · change R * (L * R ^ max 1 (j-1-1)) ≤ L * R ^ max 1 (j-1)
      rw [show max 1 (j-1) = max 1 (j-1-1)+1 by omega,pow_succ]
      exact le_of_eq (by ring)
  have fit : η ≤ Δ := by
    rw [hη,hΔ]
    exact Nat.mul_le_mul_left L (Nat.pow_le_pow_right hr (by omega))
  obtain ⟨M,hm,hcost⟩ := complete G hs hc win ht rfl le_rfl fit scale hmono hpos top.le
    base step A low
  apply no_refutation G hc win ((hpos _).trans top.le) le_rfl hs hκ M _ _ inp
  · rwa [hm]
  · rw [ht] at hcost
    exact hcost

end TheoremP.Graded.LocalGate
