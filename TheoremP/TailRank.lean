module

public import TheoremP.GradedMain

@[expose] public section
/-! Simultaneous tail costs by rank packing and one common relabelling. -/
noncomputable section
namespace TheoremP.Graded.Tail
open RankApprox Module LinearMap Submodule Finset Classical
variable {p : ℕ} [Fact p.Prime] {V J : Type}
 [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]

theorem split_rank (W B : Submodule (ZMod p) V) (X : V →ₗ[ZMod p] V)
    (hx : ∀ v, X (X v) = X v) :
    gap W (B.comap X) = gap (W.map X) (B.comap X) := by
  have eq : LinearMap.ker (B.mkQ.comp X) = B.comap X := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have he : (B.mkQ.comp X).comp X = B.mkQ.comp X := by
    ext v
    simp [hx]
  rw [← eq,← rk_as_gap,← rk_as_gap,rk,rk,← Submodule.map_comp,he]

theorem packet (W A R B : Submodule (ZMod p) V) (X : J → V →ₗ[ZMod p] V)
    (hA : ∀ i, W.map (X i) ≤ A)
    (hR : ∀ i, R ≤ B.comap (X i))
    (hx : ∀ i v, X i (X i v) = X i v)
    (ho : ∀ i j, i ≠ j → ∀ v, X i (X j v) = 0) (s : Finset J) :
    (∑ i ∈ s, gap W (B.comap (X i))) ≤ gap A R := by
  let C := fun i => B.comap (X i)
  have step (u : Finset J) : (∑ i ∈ u, gap W (C i)) ≤ gap A (⨅ i ∈ u, C i) := by
    induction u using Finset.induction_on with
    | empty => rw [sum_empty]; omega
    | insert i u hi ih =>
      rw [sum_insert hi,Finset.iInf_insert,inf_comm,gap_step,add_comm (gap W _)]
      apply Nat.add_le_add ih
      change gap W (B.comap (X i)) ≤ _
      rw [split_rank W B _ (hx i)]
      apply gap_mono
      refine le_inf (hA i) (le_iInf fun j => le_iInf fun hj => ?_)
      rintro _ ⟨v,_,rfl⟩
      change X j (X i v) ∈ B
      rw [ho j i (by rintro rfl; contradiction)]
      exact B.zero_mem
  have le : R ≤ ⨅ i ∈ s, C i := le_iInf fun i => le_iInf fun _ => hR i
  exact (step s).trans (Nat.sub_le_sub_left (Submodule.finrank_mono (inf_le_inf_left A le)) _)

theorem graded_packet {σ : Type} (E : System p σ V) {j : ℕ} (X : J → ModFrege.Poly p σ)
    (hd : ∀ i, (X i).totalDegree ≤ j)
    (hx : ∀ i v, E.ev (X i) (E.ev (X i) v) = E.ev (X i) v)
    (ho : ∀ i l, i ≠ l → ∀ v, E.ev (X i) (E.ev (X l) v) = 0) (s : Finset J) :
    (∑ i ∈ s, gap (E.A 0) ((E.R (2*j)).comap (E.ev (X i)))) ≤ gap (E.A j) (E.R j) := by
  refine packet _ _ _ _ _ ?_ ?_ hx ho s
  · rintro i _ ⟨v,hv,rfl⟩
    simpa using E.raiseA (hd i) hv
  · intro i v hv
    change E.ev (X i) v ∈ E.R (2*j)
    rw [two_mul]
    exact E.raiseR (hd i) hv
end TheoremP.Graded.Tail
