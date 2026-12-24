module

public import TheoremP.Triangular
public import TheoremP.Functional
public import TheoremP.Count
public import TheoremP.CitedOrdering
public import TheoremP.CitedStraightening
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# The two-sided layer estimate (paper Theorem 4.1; notes PHP-ODD §3)

* `layer_upper` (Theorem 4.1(a)) is the straightening bound (Izgarshev §4.1), **proved** as
  `straightening_holds` (`CitedStraightening.lean`); it no longer needs `CitedInputs`.
* `layer_lower` (Theorem 4.1(b)) is **proved** from:
  - Riis's designs (`CitedInputs.riis`), turned into design functionals (`design_exists`);
  - Lemmas 4.5–4.6 for any block decomposition (`Functional.lean`);
  - the triangular criterion (`Triangular.lean`);
  - `PairingData`: the good standard pairs, the block decompositions they induce, the products
    `P_{A',C'}`, and the triangular pairing (`pairing_data`).  Built in `Tableau.lean` with
    paper Lemma 4.7 proved, from Izgarshev's ordering (§4.4, proved as `izgarshevOrder` in `CitedOrdering.lean`), and
    the count of good pairs (`Count.lean`).  `layer_lower` has no `sorry`.

Written by the Lean thread "Formalize Theorem P in Lean" (account 3), 21 Dec 2026.
-/

noncomputable section
open Classical Module

namespace TheoremP
open Matching Functional

/-- **Theorem 4.1(a)**: the upper layer bound, Izgarshev §4.1, proved in
`CitedStraightening.lean`. -/
theorem layer_upper (p : ℕ) [Fact p.Prime] {n a j t : ℕ} (ha : 1 ≤ a)
    (hjt : j ≤ t) (htn : t ≤ n) : layerDim p (n + p ^ a) n j t ≤ h n (p ^ a) j :=
  straightening_holds p n a j t ha hjt htn

/-- Riis's design as a functional, on any board of the right shape. -/
theorem design_exists (H : CitedInputs) (p : ℕ) [Fact p.Prime] {a ms ns : ℕ} (ha : 1 ≤ a)
    (hms : ms = ns + p ^ a) (hns : 2 * (p ^ a - 1) ≤ ns) :
    ∃ φ : Alg (ZMod p) ms ns →ₗ[ZMod p] ZMod p,
      φ (bas (ZMod p) ∅) = 1 ∧ Functional.Design φ (p ^ a - 1) := by
  subst hms
  have hnot := H.riis p a ns ha hns
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot
    (Module.Projective.of_free)
  refine ⟨(f (bas (ZMod p) ∅))⁻¹ • f, by simp [hf], ?_⟩
  intro P w hm hc hfree
  have hmem : rho (ZMod p) P w ∈ R (ZMod p) (m := ns + p ^ a) (n := ns) (p ^ a - 1) :=
    Submodule.subset_span ⟨P, w, hm, hc, hfree, rfl⟩
  have : f (rho (ZMod p) P w) = 0 := by
    have := Submodule.mem_map_of_mem (f := f) hmem
    rw [hmap] at this; exact (Submodule.mem_bot _).mp this
  simp [this]

/-- The combinatorial data of paper §4.2 at layer `j` on the `(n+B) × n` board, `B = p^a`:
an index set (the good standard pairs) of size `h_j^{good}`, ordered; for each index a block
decomposition of layer `j` whose spare board is `(s + B) × s` with `s ≥ 2(B − 1)`; vectors
`P_i ∈ A_j`; and a pairing that is triangular with nonzero diagonal for every choice of
normalised design on the spare boards (only `φ(∅)` matters: Lemma 4.5 puts no edge of a
`j`-matching in the spare board). -/
structure PairingData (p n a j : ℕ) [Fact p.Prime] where
  ι : Type
  [fin : Fintype ι]
  [ord : LinearOrder ι]
  card : Fintype.card ι = hGood n (p ^ a) (2 * (p ^ a - 1)) j
  β : ι → Blocks (n + p ^ a) n
  layer : ∀ i, (β i).layer = j
  ms : ∀ i, (β i).ms = (β i).ns + p ^ a
  ns : ∀ i, 2 * (p ^ a - 1) ≤ (β i).ns
  P : ι → Alg (ZMod p) (n + p ^ a) n
  mem : ∀ i, P i ∈ A (ZMod p) j
  tri : ∀ φ : (i : ι) → (Alg (ZMod p) (β i).ms (β i).ns →ₗ[ZMod p] ZMod p),
    (∀ i, φ i (bas (ZMod p) ∅) = 1) →
      (∀ i, (β i).D (φ i) (P i) ≠ 0) ∧ ∀ k i, (β k).D (φ k) (P i) ≠ 0 → k ≤ i

attribute [instance] PairingData.fin PairingData.ord

/-- The number of good standard pairs equals `h_j^{good}` (`Count.lean`: lattice words with
row lengths `μ` are counted by the branching rule `numSYT μ`, and good pairs split by shape). -/
theorem card_goodPair (B : ℕ) {n j : ℕ} (hjn : j ≤ n) :
    Fintype.card (Tableau.GoodPair n B j) = hGood n B (2 * (B - 1)) j :=
  Count.card_goodPair' B hjn

/-- The pairing data, from the tableau combinatorics (`Tableau.lean`: blocks, products,
Lemma 4.7 proved), Izgarshev's order (cited) and the count of good pairs. -/
theorem pairing_data (hI : IzgarshevOrder) (p : ℕ) [hp : Fact p.Prime] {n a j : ℕ}
    (ha : 1 ≤ a) (hjn : j ≤ n) : Nonempty (PairingData p n a j) := by
  refine ⟨{
    ι := Tableau.GoodPair n (p ^ a) j
    card := card_goodPair (p ^ a) hjn
    β := fun i => i.blocks
    layer := fun i => i.blocks_layer
    ms := fun i => i.blocks_ms_eq
    ns := fun i => i.blocks_ns_ge
    P := fun i => i.P (ZMod p)
    mem := fun i => i.P_mem (ZMod p)
    tri := ?_ }⟩
  intro φ hφ
  refine ⟨fun i => by rw [i.D_P_self (φ i) (hφ i)]; exact one_ne_zero, fun k i h => ?_⟩
  by_cases hki : k = i
  · exact le_of_eq hki
  · exact le_of_lt (Tableau.GoodPair.lt_iff_key.mpr
      (hI p a n j hp.out ha k i hki (i.support_of_ne k (φ k) h)))

/-- **Theorem 4.1(b)**: the lower layer bound over `F_p` with `B = p^a`,
`s₀ = 2(B − 1)`, whenever `t − j ≤ B − 1`. -/
theorem layer_lower (H : CitedInputs) (p : ℕ) [Fact p.Prime] {n a j t : ℕ} (ha : 1 ≤ a)
    (hjt : j ≤ t) (htn : t ≤ n) (hgap : t - j ≤ p ^ a - 1) :
    hGood n (p ^ a) (2 * (p ^ a - 1)) j ≤ layerDim p (n + p ^ a) n j t := by
  obtain ⟨Dt⟩ := pairing_data izgarshevOrder p ha (hjt.trans htn)
  choose φ hφ1 hφD using fun i => design_exists H p ha (Dt.ms i) (Dt.ns i)
  obtain ⟨hdiag, htri⟩ := Dt.tri φ hφ1
  rw [← Dt.card]
  refine card_le_layerDim p (fun i => (Dt.β i).D (φ i)) Dt.P Dt.mem ?_ hdiag htri
  intro k
  have hR : R (ZMod p) t ≤ LinearMap.ker ((Dt.β k).D (φ k)) :=
    Blocks.annihilate (φ k) (hφD k) (by rw [Dt.layer k]; omega)
  unfold below
  split_ifs with h0
  · exact hR
  · exact sup_le (Blocks.vanish_below (φ k) (j - 1) (by rw [Dt.layer k]; omega)) hR

end TheoremP
