module

public import TheoremP.Matching
public import TheoremP.Tableau
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

/-!
# The cited inputs of Theorem P, as named hypotheses

Every result Theorem P takes from outside work and does not re-prove is stated here as
a `Prop`, and the main theorem assumes the bundle `CitedInputs`.  Nothing here is an
`axiom`; `#print axioms TheoremP.theoremP` therefore lists only Lean's standard axioms
(plus `sorryAx` while our own lemmas are open), and the cited inputs show up as
explicit hypotheses of the theorem.

| Field | Source | Paper |
|---|---|---|
| `riis` | Riis, Zenodo 23965838, Lemma 14.1 and §14.4 | Theorem 4.4 |
| `plancherel` | Izgarshev §5 (real-valued, characteristic-free) | Proposition 5.1 |

Izgarshev §4.1 (straightening, paper Proposition 4.2) is **not** cited: `Straightening`
below is the statement, and `straightening_holds` (`CitedStraightening.lean`) proves it over
every `F_p`, for `B = p^a`.

Izgarshev §4.4 (the triangular order, paper Proposition 4.8) is **not** cited: `IzgarshevOrder`
below is the statement, and `izgarshevOrder` (`CitedOrdering.lean`) proves it.

Izgarshev §6 (caps, paper Proposition 5.3) is **not** cited either: `Caps` below is
the statement, and `caps_of_cited` (`CapsProof.lean`) proves it from `straightening_holds`
(through `layer_upper`), `riis` (through `layer_lower`) and `plancherel`.

Xiao's Proposition 3.2 is **not** cited: it is Xiao's Lean theorem `ModFrege.lower`, and
Proposition W (`PropW.lean`) is proved on top of it.

Written by the Lean thread "Formalize Theorem P in Lean" (account 3), 21 Dec 2026.
-/

noncomputable section
namespace TheoremP
open Matching Module Classical

/-! ## Standard Young tableaux and the layer counts `h_j` -/

/-- Number of standard Young tableaux of the shape with the given row lengths (weakly
decreasing, positive), by the branching rule: remove a corner in every possible way. -/
def sytAux : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | k + 1, μ =>
    if μ.sum = 0 then 1 else
    ∑ i : Fin μ.length,
      if μ.getD (i + 1) 0 < μ[i] then sytAux k ((μ.set i (μ[i] - 1)).filter (· ≠ 0)) else 0

/-- Each step removes one cell, so `μ.sum` steps of fuel suffice. -/
def numSYT (μ : List ℕ) : ℕ := sytAux μ.sum μ

/-- The row lengths of a partition, largest first. -/
def prows {j : ℕ} (q : Nat.Partition j) : List ℕ :=
  q.parts.sort (· ≥ ·)

/-- The largest part (`0` for the empty partition). -/
def pfirst {j : ℕ} (q : Nat.Partition j) : ℕ := (prows q).headD 0

/-- `h_j` on an `(n+B) × n` board: `∑_{λ ⊢ j, λ₁ ≤ r} f^{(r+B,λ)} f^{(r,λ)}`, `r = n − j`. -/
def h (n B j : ℕ) : ℕ :=
  ∑ q : Nat.Partition j, if pfirst q ≤ n - j then
    numSYT ((n - j + B) :: prows q) * numSYT ((n - j) :: prows q) else 0

/-- `h_j^{good}`: the same sum over the shapes with `r − λ₁ ≥ s₀`. -/
def hGood (n B s₀ j : ℕ) : ℕ :=
  ∑ q : Nat.Partition j, if pfirst q + s₀ ≤ n - j ∧ j ≤ n then
    numSYT ((n - j + B) :: prows q) * numSYT ((n - j) :: prows q) else 0

/-! ## Layers of the matching quotient -/

/-- `dim I_{j,t} / I_{j−1,t}` in `Q_t = A_t / R_t` over `ZMod p`, on the `m × n` board.
`I_{j,t}` is the image of `A_j`, so the layer dimension is
`dim (A_j + R_t) − dim (A_{j−1} + R_t)` (with `A_{−1} = 0`). -/
def layerDim (p m n j t : ℕ) : ℕ :=
  finrank (ZMod p) ↥(A (ZMod p) (m := m) (n := n) j ⊔ R (ZMod p) t) -
    (if j = 0 then finrank (ZMod p) ↥(R (ZMod p) (m := m) (n := n) t)
     else finrank (ZMod p) ↥(A (ZMod p) (m := m) (n := n) (j - 1) ⊔ R (ZMod p) t))

/-! ## The cited statements -/

/-- **Riis, Lemma 14.1 and §14.4** (Zenodo 23965838), in the form used in paper Theorem 4.4.
For a prime `p`, `B = p^a` and `s ≥ 2(B − 1)`, the `(s+B) × s` board carries a normalised
design of degree `B − 1` over `F_p`; equivalently (over a field) the empty matching is
not in the span of the relations with `|M| < B − 1`, i.e. `[∅] ≠ 0` in `Q_{B−1}`. -/
def RiisDesign : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a s : ℕ), 1 ≤ a → 2 * (p ^ a - 1) ≤ s →
    bas (ZMod p) (∅ : Finset (E (s + p ^ a) s)) ∉ R (ZMod p) (p ^ a - 1)

/-- **Izgarshev §4.1 (straightening)**, over every `F_p` (paper Proposition 4.2 and
Theorem 4.1(a)): `dim I_{j,t}/I_{j−1,t} ≤ h_j`.  Stated only for `B = p^a`, the only
case Theorem P uses (the source claims it for every `B`). -/
def Straightening : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n a j t : ℕ), 1 ≤ a → j ≤ t → t ≤ n →
    layerDim p (n + p ^ a) n j t ≤ h n (p ^ a) j

/-- **Izgarshev §5 (tilted Plancherel, exceptional mass)** with our parameters (paper
Proposition 5.1; notes PHP-ODD §4).  Fix `γ < α`, `α + γ < β < κ = 1/2 − 3α`.  With
`D = ⌊N^γ⌋`, `τ = N^{−α}`, `L = ⌈N^β⌉`, `B` the least power of `p` above `L + D`, and
`s₀ = 2(B − 1)`, there are `c > 0` and `N₀` such that for every `N ≥ N₀` some `n` with
`N/4 ≤ n ≤ 3N/4` has
`∑_j e^{−τj}(h_j − h_j^{good}) ≤ exp(−c N^κ) ∑_j e^{−τj} h_j`. -/
def Plancherel : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (γ α β : ℝ), 0 < γ → γ < α → α + γ < β → β < 1/2 - 3 * α →
    ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀,
      let D := ⌊(N : ℝ) ^ γ⌋₊
      let τ := (N : ℝ) ^ (-α)
      let L := ⌈(N : ℝ) ^ β⌉₊
      let B := p ^ Nat.find (⟨L + D, Nat.lt_pow_self (Fact.out : p.Prime).one_lt⟩ : ∃ k, L + D < p ^ k)
      ∃ n : ℕ, N ≤ 4 * n ∧ 4 * n ≤ 3 * N ∧
        ∑ j ∈ Finset.range (n + 1), Real.exp (-τ * j) * ((h n B j : ℝ) - hGood n B (2 * (B - 1)) j)
          ≤ Real.exp (-c * (N : ℝ) ^ (1/2 - 3 * α)) *
            ∑ j ∈ Finset.range (n + 1), Real.exp (-τ * j) * (h n B j : ℝ)

/-- **Izgarshev §4.4** (Zenodo 25365736; no longer a cited input, proved as `izgarshevOrder` in
`CitedOrdering.lean`), in the form used in paper Proposition 4.8: on the good
standard pairs of layer `j` of the `(n+B) × n` board, `B = p^a`, the support relation of
Lemma 4.7 (`Tableau.GoodPair.Support`) is compatible with Izgarshev's order
(`Tableau.GoodPair.key`: shapes in decreasing lexicographic order, then row words in
increasing order).  Machine-tested with no failure in `checks/ordering_check.py`
(41 cases, `B ∈ {2, 3, 4}`, `n ≤ 10`). -/
def IzgarshevOrder : Prop :=
  ∀ (p a n j : ℕ), p.Prime → 1 ≤ a → ∀ k i : Tableau.GoodPair n (p ^ a) j,
    k ≠ i → Tableau.GoodPair.Support k i → k.key < i.key

/-! ## Izgarshev §6 (caps) -/

/-- `dim I_{s,t}`: the dimension of the image of `A_s` in `Q_t = 𝓜/R_t` over `ZMod p`, on
the `m × n` board.  `dim Q_t = qDim p m n t t`. -/
def qDim (p m n s t : ℕ) : ℕ :=
  finrank (ZMod p) ↥((A (ZMod p) (m := m) (n := n) s).map (R (ZMod p) t).mkQ)

/-- `dim ker(ι_s : Q_s → Q_t) = dim Q_s − dim I_{s,t}` (`ι_s` maps `Q_s` onto `I_{s,t}`). -/
def kerDim (p m n s t : ℕ) : ℕ := qDim p m n s s - qDim p m n s t

/-- `H(k) = ∑_{j ≤ k} h_j`. -/
def HH (n B k : ℕ) : ℕ := ∑ j ∈ Finset.range (k + 1), h n B j

/-- The least power of `p` above `L + D` (the `B` of `Plancherel`). -/
def capB (p L D : ℕ) [Fact p.Prime] : ℕ :=
  p ^ Nat.find (⟨L + D, Nat.lt_pow_self (Fact.out : p.Prime).one_lt⟩ : ∃ k, L + D < p ^ k)

/-- **Izgarshev §6, (9)–(11) (caps; paper Proposition 5.3)**: no longer a cited input,
proved as `caps_of_cited` in `CapsProof.lean`.  Stated with the parameters of
`Plancherel` and the same choice of `n` (paper §5).  Let `K ≤ n` maximise `e^{−τk} H(k)`,
`H^* = H(K)` and `M = K + D`.  Then `M ≤ n` and, for `K ≤ s ≤ M`,
`dim I_{s,M} ≥ H(s) − δH^*`, `dim ker ι_s ≤ δH^*`, and `dim Q_M ≤ e^{τD} H^*`, with
`δ ≤ exp(−c N^{β−α})` (paper: `δ = e^{−τL} + (n+1)e^{τD − cN^κ}`).

The proof follows the source: Theorem 4.1 (both bounds, the lower one on the layers
`K − L ≤ j ≤ s`, allowed since `M − j ≤ D + L < B`) and Proposition 5.1, by linear
algebra over any field (`caps_finite`), then the asymptotics (`eventually_caps`).  The
finite part was also tested on small boards in `checks/falsify_cited.py --caps`. -/
def Caps : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (γ α β : ℝ), 0 < γ → γ < α → α + γ < β → β < 1/2 - 3 * α →
    ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀,
      let D := ⌊(N : ℝ) ^ γ⌋₊
      let τ := (N : ℝ) ^ (-α)
      let L := ⌈(N : ℝ) ^ β⌉₊
      let B := capB p L D
      let δ := Real.exp (-c * (N : ℝ) ^ (β - α))
      ∃ n : ℕ, N ≤ 4 * n ∧ 4 * n ≤ 3 * N ∧ ∃ K : ℕ, K + D ≤ n ∧
        (∀ k ≤ n, Real.exp (-τ * k) * HH n B k ≤ Real.exp (-τ * K) * HH n B K) ∧
        (∀ s, K ≤ s → s ≤ K + D →
          (HH n B s : ℝ) - δ * HH n B K ≤ qDim p (n + B) n s (K + D) ∧
          (kerDim p (n + B) n s (K + D) : ℝ) ≤ δ * HH n B K) ∧
        (qDim p (n + B) n (K + D) (K + D) : ℝ) ≤ Real.exp (τ * D) * HH n B K

/-- The bundle of cited inputs. -/
structure CitedInputs : Prop where
  riis : RiisDesign
  plancherel : Plancherel

end TheoremP
