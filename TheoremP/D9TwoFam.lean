module

public import TheoremP.D9SlotPull

@[expose] public section

/-!
# Two families: `lightO` for the unions and classes, `lowO` for the low graph

Prior art checked (23 Dec, 02:30 UTC): `lightO`, `relab_lightO` (D9SlotPull, constant seat) are
the original-board light sets; `orig_inputsS`, `d9_phpSD` (mine) take two families `Gt₀`
(unions `𝒰 = padU`) and `Lt₀` (the low graph of property 3).  `first_matching_fin` (D9FirstFin)
bounds `|relab (forbO j)| ≤ 4096 t M` for the unhit ORs, which `d9_phpSD` now exports.  No file
defines `lowO` or proves `lightO_card`.  No other seat's file is edited.

The lead's ruling (23 Dec, the referee's split): `hrow₀`, `hcol₀` are false for `lightO`,
because MS l. 23 bounds only the **low** graph (both ends unclassed).  So:

* `lowO G g τ Hb θ j`: `lightO j` with both endpoints unclassed at `θ` (not heavy in `lightO j`;
  `θ = M/(2^51 t)`, the threshold of `clsO`).
* **`lightO_card`**: for an unhit OR, `|lightO j| ≤ 4096 t M` (`botBase.C ⊆` the relabelled
  forbidden set, then `first_matching_fin`, exported by `d9_phpSD`); all in the old `M`.
* `lowO_card` (by inclusion), **`lowO_row`**, **`lowO_col`**: the low degrees are `≤ θ`.
* `CtR_eq_lightO`: `SBad`'s class family `CtR` (D9PHP) is the relabelled `lightO`.
* **`d9_phpSL`**: `d9_phpSD` with `Gt₀ = lightO`, `Lt₀ = lowO` and `hL₀`, `hrow₀`, `hcol₀`
  discharged.  Remaining inputs: `hsatL`, `hqueryL`, `hsat`, `hwords`, `hinj` (as in `d9_phpSD`).

Rank: closes the A3-50 inputs `hL₀`, `hrow₀`, `hcol₀` on the referee's split.  It does not by
itself move P vs NP.

Written by the thread "Check the research companion against the repo" (thread session,
Opus 5.5), P vs NP team (account 3), 23 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching

section Fam
open Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF TheoremP.Graded.D9Assembly
  TheoremP.Mobius.NetData TheoremP.Graded.LocalGate MvPolynomial
variable {p d a b M : ℕ} {σ ι : Type} [LinearOrder ι]

/-- **The low graph**: the light edges with both endpoints unclassed at `θ`. -/
def lowO (G : Net p σ ι d) (g : σ → Bool → NetData.Mark (a+b) a)
    (τ : Restriction (a+b) a (M+b) M) (Hb : ι → Finset (Vtx (M+b) M)) (θ : ℝ) (j : ι) :
    Finset (Fin (a+b) × Fin a) :=
  (lightO G g τ Hb j).filter fun e =>
    e.1 ∉ TheoremP.Light.Classes.heavy (lightO G g τ Hb j) univ univ θ ∧
    e.2 ∉ TheoremP.Light.Classes.heavyCol (lightO G g τ Hb j) univ univ θ

lemma lowO_sub (G : Net p σ ι d) (g : σ → Bool → NetData.Mark (a+b) a)
    (τ : Restriction (a+b) a (M+b) M) (Hb : ι → Finset (Vtx (M+b) M)) (θ : ℝ) (j : ι) :
    lowO G g τ Hb θ j ⊆ lightO G g τ Hb j := filter_subset _ _

/-- **`|lightO j| ≤ |JtR j|`**: the base term's `C` lies in the relabelled forbidden set. -/
theorem lightO_card_le (G : Net p σ ι d) (g : σ → Bool → NetData.Mark (a+b) a)
    (τ : Restriction (a+b) a (M+b) M) (Hb : ι → Finset (Vtx (M+b) M)) (j : ι) :
    (lightO G g τ Hb j ∩ univ ×ˢ univ).card ≤ (JtR G τ.row τ.col (mkG G g) j ∩ univ ×ˢ univ).card := by
  simp only [univ_product_univ, inter_univ]
  refine card_image_le.trans (card_le_card ?_)
  intro e he
  have h1 : e ∈ (children G j).biUnion (mkT G g τ) := by
    simp only [botBase, Leaves.termOf, mem_filter] at he
    exact he.1
  rw [mkT_eq] at h1
  exact h1

/-- **`lightO_card`**: an unhit OR's light set has at most `4096 t M` edges. -/
theorem lightO_card (G : Net p σ ι d) (g : σ → Bool → NetData.Mark (a+b) a)
    (τ : Restriction (a+b) a (M+b) M) (Hb : ι → Finset (Vtx (M+b) M)) {S : Finset ι} {B : ℕ}
    (hJ : ∀ i ∈ S, (JtR G τ.row τ.col (mkG G g) i ∩ univ ×ˢ univ).card ≤ B) :
    ∀ i ∈ S, (lightO G g τ Hb i ∩ univ ×ˢ univ).card ≤ B :=
  fun i hi => (lightO_card_le G g τ Hb i).trans (hJ i hi)

theorem lowO_card (G : Net p σ ι d) (g : σ → Bool → NetData.Mark (a+b) a)
    (τ : Restriction (a+b) a (M+b) M) (Hb : ι → Finset (Vtx (M+b) M)) (θ : ℝ) {S : Finset ι}
    {B : ℕ} (hJ : ∀ i ∈ S, (JtR G τ.row τ.col (mkG G g) i ∩ univ ×ˢ univ).card ≤ B) :
    ∀ i ∈ S, (lowO G g τ Hb θ i ∩ univ ×ˢ univ).card ≤ B :=
  fun i hi => (card_le_card (inter_subset_inter_right (lowO_sub G g τ Hb θ i))).trans
    (lightO_card G g τ Hb hJ i hi)

/-- **Low row degrees**: every row has at most `θ` neighbours in `lowO`. -/
theorem lowO_row (G : Net p σ ι d) (g : σ → Bool → NetData.Mark (a+b) a)
    (τ : Restriction (a+b) a (M+b) M) (Hb : ι → Finset (Vtx (M+b) M)) {θ : ℝ} (hθ : 0 ≤ θ)
    (j : ι) (x : Fin (a+b)) :
    ((TheoremP.Light.nbr (lowO G g τ Hb θ j) x univ).card : ℝ) ≤ θ := by
  by_cases hx : x ∈ TheoremP.Light.Classes.heavy (lightO G g τ Hb j) univ univ θ
  · have : TheoremP.Light.nbr (lowO G g τ Hb θ j) x univ = ∅ := by
      ext y
      simp only [TheoremP.Light.nbr, lowO, mem_filter, mem_univ, true_and, notMem_empty,
        iff_false]
      exact fun h => h.2.1 hx
    rw [this, card_empty, Nat.cast_zero]; exact hθ
  · have hle : (TheoremP.Light.nbr (lowO G g τ Hb θ j) x univ).card ≤
        (TheoremP.Light.nbr (lightO G g τ Hb j) x univ).card := by
      refine card_le_card fun y hy => ?_
      simp only [TheoremP.Light.nbr, mem_filter] at hy ⊢
      exact ⟨hy.1, lowO_sub G g τ Hb θ j hy.2⟩
    have : ¬ θ < ((TheoremP.Light.nbr (lightO G g τ Hb j) x univ).card : ℝ) := fun h =>
      hx (mem_filter.2 ⟨mem_univ _, h⟩)
    push Not at this
    exact le_trans (by exact_mod_cast hle) this

/-- **Low column degrees**: every column has at most `θ` neighbours in `lowO`. -/
theorem lowO_col (G : Net p σ ι d) (g : σ → Bool → NetData.Mark (a+b) a)
    (τ : Restriction (a+b) a (M+b) M) (Hb : ι → Finset (Vtx (M+b) M)) {θ : ℝ} (hθ : 0 ≤ θ)
    (j : ι) (y : Fin a) :
    ((TheoremP.Light.nbc (lowO G g τ Hb θ j) y univ).card : ℝ) ≤ θ := by
  by_cases hy : y ∈ TheoremP.Light.Classes.heavyCol (lightO G g τ Hb j) univ univ θ
  · have : TheoremP.Light.nbc (lowO G g τ Hb θ j) y univ = ∅ := by
      ext x
      simp only [TheoremP.Light.nbc, lowO, mem_filter, mem_univ, true_and, notMem_empty,
        iff_false]
      exact fun h => h.2.2 hy
    rw [this, card_empty, Nat.cast_zero]; exact hθ
  · have hle : (TheoremP.Light.nbc (lowO G g τ Hb θ j) y univ).card ≤
        (TheoremP.Light.nbc (lightO G g τ Hb j) y univ).card := by
      refine card_le_card fun x hx => ?_
      simp only [TheoremP.Light.nbc, mem_filter] at hx ⊢
      exact ⟨hx.1, lowO_sub G g τ Hb θ j hx.2⟩
    have : ¬ θ < ((TheoremP.Light.nbc (lightO G g τ Hb j) y univ).card : ℝ) := fun h => by
      apply hy
      unfold TheoremP.Light.Classes.heavyCol TheoremP.Light.Classes.heavy
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      convert h using 3
      convert TheoremP.Light.Classes.nbr_tr (lightO G g τ Hb j) y univ
    push Not at this
    exact le_trans (by exact_mod_cast hle) this

/-- **`SBad`'s class family is `lightO`**: on the M-board `CtR` is the relabelled `lightO`. -/
theorem CtR_eq_lightO [Fintype ι] (G : Net p σ ι d) (g : σ → Bool → NetData.Mark (a+b) a)
    (τ : Restriction (a+b) a (M+b) M) (j : ι) :
    CtR G (mkG G g) τ.fixed τ.row τ.col j =
      TheoremP.Light.relab τ.row τ.col (lightO G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col) j) := by
  rw [relab_lightO, mkT_eq]
  rfl

end Fam

open Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF TheoremP.Graded.D9Assembly
  TheoremP.Mobius.NetData TheoremP.Graded.LocalGate MvPolynomial TheoremP.Light TheoremP.Light.Classes in
set_option maxHeartbeats 8000000 in
/-- **`d9_phpSD` on the two families** `Gt₀ = lightO`, `Lt₀ = lowO` (θ = `M/(2^51 t)`), with
`hL₀`, `hrow₀`, `hcol₀` discharged (`lightO_card`, `lowO_card`, `lowO_row`, `lowO_col`). -/
theorem d9_phpSL (r p K d : ℕ) [Fact p.Prime] (hd : 2 ≤ d) (hK : 2^162 ≤ K) (hK' : K ≤ 2^230)
    {P Q ι : Type} [Fintype P] [Fintype Q] [Fintype ι] [LinearOrder ι] (G : Net p (P × Q) ι d)
    (hs : Fintype.card ι ≤ 2^r)
    {kt : ℕ} (hkt : 1 ≤ kt) (hq : kt*(2*(d9m r p d K)) ≤ Fintype.card Q)
    (hl : 2*(d9m r p d K)+(d9b r p d) ≤ Fintype.card P) (hp : Fintype.card P ≤ Fintype.card Q + kt*(d9b r p d)) :
    ∃ g : P × Q → Bool → NetData.Mark (2*(d9m r p d K)+(d9b r p d)) (2*(d9m r p d K)),
    ∃ τ : Restriction (2*(d9m r p d K)+(d9b r p d)) (2*(d9m r p d K)) ((d9m r p d K)+(d9b r p d)) (d9m r p d K),
      ∀ (query : Restriction ((d9m r p d K)+(d9b r p d)) (d9m r p d K) ((d9n r p d)+(d9b r p d)) (d9n r p d) → State ((d9n r p d)+(d9b r p d)) (d9n r p d) → Term ((d9n r p d)+(d9b r p d)) (d9n r p d) → List (Vtx ((d9n r p d)+(d9b r p d)) (d9n r p d)))
    (sat : Restriction ((d9m r p d K)+(d9b r p d)) (d9m r p d K) ((d9n r p d)+(d9b r p d)) (d9n r p d) → State ((d9n r p d)+(d9b r p d)) (d9n r p d) → List (Vtx ((d9n r p d)+(d9b r p d)) (d9n r p d)))
    (hsatL : ∀ ρ st, (sat ρ st).length ≤ 2 * (d9k r))
    (hqueryL : ∀ ρ st J, (query ρ st J).length ≤ 2 * (d9k r))
    -- H3: the word data
    (bit : ι × Fin (5 * 2^r + 2) → Restriction ((d9m r p d K)+(d9b r p d)) (d9m r p d K) ((d9n r p d)+(d9b r p d)) (d9n r p d) → Finset (E ((d9n r p d)+(d9b r p d)) (d9n r p d)) → E ((d9n r p d)+(d9b r p d)) (d9n r p d) →
      Bool)
    (Wp : ι × Fin (5 * 2^r + 2) → ∀ j, WordParamsX (Restriction ((d9m r p d K)+(d9b r p d)) (d9m r p d K) ((d9n r p d)+(d9b r p d)) (d9n r p d)) ((d9n r p d)+(d9b r p d)) (d9n r p d) j (2*(d9n r p d))
      ((d9n r p d)/4096) (21 * 2^141 * (6*(r+1))))
    -- saturation bounds at the witness
    (hsat : ∀ i, ∀ x : Σ _ : Restriction ((d9m r p d K)+(d9b r p d)) (d9m r p d K) ((d9n r p d)+(d9b r p d)) (d9n r p d), Finset (E ((d9n r p d)+(d9b r p d)) (d9n r p d)), x.1 ∈ (goodΩ (d9_nm r p d K hK) (SBad (n := (d9n r p d)) (unhit G (mkG G g) τ.fixed) (CtR G (mkG G g) τ.fixed τ.row τ.col) (fun i => TheoremP.Light.relab τ.row τ.col (lowO G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col) ((d9m r p d K : ℝ)/(2^51*(6*(r+1) : ℕ))) i)) (TheoremP.Light.padU (fun i => TheoremP.Light.relab τ.row τ.col (lightO G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col) i)) (d9k r)) (6*(r+1)))) →
      x.2 ∈ supportFamily (d9n r p d) (d9b r p d) (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (stageFamL r (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) x.1 i) (query x.1) (sat x.1) →
      ∀ dd ∈ slotsAux (stageFamL r (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) x.1 i) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamL r (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) ρ i) query sat x).log.reverse ∅ ∅,
      ((d9n r p d):ℝ) ≤ (dd.1.card : ℝ) ∧ ((dd.1 ∩ dd.2.1).card : ℝ) < ((d9n r p d):ℝ)/4 ∧
        ((dd.1 ∩ dd.2.2).card : ℝ) < ((d9n r p d):ℝ)/4)
    -- H3: the words lie in the extended word set
    (hwords : ∀ i ∈ (univ : Finset (ι × Fin (5 * 2^r + 2))), ∀ j, ∀ y ∈
      ((goodΩ (d9_nm r p d K hK) (SBad (n := (d9n r p d)) (unhit G (mkG G g) τ.fixed) (CtR G (mkG G g) τ.fixed τ.row τ.col) (fun i => TheoremP.Light.relab τ.row τ.col (lowO G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col) ((d9m r p d K : ℝ)/(2^51*(6*(r+1) : ℕ))) i)) (TheoremP.Light.padU (fun i => TheoremP.Light.relab τ.row τ.col (lightO G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col) i)) (d9k r)) (6*(r+1)))).sigma fun ρ =>
        (supportFamily (d9n r p d) (d9b r p d) (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (stageFamL r (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) ρ i) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        (fun x => transcripts CState.opts CState.next
          (s₀U (fun ρ => stageFamL r (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) ρ i) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamL r (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) ρ i) query sat) x).slots.length
          (s₀U (fun ρ => stageFamL r (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) ρ i) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamL r (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) ρ i) query sat) x)),
      mkWordX (TreeSide.ofLog (fun ρ _ => stageFamL r (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) ρ i)
          (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamL r (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) ρ i) query sat ⟨ρ, T⟩).log)
          (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamL r (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) ρ i) query sat ⟨ρ, T⟩).used₀) (bit i)
          (tagF (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun i ρ => stageFamL r (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) ρ i) query sat i))
        (Wp i j) y ∈ wordsX j (2*(d9n r p d)) ((d9n r p d)/4096) (21 * 2^141 * (6*(r+1))))
    -- H3: H-inj (`EdgeBase` + `HSound`)
    (hinj : ∀ i ∈ (univ : Finset (ι × Fin (5 * 2^r + 2))), ∀ j, Set.InjOn
      (fun y => enc (EncData.ofRestriction
          (fun ρ T => centersAux (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamL r (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) ρ i) query sat ⟨ρ, T⟩).log.reverse)
          (mkWordX (TreeSide.ofLog (fun ρ _ => stageFamL r (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) ρ i)
            (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamL r (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) ρ i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamL r (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) ρ i) query sat ⟨ρ, T⟩).used₀) (bit i)
            (tagF (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun i ρ => stageFamL r (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) ρ i) query sat i))
            (Wp i j)))
        (TreeSide.ofLog (fun ρ _ => stageFamL r (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) ρ i)
            (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamL r (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) ρ i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamL r (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) ρ i) query sat ⟨ρ, T⟩).used₀) (bit i)
            (tagF (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun i ρ => stageFamL r (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) ρ i) query sat i)) y)
      ↑(((goodΩ (d9_nm r p d K hK) (SBad (n := (d9n r p d)) (unhit G (mkG G g) τ.fixed) (CtR G (mkG G g) τ.fixed τ.row τ.col) (fun i => TheoremP.Light.relab τ.row τ.col (lowO G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col) ((d9m r p d K : ℝ)/(2^51*(6*(r+1) : ℕ))) i)) (TheoremP.Light.padU (fun i => TheoremP.Light.relab τ.row τ.col (lightO G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col) i)) (d9k r)) (6*(r+1)))).sigma fun ρ =>
        (supportFamily (d9n r p d) (d9b r p d) (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (stageFamL r (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) ρ i) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        fun x => transcripts CState.opts CState.next
          (s₀U (fun ρ => stageFamL r (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) ρ i) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamL r (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) ρ i) query sat) x).slots.length
          (s₀U (fun ρ => stageFamL r (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) ρ i) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamL r (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) ρ i) query sat) x))),
      ∀ {F : CNF (P × Q)}, F ⊆ FPHPT P Q → ¬ Refutation G F := by
  obtain ⟨g, τ, hJ, h⟩ := d9_phpSD r p K d hd hK hK' G hs hkt hq hl hp
  refine ⟨g, τ, ?_⟩
  intro query sat hsatL hqueryL bit Wp hsat hwords hinj F hF
  have hθ : (0:ℝ) ≤ (d9m r p d K : ℝ)/(2^51*(6*(r+1) : ℕ)) := by positivity
  have hθle : (d9m r p d K : ℝ)/(2^51*(6*(r+1) : ℕ)) ≤ (d9m r p d K : ℝ)/(2^50*(6*(r+1) : ℕ)) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have : (0:ℝ) ≤ ((6*(r+1) : ℕ) : ℝ) := by positivity
    nlinarith
  exact h _ _ (lowO_card G g τ _ _ hJ)
    (fun i _ x => (lowO_row G g τ _ hθ i x).trans hθle)
    (fun i _ y => (lowO_col G g τ _ hθ i y).trans hθle)
    query sat hsatL hqueryL bit Wp hsat hwords hinj hF

end TheoremP.Mobius.Stage
