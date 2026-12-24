module

public import TheoremP.D9Fb
public import TheoremP.CommonPacking
public import TheoremP.NetRealize

@[expose] public section

/-!
# `realize` for the 6d−9 port: the first matching as a restriction

Prior art checked (23 Dec, 01:10 UTC): `tiled_system` (NetTiles, account 5) gives, for any
`τ : Last a m b`, `ρ : Last m n b`, a system with edge map, levels, `Atoms` (`Reads`, literal-or-
constant through `τ` and `ρ`) and `RowLaws`; `restricts_match` (CommonPacking) reads a
`Light.Restricts` matching.  `first_matching_fin` (D9FirstFin) gives `H U V` and the
enumerations `eU eV`.  No other seat's file is edited.

* **`firstRestriction`**: the first matching as `τ : Restriction (a+b) a (M+b) M` with
  `fixed = H`, `row = eU`, `col = eV`.
* `relab_eq_residual`: `relab eU eV = τ.residual`, so `mkR eU eV mkO = τ.residual ∘ mkO`.
* `stageFamL`, `stage_hlinkL`, `d9_mainSL`, `d9_netSL`: `D9MainS`/`D9NetS` restated over any fixed
  base lists `Lb` with `|Lb g| ≤ 2^r` (needed for the τ-filter).
* **Lead's option (A)**: `LiveLit`, `DeadOR` (a literal with mark `none` or meeting `τ.fixed`),
  `mkT`, **`netBaseD`** (the τ-filtered base lists, fixed before `ρ`), `netAliveD_bot`,
  `netAliveD_odd`, `survives_iff` (`Survives τ ρ u` ⇔ live before `ρ` and the residual missed by
  `ρ.fixed`).  **`deadOR_one`**: a dead OR has the law with value 1 under every `ρ` (dropping it
  from its AND changes no value).
* **`d9_finalSD`**: `d9_finalS` on `netBaseD`, `kill j := DeadOR j ∨ ¬ Alive ρ (botBase j)`;
  `hlit` is exactly `Reads τ ρ`.
* `tiles_realize` (`realize_tiles` for any side `a`), `cards_regime` (the card conditions hold for
  `FPHP(N+1, N)`, `k = 1`, `N ≥ 2M + b`), `mkG`, `mkT_eq`.
* **`d9_phpSD`**: `d9_php` with `realize` discharged.  Marks from the tiling, `τ` the first
  matching, the systems from `tiled_system`, `hlit` from `zero_reads`, the input from `RowLaws`.
  Hypotheses: the card conditions; remaining inputs `hsatL`, `hqueryL`, `hsat`, `hwords`, `hinj`
  on `stageFamL r (netBaseD …)`.

Written by the Lean seat on the 6d−9 port (thread session, Opus 5.5), P vs NP team (account 3),
23 Dec 2026.  HELD, H10.  Trust: F once built.
-/

noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching

variable {a b M : ℕ}

/-- **The first matching as a restriction.** -/
def firstRestriction {H : Finset (E (a+b) a)} {U : Finset (Fin (a+b))} {V : Finset (Fin a)}
    (hr : Light.Restricts (univ : Finset (Fin (a+b))) (univ : Finset (Fin a)) M H U V)
    (eU : Fin (M+b) ↪ Fin (a+b)) (eV : Fin M ↪ Fin a)
    (hU1 : ∀ i, eU i ∈ U) (hU2 : ∀ x ∈ U, ∃ i, eU i = x)
    (hV1 : ∀ j, eV j ∈ V) (hV2 : ∀ y ∈ V, ∃ j, eV j = y) : Restriction (a+b) a (M+b) M where
  fixed := H
  valid := (Common.restricts_match hr).1
  row := eU
  col := eV
  row_free := fun i => by
    have h := hU1 i
    rw [(Common.restricts_match hr).2.2.1] at h
    exact Common.row_iff.1 (by simpa [Common.ends] using h)
  col_free := fun j => by
    have h := hV1 j
    rw [(Common.restricts_match hr).2.2.2] at h
    exact Common.col_iff.1 (by simpa [Common.ends] using h)
  rows := fun i hi => hU2 i (by
    rw [(Common.restricts_match hr).2.2.1]
    simpa [Common.ends] using Common.row_iff.2 hi)
  cols := fun j hj => hV2 j (by
    rw [(Common.restricts_match hr).2.2.2]
    simpa [Common.ends] using Common.col_iff.2 hj)

lemma relab_eq_residual {H : Finset (E (a+b) a)} {U : Finset (Fin (a+b))} {V : Finset (Fin a)}
    (hr : Light.Restricts (univ : Finset (Fin (a+b))) (univ : Finset (Fin a)) M H U V)
    (eU : Fin (M+b) ↪ Fin (a+b)) (eV : Fin M ↪ Fin a)
    (hU1 : ∀ i, eU i ∈ U) (hU2 : ∀ x ∈ U, ∃ i, eU i = x)
    (hV1 : ∀ j, eV j ∈ V) (hV2 : ∀ y ∈ V, ∃ j, eV j = y) (F : Finset (E (a+b) a)) :
    TheoremP.Light.relab eU eV F = (firstRestriction hr eU eV hU1 hU2 hV1 hV2).residual F := by
  ext e
  simp [TheoremP.Light.mem_relab, Restriction.residual, Restriction.edge, firstRestriction]; rfl

open Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF TheoremP.Graded.D9Assembly
  TheoremP.Mobius.NetData TheoremP.Graded.LocalGate MvPolynomial

variable {m n : ℕ}

/-! ## The H2 tree on any fixed base lists (restating `D9Link`/`D9MainS` for the τ-filter) -/

/-- The stage families over base lists `Lb`: `aliveFamily ρ (oddFN 2^r (Lb g) a)`. -/
def stageFamL {ι₀ : Type} (r : ℕ) (Lb : ι₀ → List (Term (m+b) m))
    (ρ : Restriction (m+b) m (n+b) n) (i : ι₀ × Fin (5 * 2^r + 2)) : List (Term (n+b) n) :=
  aliveFamily ρ (Leaves.oddFN (2^r) (Lb i.1) i.2)

/-- `hlink` on `stageFamL`. -/
theorem stage_hlinkL {ι₀ : Type} (r : ℕ) (Lb : ι₀ → List (Term (m+b) m))
    (hN : ∀ g, (Lb g).length ≤ 2^r) (g : ι₀) (ρ : Restriction (m+b) m (n+b) n)
    (fam : List (Term (n+b) n)) (h : Leaves.OddFamL (aliveFamily ρ (Lb g)) fam) :
    ∃ i, stageFamL r Lb ρ (g, i) = fam := by
  obtain ⟨fam₀, h0, rfl⟩ := oddFamL_alive ρ _ fam h
  obtain ⟨a, ha, he⟩ := Leaves.oddFN_link (hN g) fam₀ h0
  exact ⟨⟨a, ha⟩, by simp only [stageFamL]; rw [he]⟩

set_option maxHeartbeats 4000000 in
/-- **`d9_mainS` with `GateLitC`** (`F = stageFamNet`, `Js = aliveFamily ρ ∘ netBase`). -/
theorem d9_mainSL (r p K d : ℕ) [Fact p.Prime] {k η Δ : ℕ}
    (hk : k = 2^20 * (6*(r+1))) (hd : 2 ≤ d)
    (hη : η = LC p * (rate p (6*(r+1)))^(d-2)) (hΔ : Δ = LC p * (rate p (6*(r+1)))^(d-1))
    (hb : b = p ^ Nat.clog p (2^30*(d+1)*Δ)) (hn : n = 2*(16384*b*η^2)^2)
    (hm : m = K * (6*(r+1)) * n) (hK : 2^162 ≤ K) (hK' : K ≤ 2^230) (hnm : n ≤ m)
    -- circuit term data, from the upstream circuit normal form (MS l. 7, 19, 23, 24)
    {ιs : Type} (Is : Finset ιs) (Jt Lt : ιs → Finset (Fin (m+b) × Fin m))
    (𝒰 : Finset (Finset (Fin (m+b) × Fin m))) (hIs : Is.card ≤ 2^r)
    (hJ : ∀ i ∈ Is, (Jt i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*m)
    (hL : ∀ i ∈ Is, (Lt i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*m)
    (hrow : ∀ i ∈ Is, ∀ x ∈ (univ : Finset (Fin (m+b))),
      ((TheoremP.Light.nbr (Lt i) x univ).card : ℝ) ≤ (m:ℝ)/(2^50*(6*(r+1) : ℕ)))
    (hcol : ∀ i ∈ Is, ∀ y ∈ (univ : Finset (Fin m)),
      ((TheoremP.Light.nbc (Lt i) y univ).card : ℝ) ≤ (m:ℝ)/(2^50*(6*(r+1) : ℕ)))
    (hU : 𝒰.card ≤ (2^r+1)^(k+1))
    -- the odd lists, one per depth-two OR
    {ι₀ : Type} [Fintype ι₀] (hγ : Fintype.card ι₀ ≤ 2^r)
    (Lb : ι₀ → List (Term (m+b) m)) (hN : ∀ g, (Lb g).length ≤ 2^r)
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (hsatL : ∀ ρ st, (sat ρ st).length ≤ 2 * k)
    (hqueryL : ∀ ρ st J, (query ρ st J).length ≤ 2 * k)
    -- H3: the word data
    (bit : ι₀ × Fin (5 * 2^r + 2) → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n →
      Bool)
    (Wp : ι₀ × Fin (5 * 2^r + 2) → ∀ j, WordParamsX (Restriction (m+b) m (n+b) n) (n+b) n j (2*n)
      (n/4096) (21 * 2^141 * (6*(r+1))))
    -- saturation bounds at the witness
    (hsat : ∀ i, ∀ x : Σ _ : Restriction (m+b) m (n+b) n, Finset (E (n+b) n), x.1 ∈ (goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))) →
      x.2 ∈ supportFamily n b (2*k) k (16*Δ) (stageFamL r Lb x.1 i) (query x.1) (sat x.1) →
      ∀ d ∈ slotsAux (stageFamL r Lb x.1 i) (supWit (2*k) k (16*Δ) (fun ρ => stageFamL r Lb ρ i) query sat x).log.reverse ∅ ∅,
      (n:ℝ) ≤ (d.1.card : ℝ) ∧ ((d.1 ∩ d.2.1).card : ℝ) < (n:ℝ)/4 ∧
        ((d.1 ∩ d.2.2).card : ℝ) < (n:ℝ)/4)
    -- H3: the words lie in the extended word set
    (hwords : ∀ i ∈ (univ : Finset (ι₀ × Fin (5 * 2^r + 2))), ∀ j, ∀ y ∈
      ((goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))).sigma fun ρ =>
        (supportFamily n b (2*k) k (16*Δ) (stageFamL r Lb ρ i) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        (fun x => transcripts CState.opts CState.next
          (s₀U (fun ρ => stageFamL r Lb ρ i) (supWit (2*k) k (16*Δ) (fun ρ => stageFamL r Lb ρ i) query sat) x).slots.length
          (s₀U (fun ρ => stageFamL r Lb ρ i) (supWit (2*k) k (16*Δ) (fun ρ => stageFamL r Lb ρ i) query sat) x)),
      mkWordX (TreeSide.ofLog (fun ρ _ => stageFamL r Lb ρ i)
          (fun ρ T => (supWit (2*k) k (16*Δ) (fun ρ => stageFamL r Lb ρ i) query sat ⟨ρ, T⟩).log)
          (fun ρ T => (supWit (2*k) k (16*Δ) (fun ρ => stageFamL r Lb ρ i) query sat ⟨ρ, T⟩).used₀) (bit i)
          (tagF (2*k) k (16*Δ) (fun i ρ => stageFamL r Lb ρ i) query sat i))
        (Wp i j) y ∈ wordsX j (2*n) (n/4096) (21 * 2^141 * (6*(r+1))))
    -- H3: H-inj (`EdgeBase` + `HSound`)
    (hinj : ∀ i ∈ (univ : Finset (ι₀ × Fin (5 * 2^r + 2))), ∀ j, Set.InjOn
      (fun y => enc (EncData.ofRestriction
          (fun ρ T => centersAux (supWit (2*k) k (16*Δ) (fun ρ => stageFamL r Lb ρ i) query sat ⟨ρ, T⟩).log.reverse)
          (mkWordX (TreeSide.ofLog (fun ρ _ => stageFamL r Lb ρ i)
            (fun ρ T => (supWit (2*k) k (16*Δ) (fun ρ => stageFamL r Lb ρ i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*k) k (16*Δ) (fun ρ => stageFamL r Lb ρ i) query sat ⟨ρ, T⟩).used₀) (bit i)
            (tagF (2*k) k (16*Δ) (fun i ρ => stageFamL r Lb ρ i) query sat i))
            (Wp i j)))
        (TreeSide.ofLog (fun ρ _ => stageFamL r Lb ρ i)
            (fun ρ T => (supWit (2*k) k (16*Δ) (fun ρ => stageFamL r Lb ρ i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*k) k (16*Δ) (fun ρ => stageFamL r Lb ρ i) query sat ⟨ρ, T⟩).used₀) (bit i)
            (tagF (2*k) k (16*Δ) (fun i ρ => stageFamL r Lb ρ i) query sat i)) y)
      ↑(((goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))).sigma fun ρ =>
        (supportFamily n b (2*k) k (16*Δ) (stageFamL r Lb ρ i) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        fun x => transcripts CState.opts CState.next
          (s₀U (fun ρ => stageFamL r Lb ρ i) (supWit (2*k) k (16*Δ) (fun ρ => stageFamL r Lb ρ i) query sat) x).slots.length
          (s₀U (fun ρ => stageFamL r Lb ρ i) (supWit (2*k) k (16*Δ) (fun ρ => stageFamL r Lb ρ i) query sat) x))) :
    ∃ ρ ∈ (goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))), ∃ K₀ : ℕ, K₀ + 16 * Δ ≤ n ∧
      ∀ {σ : Type} (S : System p σ (Alg (ZMod p) (n+b) n)) (x : E (n+b) n → σ),
      EdgeMap S x → ((∀ s, S.A s = A (ZMod p) (K₀+s)) → (∀ s, S.R s = R (ZMod p) (K₀+s)) →
        ∃ (W T : Submodule (ZMod p) (Alg (ZMod p) (n+b) n)) (κ : ℕ),
        (∃ Z h, Control S (16 * Δ) η h κ ∧ GoodWindow S (16 * Δ) η h W Z) ∧ T ≤ S.A 0 ∧
        (∀ v ∈ T, ∀ g fam, Leaves.OddFamL (aliveFamily ρ (Lb g)) fam →
          Leaves.H2mid S x v k (query ρ) (sat ρ) fam (2 * k)) ∧
        ∀ {ι : Type} [Fintype ι] (G : Net p σ ι d), Fintype.card ι ≤ 2^r →
        ∀ Ag : ι → Poly p σ, Values G Ag Ag →
        (∀ i s, G.depth i = 0 → G.atGate i = .dis s → Ag i = 0) →
        (∀ i s, G.depth i ≤ 1 → G.atGate i = .dis s → (Ag i).totalDegree ≤ muC p (6*(r+1))) →
        (∀ i s, 0 < G.depth i → G.depth i ≤ 2 → G.atGate i = .dis s →
          Leaves.GateLitC S x W T (6*(r+1)) (limitCost r (Module.finrank (ZMod p) W) κ) k
            (query ρ) (sat ρ) (fun g => aliveFamily ρ (Lb g)) Ag s (Ag i)) →
        ∀ {Fc : CNF σ}, S.Input Fc → ¬ Refutation G Fc) :=
  d9_mainFC r p K d hk hd hη hΔ hb hn hm hK hK' hnm Is Jt Lt 𝒰 hIs hJ hL hrow hcol hU hγ
    (fun g ρ => aliveFamily ρ (Lb g)) (fun i ρ => stageFamL r Lb ρ i)
    (fun g ρ _ fam h => stage_hlinkL r Lb hN g ρ fam h) query sat hsatL hqueryL bit Wp hsat
    hwords hinj

set_option maxHeartbeats 8000000 in
/-- **`d9_net` on the alive lists**: a killed OR (`kill j`) has a literal of value 1 and is the
constant 1; a depth-2 OR lists its alive odd children, and its killed odd children (value 0) join
the ordinary side with no entries. -/
theorem d9_netSL (r p K d : ℕ) [Fact p.Prime] {k η Δ : ℕ}
    (hk : k = 2^20 * (6*(r+1))) (hd : 2 ≤ d)
    (hη : η = LC p * (rate p (6*(r+1)))^(d-2)) (hΔ : Δ = LC p * (rate p (6*(r+1)))^(d-1))
    (hb : b = p ^ Nat.clog p (2^30*(d+1)*Δ)) (hn : n = 2*(16384*b*η^2)^2)
    (hm : m = K * (6*(r+1)) * n) (hK : 2^162 ≤ K) (hK' : K ≤ 2^230) (hnm : n ≤ m)
    -- circuit term data, from the upstream circuit normal form (MS l. 7, 19, 23, 24)
    {ιs : Type} (Is : Finset ιs) (Jt Lt : ιs → Finset (Fin (m+b) × Fin m))
    (𝒰 : Finset (Finset (Fin (m+b) × Fin m))) (hIs : Is.card ≤ 2^r)
    (hJ : ∀ i ∈ Is, (Jt i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*m)
    (hL : ∀ i ∈ Is, (Lt i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*m)
    (hrow : ∀ i ∈ Is, ∀ x ∈ (univ : Finset (Fin (m+b))),
      ((TheoremP.Light.nbr (Lt i) x univ).card : ℝ) ≤ (m:ℝ)/(2^50*(6*(r+1) : ℕ)))
    (hcol : ∀ i ∈ Is, ∀ y ∈ (univ : Finset (Fin m)),
      ((TheoremP.Light.nbc (Lt i) y univ).card : ℝ) ≤ (m:ℝ)/(2^50*(6*(r+1) : ℕ)))
    (hU : 𝒰.card ≤ (2^r+1)^(k+1))
    -- the odd lists, one per depth-two OR
    {ι₀ : Type} [Fintype ι₀] (hγ : Fintype.card ι₀ ≤ 2^r)
    (Lb : ι₀ → List (Term (m+b) m)) (hN : ∀ g, (Lb g).length ≤ 2^r)
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (hsatL : ∀ ρ st, (sat ρ st).length ≤ 2 * k)
    (hqueryL : ∀ ρ st J, (query ρ st J).length ≤ 2 * k)
    -- H3: the word data
    (bit : ι₀ × Fin (5 * 2^r + 2) → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n →
      Bool)
    (Wp : ι₀ × Fin (5 * 2^r + 2) → ∀ j, WordParamsX (Restriction (m+b) m (n+b) n) (n+b) n j (2*n)
      (n/4096) (21 * 2^141 * (6*(r+1))))
    -- saturation bounds at the witness
    (hsat : ∀ i, ∀ x : Σ _ : Restriction (m+b) m (n+b) n, Finset (E (n+b) n), x.1 ∈ (goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))) →
      x.2 ∈ supportFamily n b (2*k) k (16*Δ) (stageFamL r Lb x.1 i) (query x.1) (sat x.1) →
      ∀ d ∈ slotsAux (stageFamL r Lb x.1 i) (supWit (2*k) k (16*Δ) (fun ρ => stageFamL r Lb ρ i) query sat x).log.reverse ∅ ∅,
      (n:ℝ) ≤ (d.1.card : ℝ) ∧ ((d.1 ∩ d.2.1).card : ℝ) < (n:ℝ)/4 ∧
        ((d.1 ∩ d.2.2).card : ℝ) < (n:ℝ)/4)
    -- H3: the words lie in the extended word set
    (hwords : ∀ i ∈ (univ : Finset (ι₀ × Fin (5 * 2^r + 2))), ∀ j, ∀ y ∈
      ((goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))).sigma fun ρ =>
        (supportFamily n b (2*k) k (16*Δ) (stageFamL r Lb ρ i) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        (fun x => transcripts CState.opts CState.next
          (s₀U (fun ρ => stageFamL r Lb ρ i) (supWit (2*k) k (16*Δ) (fun ρ => stageFamL r Lb ρ i) query sat) x).slots.length
          (s₀U (fun ρ => stageFamL r Lb ρ i) (supWit (2*k) k (16*Δ) (fun ρ => stageFamL r Lb ρ i) query sat) x)),
      mkWordX (TreeSide.ofLog (fun ρ _ => stageFamL r Lb ρ i)
          (fun ρ T => (supWit (2*k) k (16*Δ) (fun ρ => stageFamL r Lb ρ i) query sat ⟨ρ, T⟩).log)
          (fun ρ T => (supWit (2*k) k (16*Δ) (fun ρ => stageFamL r Lb ρ i) query sat ⟨ρ, T⟩).used₀) (bit i)
          (tagF (2*k) k (16*Δ) (fun i ρ => stageFamL r Lb ρ i) query sat i))
        (Wp i j) y ∈ wordsX j (2*n) (n/4096) (21 * 2^141 * (6*(r+1))))
    -- H3: H-inj (`EdgeBase` + `HSound`)
    (hinj : ∀ i ∈ (univ : Finset (ι₀ × Fin (5 * 2^r + 2))), ∀ j, Set.InjOn
      (fun y => enc (EncData.ofRestriction
          (fun ρ T => centersAux (supWit (2*k) k (16*Δ) (fun ρ => stageFamL r Lb ρ i) query sat ⟨ρ, T⟩).log.reverse)
          (mkWordX (TreeSide.ofLog (fun ρ _ => stageFamL r Lb ρ i)
            (fun ρ T => (supWit (2*k) k (16*Δ) (fun ρ => stageFamL r Lb ρ i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*k) k (16*Δ) (fun ρ => stageFamL r Lb ρ i) query sat ⟨ρ, T⟩).used₀) (bit i)
            (tagF (2*k) k (16*Δ) (fun i ρ => stageFamL r Lb ρ i) query sat i))
            (Wp i j)))
        (TreeSide.ofLog (fun ρ _ => stageFamL r Lb ρ i)
            (fun ρ T => (supWit (2*k) k (16*Δ) (fun ρ => stageFamL r Lb ρ i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*k) k (16*Δ) (fun ρ => stageFamL r Lb ρ i) query sat ⟨ρ, T⟩).used₀) (bit i)
            (tagF (2*k) k (16*Δ) (fun i ρ => stageFamL r Lb ρ i) query sat i)) y)
      ↑(((goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))).sigma fun ρ =>
        (supportFamily n b (2*k) k (16*Δ) (stageFamL r Lb ρ i) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        fun x => transcripts CState.opts CState.next
          (s₀U (fun ρ => stageFamL r Lb ρ i) (supWit (2*k) k (16*Δ) (fun ρ => stageFamL r Lb ρ i) query sat) x).slots.length
          (s₀U (fun ρ => stageFamL r Lb ρ i) (supWit (2*k) k (16*Δ) (fun ρ => stageFamL r Lb ρ i) query sat) x))) :
    ∃ ρ ∈ (goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))), ∃ K₀ : ℕ, K₀ + 16 * Δ ≤ n ∧
      ∀ {σ : Type} (S : System p σ (Alg (ZMod p) (n+b) n)) (x : E (n+b) n → σ),
      EdgeMap S x → ((∀ s, S.A s = A (ZMod p) (K₀+s)) → (∀ s, S.R s = R (ZMod p) (K₀+s)) →
        ∀ {ι : Type} [Fintype ι] [LinearOrder ι] (G : Net p σ ι d), Fintype.card ι ≤ 2^r →
        ∀ (Jset : ι → Finset (E (n+b) n)) (Hs : ι → Finset (Vtx (n+b) n))
          (Tl : ι → ι → Finset (E (n+b) n)) (kill : ι → Prop),
        (∀ j s, G.depth j = 1 → G.atGate j = .dis s → ¬ kill j →
          (∃ g jj, ∃ hjj : jj < (aliveFamily ρ (Lb g)).length,
            (aliveFamily ρ (Lb g))[jj] = Leaves.termOf (Jset j) (Hs j)) ∧
          (Hs j).card < k ∧ (∀ c ∈ s, Literal S x (val0 G c) (Tl j c)) ∧
          (∀ c ∈ s, Tl j c ⊆ Jset j) ∧ (∀ e ∈ Jset j, ∃ c ∈ s, e ∈ Tl j c)) →
        (∀ j s, G.depth j = 1 → G.atGate j = .dis s → kill j → ∃ c ∈ s, S.ev (val0 G c) = 1) →
        (∀ i s, G.depth i = 2 → G.atGate i = .dis s →
          ∃ g, ∃ ch : ℕ → ι, (NetData.odd G i).filter (fun c => ¬ kill (NetData.base G c)) =
              (range (aliveFamily ρ (Lb g)).length).image ch ∧
            ∀ jj (hjj : jj < (aliveFamily ρ (Lb g)).length),
              (aliveFamily ρ (Lb g))[jj] =
              Leaves.termOf (Jset (NetData.base G (ch jj))) (Hs (NetData.base G (ch jj)))) →
        ∀ {Fc : CNF σ}, S.Input Fc → ¬ Refutation G Fc) := by
  obtain ⟨ρ, hρ, main⟩ := d9_mainSL r p K d hk hd hη hΔ hb hn hm hK hK' hnm Is Jt Lt 𝒰 hIs hJ hL
    hrow hcol hU hγ Lb hN query sat hsatL hqueryL bit Wp hsat hwords hinj
  obtain ⟨K₀, hKD, main⟩ := main
  refine ⟨ρ, hρ, K₀, hKD, fun {σ} S x hx ha hr => ?_⟩
  have Bd : Board S x := TheoremP.Mobius.Board.of_levels hx ha hr
  obtain ⟨W, T, κ, ⟨Z, hh, hc, win⟩, hT0, hF, net⟩ := main S x hx ha hr
  intro ι _ _ G hs Jset Hs Tl kill hbotd hkill hlist Fc inp
  have hkC : k = kC (6*(r+1)) := hk
  have ht : 6*(r+1) = 6*(r+1) := rfl
  have hp2 := (Fact.out : p.Prime).two_le
  -- the bottom value of a list term
  let bot : ι → Poly p σ := fun j =>
    1 - Leaves.gP (p := p) k (query ρ) (sat ρ) x [Leaves.termOf (Jset j) (Hs j)] ^ (p - 1)
  -- choices at depth ≤ 1: a killed OR is the constant 1
  let D1 : ι → Poly p σ := fun j =>
    if 0 < G.depth j ∧ G.depth j ≤ 1 ∧ ∃ s, G.atGate j = .dis s then
      (if kill j then 1 else bot j) else 0
  obtain ⟨B1, v1⟩ := values G D1
  have h01 : ∀ i, G.depth i = 0 → D1 i = 0 := fun i hi => by simp [D1, hi]
  have hD1 : ∀ j s, G.depth j = 1 → G.atGate j = .dis s → ¬ kill j → B1 j = bot j :=
    fun j s h1 e hk' => by
      rw [v1.dis e]; simp only [D1]; rw [if_pos ⟨by omega, by omega, s, e⟩, if_neg hk']
  have hD1k : ∀ j s, G.depth j = 1 → G.atGate j = .dis s → kill j → B1 j = 1 :=
    fun j s h1 e hk' => by
      rw [v1.dis e]; simp only [D1]; rw [if_pos ⟨by omega, by omega, s, e⟩, if_pos hk']
  have hbotdeg : ∀ j, (bot j).totalDegree ≤ muC p (6*(r+1)) := fun j => by
    refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
    refine (Leaves.pow_degree' _ (Leaves.gP_degree (p := p) k _ _ x _) _).trans ?_
    unfold muC; rw [hkC]
    calc (p - 1) * (2 * kC (6*(r+1))) = 2 * kC (6*(r+1)) * (p - 1) := by ring
      _ ≤ _ := le_rfl
  -- values of depth-0 children are the canonical ones
  have hlit0 : ∀ j s, G.depth j = 1 → G.atGate j = .dis s → ∀ c ∈ s, B1 c = val0 G c :=
    fun j s h1 e c hc => val0_eq G v1 h01 c (by have := G.lowerOr e c hc; omega)
  -- the fused value at each OR of depth 2
  have choose2 : ∀ i, ∃ y, ∀ s, G.depth i = 2 → G.atGate i = .dis s →
      Leaves.GateLitC S x W T (6*(r+1)) (limitCost r (Module.finrank (ZMod p) W) κ) k (query ρ)
        (sat ρ) (fun g => aliveFamily ρ (Lb g)) B1 s y := by
    intro i
    by_cases hi : G.depth i = 2 ∧ ∃ s, G.atGate i = .dis s
    · obtain ⟨h2, s, e⟩ := hi
      obtain ⟨g, ch, hodd, htm⟩ := hlist i s h2 e
      -- an odd child: sign `true`, base an OR of depth 1
      have hoddc : ∀ c ∈ NetData.odd G i, NetData.sign G c = true ∧
          G.depth (NetData.base G c) = 1 ∧ ∃ s', G.atGate (NetData.base G c) = .dis s' := by
        intro c hm
        obtain ⟨hmc, hq, hpos, s', e'⟩ := mem_filter.mp hm
        rw [children_dis G e] at hmc
        have hb1 : G.depth (NetData.base G c) = 1 := by
          have := (NetData.stem_spec G c).lower; dsimp only at this
          have := G.lowerOr e _ hmc; omega
        exact ⟨hq, hb1, s', e'⟩
      have hch : ∀ jj (hj : jj < (aliveFamily ρ (Lb g)).length), B1 (ch jj) =
          Leaves.gP (p := p) k (query ρ) (sat ρ) x [(aliveFamily ρ (Lb g))[jj]] ^
            (p - 1) := by
        intro jj hj
        have hm : ch jj ∈ (NetData.odd G i).filter (fun c => ¬ kill (NetData.base G c)) :=
          hodd ▸ mem_image_of_mem ch (mem_range.2 hj)
        obtain ⟨hm, hnk⟩ := mem_filter.mp hm
        obtain ⟨hq, hb1, s', e'⟩ := hoddc _ hm
        rw [(NetData.stem_spec G (ch jj)).value B1 v1.neg, hq, hD1 _ s' hb1 e' hnk]
        simp only [NetData.flip, ite_true, bot, htm jj hj]
        ring
      set kO := (NetData.odd G i).filter (fun c => kill (NetData.base G c)) with hkO
      set u' := NetData.rest G i ∪ kO with hu'
      let q' : ι → Finset ι := fun c => if c ∈ kO then ∅ else NetData.expand G c
      have hrest_odd : ∀ c ∈ NetData.rest G i, c ∉ NetData.odd G i := by
        intro c hc hm
        obtain ⟨-, hn⟩ := mem_filter.mp hc
        obtain ⟨-, hq, hor⟩ := mem_filter.mp hm
        exact hn ⟨hq, hor⟩
      have hsmall : ∀ v ∈ T, ∀ c ∈ u', JoinLaw S (aC p (6*(r+1))) (q' c) B1 (B1 c) v := by
        intro v hv c hc
        rcases mem_union.1 hc with hc | hc
        · have hcq : q' c = NetData.expand G c := by
            simp only [q']; rw [if_neg fun h => hrest_odd c hc (mem_filter.1 h).1]
          rw [hcq]
          obtain ⟨hjc, hn⟩ := mem_filter.mp hc
          rw [children_dis G e] at hjc
          have hdj : G.depth c ≤ 1 := by have := G.lowerOr e _ hjc; omega
          by_cases hor : NetData.IsOr G (NetData.base G c)
          · have hq : NetData.sign G c = false := Bool.eq_false_iff.mpr fun he => hn ⟨he, hor⟩
            obtain ⟨hpos, s', e'⟩ := hor
            have hb1 : G.depth (NetData.base G c) = 1 := by
              have := (NetData.stem_spec G c).lower; dsimp only at this; omega
            have hex : NetData.expand G c = s' := by
              simp only [NetData.expand, if_pos (show NetData.IsOr G (NetData.base G c) from
                ⟨hpos, s', e'⟩), children_dis G e']
            have hval : B1 c = B1 (NetData.base G c) := by
              rw [(NetData.stem_spec G c).value B1 v1.neg, hq]; rfl
            by_cases hk' : kill (NetData.base G c)
            · obtain ⟨c', hc', h1⟩ := hkill _ s' hb1 e' hk'
              rw [hval, hD1k _ s' hb1 e' hk', hex]
              exact Leaves.joinLaw_one hc' (by rw [hlit0 _ s' hb1 e' c' hc']; exact h1)
            · obtain ⟨⟨g', jj, hlt, hJ⟩, hHs, hl, hsub, hcov⟩ := hbotd _ s' hb1 e' hk'
              have hB : B1 c = 1 - Leaves.gP (p := p) k (query ρ) (sat ρ) x
                  [(aliveFamily ρ (Lb g'))[jj]] ^ (p - 1) := by
                rw [hval, hD1 _ s' hb1 e' hk']; simp only [bot, hJ]
              rw [hB, hex]
              exact Leaves.small_bottom hx Bd hT0 hkC.le (hsatL ρ) (hqueryL ρ) hF g' jj hlt
                (Jset (NetData.base G c)) (Hs (NetData.base G c)) (Tl (NetData.base G c)) hJ hHs
                (fun c' hc' => by rw [hlit0 _ s' hb1 e' c' hc']; exact hl c' hc') hsub hcov v hv
          · have hex : NetData.expand G c = {c} := by simp only [NetData.expand, if_neg hor]
            rw [hex]
            exact Leaves.small_single c (deg_one v1 h01 c hdj le_rfl fun h => (hor h).elim).2
        · have hcq : q' c = ∅ := by simp only [q']; rw [if_pos hc]
          obtain ⟨hm, hk'⟩ := mem_filter.mp hc
          obtain ⟨hq, hb1, s', e'⟩ := hoddc _ hm
          have h0 : B1 c = 0 := by
            rw [(NetData.stem_spec G c).value B1 v1.neg, hq, hD1k _ s' hb1 e' hk']
            simp [NetData.flip]
          rw [hcq, h0]; exact Leaves.joinLaw_zero
      have hwsub : ∀ j, (∃ c ∈ u', j ∈ q' c) → j ∈ NetData.flat G i := by
        rintro j ⟨c, hc, hjc⟩
        rcases mem_union.1 hc with hc | hc
        · have hcq : q' c = NetData.expand G c := by
            simp only [q']; rw [if_neg fun h => hrest_odd c hc (mem_filter.1 h).1]
          rw [hcq] at hjc
          simp only [NetData.flat, mem_biUnion]; exact ⟨c, hc, hjc⟩
        · simp only [q', if_pos hc] at hjc; simp at hjc
      obtain ⟨Ao, hAo⟩ := Leaves.gateLit_ord_d9 (x := x) hd ht hη hΔ hc win (query ρ) (sat ρ)
        (fun g => aliveFamily ρ (Lb g)) g ch hch (u := u') (f := B1)
        (q := q') (b := aC p (6*(r+1))) rfl
        (fun j hj => flat_degree v1 h01 i (by omega) e j (hwsub j (by simpa [mem_biUnion] using hj)))
        ((card_le_univ _).trans hs) hsmall le_rfl
      refine ⟨1 - (1 - Leaves.Yp (p := p) k (query ρ) (sat ρ) x
        (aliveFamily ρ (Lb g)) (aliveFamily ρ (Lb g)).length) * (1 - Ao),
        fun s'' h2' e'' => Or.inl ?_⟩
      have hss : s'' = s := Gate.dis.inj (e''.symm.trans e)
      have hsplit : s = (range (aliveFamily ρ (Lb g)).length).image ch ∪ u' := by
        rw [← partition G e, ← hodd, hu', hkO]
        ext c; simp only [mem_union, mem_filter]; tauto
      rw [hss, hsplit]
      convert hAo
    · exact ⟨0, fun s h2 e => (hi ⟨h2, s, e⟩).elim⟩
  choose Y2 hY2 using choose2
  let D2 : ι → Poly p σ := fun j => if G.depth j ≤ 1 then D1 j else Y2 j
  obtain ⟨Ag, v2⟩ := values G D2
  have hsame : ∀ j, G.depth j ≤ 1 → Ag j = B1 j :=
    values_agree G v2 v1 (fun j hj => by simp [D2, hj])
  have vA : Values G Ag Ag := ⟨v2.input, v2.extra, v2.neg, v2.md, fun _ => rfl⟩
  have hA2 : ∀ j s, G.atGate j = .dis s → Ag j = D2 j := fun j s e => v2.dis e
  refine net G hs Ag vA (fun i s h0 e => ?_) (fun i s h1 e => ?_) (fun i s hpos h2 e => ?_) inp
  · rw [hA2 i s e]; simp [D2, D1, h0]
  · rw [hsame i h1, v1.dis e]
    simp only [D1]
    split_ifs
    · simp
    · exact hbotdeg i
    · simp
  · have hch : ∀ j ∈ s, Ag j = B1 j := fun j hj => hsame j (by have := G.lowerOr e j hj; omega)
    by_cases h1 : G.depth i = 1
    · by_cases hk' : kill i
      · obtain ⟨c, hc, h1c⟩ := hkill i s h1 e hk'
        refine Or.inr ⟨by rw [hsame i (by omega), hD1k i s h1 e hk'], c, hc, ?_⟩
        rw [hch c hc, hlit0 i s h1 e c hc]; exact h1c
      · rw [hsame i (by omega), hD1 i s h1 e hk']
        obtain ⟨⟨g', jj, hlt, hJ⟩, hHs, hl, hsub, hcov⟩ := hbotd i s h1 e hk'
        refine Or.inl (Or.inl ⟨g', jj, hlt, ?_, Jset i, Hs i, Tl i, hJ, hHs, fun c hc => ?_,
          hsub, hcov⟩)
        · simp only [bot, hJ]
        · rw [hch c hc, hlit0 i s h1 e c hc]; exact hl c hc
    · have h2' : G.depth i = 2 := by omega
      rw [hA2 i s e]
      simp only [D2, if_neg (show ¬ G.depth i ≤ 1 by omega)]
      rcases hY2 i s h2' e with h | ⟨h1', c, hc, he1⟩
      · exact Or.inl (Leaves.GateLit.congr (fun j hj => (hch j hj).symm) h)
      · exact Or.inr ⟨h1', c, hc, by rw [hch c hc]; exact he1⟩


/-! ## The τ-filtered base: dead ORs dropped before ρ (lead's option (A)) -/

section Dead
variable {p d a M : ℕ} {σ ι : Type} [LinearOrder ι]

/-- A literal that survives the first matching: its mark is a set, missed by `τ.fixed`. -/
def LiveLit (τ : Restriction (a+b) a (M+b) M) (u : NetData.Mark (a+b) a) : Prop :=
  u.isSome = true ∧ Disjoint τ.fixed (u.getD ∅)

/-- **A dead OR**: one of its literals is already true before `ρ` (mark `none`, or its original
edges meet `τ.fixed`).  It is the constant 1 under every `ρ`. -/
def DeadOR (G : Net p σ ι d) (g : σ → Bool → NetData.Mark (a+b) a)
    (τ : Restriction (a+b) a (M+b) M) (j : ι) : Prop :=
  ∃ c ∈ children G j, ¬ LiveLit τ (NetData.mark G g c)

/-- The literal marks on the M-board. -/
def mkT (G : Net p σ ι d) (g : σ → Bool → NetData.Mark (a+b) a)
    (τ : Restriction (a+b) a (M+b) M) (c : ι) : Finset (E (M+b) M) :=
  τ.residual ((NetData.mark G g c).getD ∅)

/-- The τ-filtered base lists are fixed before `ρ`. Only depth-two
gates need odd lists. At larger depths the base of an odd child could
have depth above one and would lack the first matching's guarantee. -/
def netBaseD (G : Net p σ ι d) (g : σ → Bool → NetData.Mark (a+b) a)
    (τ : Restriction (a+b) a (M+b) M) (Hb : ι → Finset (Vtx (M+b) M)) (j : ι) :
    List (Term (M+b) M) :=
  if G.depth j = 1 then (if DeadOR G g τ j then [] else [botBase G (mkT G g τ) Hb j])
  else if G.depth j = 2 then (((odd G j).filter fun c => ¬ DeadOR G g τ (base G c)).sort (· ≤ ·)).map
    fun c => botBase G (mkT G g τ) Hb (base G c)
  else []

lemma netBaseD_length [Fintype ι] (G : Net p σ ι d) (g : σ → Bool → NetData.Mark (a+b) a)
    (τ : Restriction (a+b) a (M+b) M) (Hb : ι → Finset (Vtx (M+b) M)) (j : ι) :
    (netBaseD G g τ Hb j).length ≤ Fintype.card ι := by
  unfold netBaseD
  split_ifs
  · simp
  · simp only [List.length_singleton]; exact Fintype.card_pos_iff.2 ⟨j⟩
  · rw [List.length_map, Finset.length_sort]; exact card_le_univ _
  · simp

lemma netAliveD_bot {n : ℕ} (G : Net p σ ι d) (g : σ → Bool → NetData.Mark (a+b) a)
    (τ : Restriction (a+b) a (M+b) M) (Hb : ι → Finset (Vtx (M+b) M))
    (ρ : Restriction (M+b) M (n+b) n) {j : ι} (h1 : G.depth j = 1) (hd : ¬ DeadOR G g τ j)
    (hal : Alive ρ (botBase G (mkT G g τ) Hb j)) :
    aliveFamily ρ (netBaseD G g τ Hb j) = [botTerm G (mkT G g τ) Hb ρ j] := by
  simp only [netBaseD, if_pos h1, if_neg hd, aliveFamily_single ρ _ hal, botTerm_pull]

lemma netAliveD_odd {n : ℕ} (G : Net p σ ι d) (g : σ → Bool → NetData.Mark (a+b) a)
    (τ : Restriction (a+b) a (M+b) M) (Hb : ι → Finset (Vtx (M+b) M))
    (ρ : Restriction (M+b) M (n+b) n) {i : ι} (h2 : G.depth i = 2) :
    ∃ g', ∃ ch : ℕ → ι, (odd G i).filter (fun c => ¬ (DeadOR G g τ (base G c) ∨
        ¬ Alive ρ (botBase G (mkT G g τ) Hb (base G c)))) =
        (range (aliveFamily ρ (netBaseD G g τ Hb g')).length).image ch ∧
      ∀ jj (hjj : jj < (aliveFamily ρ (netBaseD G g τ Hb g')).length),
        (aliveFamily ρ (netBaseD G g τ Hb g'))[jj] =
        Leaves.termOf (ρ.residual ((children G (base G (ch jj))).biUnion (mkT G g τ)))
          (ρ.heavy (Hb (base G (ch jj)))) := by
  set l := (((odd G i).filter fun c => ¬ DeadOR G g τ (base G c)).sort (· ≤ ·)).filter
    (fun c => decide (Alive ρ (botBase G (mkT G g τ) Hb (base G c)))) with hl
  have hL : aliveFamily ρ (netBaseD G g τ Hb i) =
      l.map fun c => Term.pull ρ (botBase G (mkT G g τ) Hb (base G c)) := by
    simp only [aliveFamily, netBaseD, if_neg (show G.depth i ≠ 1 by omega), if_pos h2, hl, filter_map_list, List.map_map]
    rfl
  refine ⟨i, fun jj => l.getD jj i, ?_, fun jj hjj => ?_⟩
  · rw [hL, List.length_map]
    ext c
    simp only [mem_image, mem_range, mem_filter, not_or, not_not]
    constructor
    · rintro ⟨hc, hnd, hal⟩
      have hcl : c ∈ l := List.mem_filter.2 ⟨(Finset.mem_sort _).2 (mem_filter.2 ⟨hc, hnd⟩),
        by simpa using hal⟩
      obtain ⟨jj, hjj, rfl⟩ := List.getElem_of_mem hcl
      exact ⟨jj, hjj, List.getD_eq_getElem _ _ hjj⟩
    · rintro ⟨jj, hjj, rfl⟩
      rw [List.getD_eq_getElem _ _ hjj]
      have hm := List.mem_filter.1 (List.getElem_mem hjj)
      have hm1 := mem_filter.1 ((Finset.mem_sort _).1 hm.1)
      exact ⟨hm1.1, hm1.2, by simpa using hm.2⟩
  · have hjj' : jj < l.length := by rw [hL, List.length_map] at hjj; exact hjj
    simp only [hL, List.getElem_map, List.getD_eq_getElem _ _ hjj']
    rw [← botTerm_pull]; rfl

lemma disjoint_map_edge {n : ℕ} (τ : Restriction (a+b) a (M+b) M)
    (F : Finset (E (M+b) M)) (X : Finset (E (a+b) a)) :
    Disjoint (F.map τ.edge) X ↔ Disjoint F (τ.residual X) := by
  simp only [disjoint_left, mem_map, Restriction.residual, mem_preimage]
  constructor
  · intro h e he hX; exact h ⟨e, he, rfl⟩ hX
  · rintro h _ ⟨e, he, rfl⟩ hX; exact h he hX

/-- Survival of a literal: live before `ρ`, and its residual missed by `ρ.fixed`. -/
lemma survives_iff {n : ℕ} (τ : Restriction (a+b) a (M+b) M) (ρ : Restriction (M+b) M (n+b) n)
    (u : NetData.Mark (a+b) a) :
    NetData.Survives τ ρ u ↔ LiveLit τ u ∧ Disjoint ρ.fixed (τ.residual (u.getD ∅)) := by
  unfold NetData.Survives LiveLit Restriction.extend
  rw [disjoint_union_left, disjoint_map_edge (n := n)]
  tauto

end Dead

set_option maxHeartbeats 8000000 in
/-- **`d9_finalS` on the τ-filtered base** (lead's option (A)): the marks `g` on the original
board and the first matching `τ` are fixed before `ρ`; dead ORs are dropped from the base lists;
`hlit` is exactly `Reads τ ρ` (`NetBottom`). -/
theorem d9_finalSD (r p K d : ℕ) [Fact p.Prime] (hd : 2 ≤ d) (hK : 2^162 ≤ K) (hK' : K ≤ 2^230)
    {σ ι : Type} [Fintype ι] [LinearOrder ι] (G : Net p σ ι d) (hs : Fintype.card ι ≤ 2^r)
    -- circuit term data, from the upstream circuit normal form (MS l. 7, 19, 23, 24)
    {ιs : Type} (Is : Finset ιs) (Jt Lt : ιs → Finset (Fin ((d9m r p d K)+(d9b r p d)) × Fin (d9m r p d K)))
    (𝒰 : Finset (Finset (Fin ((d9m r p d K)+(d9b r p d)) × Fin (d9m r p d K)))) (hIs : Is.card ≤ 2^r)
    (hJ : ∀ i ∈ Is, (Jt i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*(d9m r p d K))
    (hL : ∀ i ∈ Is, (Lt i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*(d9m r p d K))
    (hrow : ∀ i ∈ Is, ∀ x ∈ (univ : Finset (Fin ((d9m r p d K)+(d9b r p d)))),
      ((TheoremP.Light.nbr (Lt i) x univ).card : ℝ) ≤ ((d9m r p d K):ℝ)/(2^50*(6*(r+1) : ℕ)))
    (hcol : ∀ i ∈ Is, ∀ y ∈ (univ : Finset (Fin (d9m r p d K))),
      ((TheoremP.Light.nbc (Lt i) y univ).card : ℝ) ≤ ((d9m r p d K):ℝ)/(2^50*(6*(r+1) : ℕ)))
    (hU : 𝒰.card ≤ (2^r+1)^((d9k r)+1))
    -- the circuit, fixed before the restriction: its literal marks and heavy sets on the M-board
    {a : ℕ} (g : σ → Bool → NetData.Mark (a+(d9b r p d)) a)
    (τ : Restriction (a+(d9b r p d)) a ((d9m r p d K)+(d9b r p d)) (d9m r p d K))
    (Hb : ι → Finset (Vtx ((d9m r p d K)+(d9b r p d)) (d9m r p d K)))
    (hHb : ∀ j, (Hb j).card < 2^20 * (6*(r+1)))
    (query : Restriction ((d9m r p d K)+(d9b r p d)) (d9m r p d K) ((d9n r p d)+(d9b r p d)) (d9n r p d) → State ((d9n r p d)+(d9b r p d)) (d9n r p d) → Term ((d9n r p d)+(d9b r p d)) (d9n r p d) → List (Vtx ((d9n r p d)+(d9b r p d)) (d9n r p d)))
    (sat : Restriction ((d9m r p d K)+(d9b r p d)) (d9m r p d K) ((d9n r p d)+(d9b r p d)) (d9n r p d) → State ((d9n r p d)+(d9b r p d)) (d9n r p d) → List (Vtx ((d9n r p d)+(d9b r p d)) (d9n r p d)))
    (hsatL : ∀ ρ st, (sat ρ st).length ≤ 2 * (d9k r))
    (hqueryL : ∀ ρ st J, (query ρ st J).length ≤ 2 * (d9k r))
    -- H3: the word data
    (bit : ι × Fin (5 * 2^r + 2) → Restriction ((d9m r p d K)+(d9b r p d)) (d9m r p d K) ((d9n r p d)+(d9b r p d)) (d9n r p d) → Finset (E ((d9n r p d)+(d9b r p d)) (d9n r p d)) → E ((d9n r p d)+(d9b r p d)) (d9n r p d) →
      Bool)
    (Wp : ι × Fin (5 * 2^r + 2) → ∀ j, WordParamsX (Restriction ((d9m r p d K)+(d9b r p d)) (d9m r p d K) ((d9n r p d)+(d9b r p d)) (d9n r p d)) ((d9n r p d)+(d9b r p d)) (d9n r p d) j (2*(d9n r p d))
      ((d9n r p d)/4096) (21 * 2^141 * (6*(r+1))))
    -- saturation bounds at the witness
    (hsat : ∀ i, ∀ x : Σ _ : Restriction ((d9m r p d K)+(d9b r p d)) (d9m r p d K) ((d9n r p d)+(d9b r p d)) (d9n r p d), Finset (E ((d9n r p d)+(d9b r p d)) (d9n r p d)), x.1 ∈ (goodΩ (d9_nm r p d K hK) (SBad (n := (d9n r p d)) Is Jt Lt 𝒰 (6*(r+1)))) →
      x.2 ∈ supportFamily (d9n r p d) (d9b r p d) (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (stageFamL r (netBaseD G g τ Hb) x.1 i) (query x.1) (sat x.1) →
      ∀ dd ∈ slotsAux (stageFamL r (netBaseD G g τ Hb) x.1 i) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamL r (netBaseD G g τ Hb) ρ i) query sat x).log.reverse ∅ ∅,
      ((d9n r p d):ℝ) ≤ (dd.1.card : ℝ) ∧ ((dd.1 ∩ dd.2.1).card : ℝ) < ((d9n r p d):ℝ)/4 ∧
        ((dd.1 ∩ dd.2.2).card : ℝ) < ((d9n r p d):ℝ)/4)
    -- H3: the words lie in the extended word set
    (hwords : ∀ i ∈ (univ : Finset (ι × Fin (5 * 2^r + 2))), ∀ j, ∀ y ∈
      ((goodΩ (d9_nm r p d K hK) (SBad (n := (d9n r p d)) Is Jt Lt 𝒰 (6*(r+1)))).sigma fun ρ =>
        (supportFamily (d9n r p d) (d9b r p d) (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (stageFamL r (netBaseD G g τ Hb) ρ i) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        (fun x => transcripts CState.opts CState.next
          (s₀U (fun ρ => stageFamL r (netBaseD G g τ Hb) ρ i) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamL r (netBaseD G g τ Hb) ρ i) query sat) x).slots.length
          (s₀U (fun ρ => stageFamL r (netBaseD G g τ Hb) ρ i) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamL r (netBaseD G g τ Hb) ρ i) query sat) x)),
      mkWordX (TreeSide.ofLog (fun ρ _ => stageFamL r (netBaseD G g τ Hb) ρ i)
          (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamL r (netBaseD G g τ Hb) ρ i) query sat ⟨ρ, T⟩).log)
          (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamL r (netBaseD G g τ Hb) ρ i) query sat ⟨ρ, T⟩).used₀) (bit i)
          (tagF (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun i ρ => stageFamL r (netBaseD G g τ Hb) ρ i) query sat i))
        (Wp i j) y ∈ wordsX j (2*(d9n r p d)) ((d9n r p d)/4096) (21 * 2^141 * (6*(r+1))))
    -- H3: H-inj (`EdgeBase` + `HSound`)
    (hinj : ∀ i ∈ (univ : Finset (ι × Fin (5 * 2^r + 2))), ∀ j, Set.InjOn
      (fun y => enc (EncData.ofRestriction
          (fun ρ T => centersAux (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamL r (netBaseD G g τ Hb) ρ i) query sat ⟨ρ, T⟩).log.reverse)
          (mkWordX (TreeSide.ofLog (fun ρ _ => stageFamL r (netBaseD G g τ Hb) ρ i)
            (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamL r (netBaseD G g τ Hb) ρ i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamL r (netBaseD G g τ Hb) ρ i) query sat ⟨ρ, T⟩).used₀) (bit i)
            (tagF (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun i ρ => stageFamL r (netBaseD G g τ Hb) ρ i) query sat i))
            (Wp i j)))
        (TreeSide.ofLog (fun ρ _ => stageFamL r (netBaseD G g τ Hb) ρ i)
            (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamL r (netBaseD G g τ Hb) ρ i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamL r (netBaseD G g τ Hb) ρ i) query sat ⟨ρ, T⟩).used₀) (bit i)
            (tagF (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun i ρ => stageFamL r (netBaseD G g τ Hb) ρ i) query sat i)) y)
      ↑(((goodΩ (d9_nm r p d K hK) (SBad (n := (d9n r p d)) Is Jt Lt 𝒰 (6*(r+1)))).sigma fun ρ =>
        (supportFamily (d9n r p d) (d9b r p d) (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (stageFamL r (netBaseD G g τ Hb) ρ i) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        fun x => transcripts CState.opts CState.next
          (s₀U (fun ρ => stageFamL r (netBaseD G g τ Hb) ρ i) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamL r (netBaseD G g τ Hb) ρ i) query sat) x).slots.length
          (s₀U (fun ρ => stageFamL r (netBaseD G g τ Hb) ρ i) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamL r (netBaseD G g τ Hb) ρ i) query sat) x))) :
    ∃ ρ ∈ (goodΩ (d9_nm r p d K hK) (SBad (n := (d9n r p d)) Is Jt Lt 𝒰 (6*(r+1)))), ∃ K₀ : ℕ, K₀ + 16 * (d9Δ r p d) ≤ (d9n r p d) ∧
      ∀ (S : System p σ (Alg (ZMod p) ((d9n r p d)+(d9b r p d)) (d9n r p d))) (x : E ((d9n r p d)+(d9b r p d)) (d9n r p d) → σ),
      EdgeMap S x → (∀ s, S.A s = A (ZMod p) (K₀+s)) → (∀ s, S.R s = R (ZMod p) (K₀+s)) →
      (∀ j s, G.depth j = 1 → G.atGate j = .dis s → ∀ c ∈ s,
        NetData.Reads τ ρ S x (val0 G c) (NetData.mark G g c)) →
      ∀ {Fc : CNF σ}, S.Input Fc → ¬ Refutation G Fc := by
  obtain ⟨ρ, hρ, K₀, hKD, main⟩ := d9_netSL r p K d rfl hd rfl rfl rfl rfl rfl hK hK'
    (d9_nm r p d K hK) Is Jt Lt 𝒰 hIs hJ hL hrow hcol hU hs (netBaseD G g τ Hb)
    (fun j => (netBaseD_length G g τ Hb j).trans hs) query sat hsatL hqueryL bit Wp
    hsat hwords hinj
  refine ⟨ρ, hρ, K₀, hKD, fun S x hx ha hr hlit Fc inp => ?_⟩
  refine main S x hx ha hr G hs (fun j => ρ.residual ((children G j).biUnion (mkT G g τ)))
    (fun j => ρ.heavy (Hb j)) (fun _ c => ρ.residual (mkT G g τ c))
    (fun j => DeadOR G g τ j ∨ ¬ Alive ρ (botBase G (mkT G g τ) Hb j)) (fun j s h1 e hk => ?_)
    (fun j s h1 e hk => ?_)
    (fun i s h2 e => by convert netAliveD_odd G g τ Hb ρ (i := i) h2) inp
  · rw [not_or, not_not] at hk
    obtain ⟨hnd, hal⟩ := hk
    have hdis : Disjoint ρ.fixed ((children G j).biUnion (mkT G g τ)) :=
      (alive_termOf_iff ρ _ _).1 hal
    have hb := netAliveD_bot G g τ Hb ρ h1 hnd hal
    have hb0 : (aliveFamily ρ (netBaseD G g τ Hb j))[0]'(by rw [hb]; simp) =
        Leaves.termOf (ρ.residual ((children G j).biUnion (mkT G g τ))) (ρ.heavy (Hb j)) := by
      simp only [hb, List.getElem_singleton, botTerm]
    have hlive : ∀ c ∈ children G j, LiveLit τ (NetData.mark G g c) := fun c hc => by
      by_contra h; exact hnd ⟨c, hc, h⟩
    rw [children_dis G e] at hdis hb0 hlive ⊢
    refine ⟨⟨j, 0, by rw [hb]; simp, hb0⟩, (ρ.heavy_le _).trans_lt (hHb j),
      fun c hc => (hlit j s h1 e c hc).1 ((survives_iff (n := d9n r p d) τ ρ _).2
        ⟨hlive c hc, disjoint_of_subset_right (subset_biUnion_of_mem (mkT G g τ) hc) hdis⟩),
      fun c hc y hy => ?_, fun y hy => ?_⟩
    · unfold Restriction.residual at hy ⊢
      rw [Finset.mem_preimage] at hy ⊢
      exact Finset.mem_biUnion.2 ⟨c, hc, hy⟩
    · unfold Restriction.residual at hy
      rw [Finset.mem_preimage, Finset.mem_biUnion] at hy
      obtain ⟨c, hc, hy⟩ := hy
      refine ⟨c, hc, ?_⟩
      unfold Restriction.residual
      rw [Finset.mem_preimage]; exact hy
  · obtain ⟨c, hc, hcd⟩ : ∃ c ∈ s, ¬ NetData.Survives τ ρ (NetData.mark G g c) := by
      rcases hk with ⟨c, hc, hl⟩ | hk
      · rw [children_dis G e] at hc
        exact ⟨c, hc, fun h => hl ((survives_iff (n := d9n r p d) τ ρ _).1 h).1⟩
      · have hnd : ¬ Disjoint ρ.fixed ((children G j).biUnion (mkT G g τ)) := fun h =>
          hk ((alive_termOf_iff ρ _ _).2 h)
        rw [children_dis G e] at hnd
        by_contra hno
        push Not at hno
        exact hnd ((disjoint_biUnion_right _ _ _).2 fun c hc =>
          ((survives_iff (n := d9n r p d) τ ρ _).1 (hno c hc)).2)
    exact ⟨c, hc, (hlit j s h1 e c hc).2 hcd⟩

open TheoremP.Light TheoremP.Light.Classes in
/-- **A dead OR is 1 under every `ρ`** (the circuit value is unchanged when it is dropped from
its AND): it has a literal that `Reads` sends to the constant 1, so it has the law with value 1
(`joinLaw_one`). -/
theorem deadOR_one {p d a M n : ℕ} [Fact p.Prime] {σ ι : Type} [LinearOrder ι] (G : Net p σ ι d)
    (g : σ → Bool → NetData.Mark (a+b) a) (τ : Restriction (a+b) a (M+b) M)
    (ρ : Restriction (M+b) M (n+b) n) {S : System p σ (Common.Space p n b)} {x : E (n+b) n → σ}
    {j : ι} (hd : DeadOR G g τ j)
    (hlit : ∀ c ∈ children G j, NetData.Reads τ ρ S x (val0 G c) (NetData.mark G g c))
    {Δ : ℕ} {v : Alg (ZMod p) (n+b) n} :
    JoinLaw S Δ (children G j) (val0 G) 1 v := by
  obtain ⟨c, hc, hl⟩ := hd
  exact Leaves.joinLaw_one hc ((hlit c hc).2 fun h => hl ((survives_iff (n := n) τ ρ _).1 h).1)

/-- The original marks as edge sets (`none` ↦ `∅`; such ORs are dead). -/
def mkG {p d a : ℕ} {σ ι : Type} (G : Net p σ ι d) (g : σ → Bool → NetData.Mark (a+b) a) (c : ι) :
    Finset (E (a+b) a) := (NetData.mark G g c).getD ∅

lemma mkT_eq {p d a M : ℕ} {σ ι : Type} (G : Net p σ ι d) (g : σ → Bool → NetData.Mark (a+b) a)
    (τ : Restriction (a+b) a (M+b) M) : mkT G g τ = mkR τ.row τ.col (mkG G g) := by
  funext c; ext e
  simp [mkT, mkR, mkG, TheoremP.Light.mem_relab, Restriction.residual, Restriction.edge]; rfl

/-- **The tiled marks and systems** (`realize_tiles` for any board side `a`). -/
theorem tiles_realize (p n : ℕ) [Fact p.Prime] {a k M : ℕ} {P Q : Type} [Fintype P] [Fintype Q]
    (hk : 1 ≤ k) (hq : k*a ≤ Fintype.card Q) (hl : a+b ≤ Fintype.card P)
    (hp : Fintype.card P ≤ Fintype.card Q + k*b) :
    ∃ g : P × Q → Bool → NetData.Mark (a+b) a, ∀ (K : ℕ) (τ : Restriction (a+b) a (M+b) M)
      (ρ : Restriction (M+b) M (n+b) n),
      ∃ (S : System p (P × Q) (Common.Space p n b)) (x : E (n+b) n → P × Q),
        EdgeMap S x ∧ (∀ s, S.A s = A (ZMod p) (K+s)) ∧ (∀ s, S.R s = R (ZMod p) (K+s)) ∧
        NetData.Atoms g τ ρ S x ∧ RowLaws S := by
  let z : Fin k := ⟨0,hk⟩
  let s := Fintype.card Q - k*a
  let j : Fin (a+b) ↪ TileIndex k (a+b) s :=
    ⟨fun i => .inl (z,i),fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2⟩
  obtain ⟨fp,hf⟩ := NetData.cover_copy (P:=P) j (by rw [Fintype.card_fin]; exact hl)
    (by simp [TileIndex,s,Nat.mul_add]; omega)
  let fh : Q ≃ TileIndex k a s := Fintype.equivOfCardEq (by simp [TileIndex,s]; omega)
  exact ⟨fun y => NetData.tileMark (fp y.1) (fh y.2),fun K τ ρ =>
    NetData.tiled_system p K fp fh z hf τ ρ⟩

/-- **The card conditions at the regime values**: `P = Fin (N+1)`, `Q = Fin N`, `k = 1`, for any
`N ≥ a + b` with `b ≥ 1`. -/
theorem cards_regime {a N : ℕ} (hb : 1 ≤ b) (hN : a + b ≤ N) :
    1 ≤ 1 ∧ 1*a ≤ Fintype.card (Fin N) ∧ a+b ≤ Fintype.card (Fin (N+1)) ∧
      Fintype.card (Fin (N+1)) ≤ Fintype.card (Fin N) + 1*b := by
  simp only [Fintype.card_fin]; omega

open TheoremP.Light TheoremP.Light.Classes in
set_option maxHeartbeats 8000000 in
/-- **`d9_php` with `realize` discharged** (lead's option (A)): the marks come from the tiling
(`tiles_realize`), the first matching is a restriction `τ` (`firstRestriction`), dead ORs are
dropped before `ρ` (`netBaseD`), and every system with `Atoms` and `RowLaws` comes from
`tiled_system`.  The card conditions `1 ≤ k`, `k·2M ≤ |Q|`, `2M + b ≤ |P|`, `|P| ≤ |Q| + k b`
are hypotheses (`cards_regime`: they hold for `FPHP(N+1, N)`, `N ≥ 2M + b`). -/
theorem d9_phpSD (r p K d : ℕ) [Fact p.Prime] (hd : 2 ≤ d) (hK : 2^162 ≤ K) (hK' : K ≤ 2^230)
    {P Q ι : Type} [Fintype P] [Fintype Q] [Fintype ι] [LinearOrder ι] (G : Net p (P × Q) ι d)
    (hs : Fintype.card ι ≤ 2^r)
    {kt : ℕ} (hkt : 1 ≤ kt) (hq : kt*(2*(d9m r p d K)) ≤ Fintype.card Q)
    (hl : 2*(d9m r p d K)+(d9b r p d) ≤ Fintype.card P) (hp : Fintype.card P ≤ Fintype.card Q + kt*(d9b r p d)) :
    ∃ g : P × Q → Bool → NetData.Mark (2*(d9m r p d K)+(d9b r p d)) (2*(d9m r p d K)),
    ∃ τ : Restriction (2*(d9m r p d K)+(d9b r p d)) (2*(d9m r p d K)) ((d9m r p d K)+(d9b r p d)) (d9m r p d K),
      (∀ i ∈ unhit G (mkG G g) τ.fixed,
        (JtR G τ.row τ.col (mkG G g) i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*(d9m r p d K)) ∧
      ∀ (Gt₀ Lt₀ : ι → Finset (Fin (2*(d9m r p d K)+(d9b r p d)) × Fin (2*(d9m r p d K))))
    (hL₀ : ∀ i ∈ unhit G (mkG G g) τ.fixed, (Lt₀ i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*(d9m r p d K))
    (hrow₀ : ∀ i ∈ unhit G (mkG G g) τ.fixed, ∀ x, ((TheoremP.Light.nbr (Lt₀ i) x univ).card : ℝ) ≤ ((d9m r p d K):ℝ)/(2^50*(6*(r+1) : ℕ)))
    (hcol₀ : ∀ i ∈ unhit G (mkG G g) τ.fixed, ∀ y, ((TheoremP.Light.nbc (Lt₀ i) y univ).card : ℝ) ≤ ((d9m r p d K):ℝ)/(2^50*(6*(r+1) : ℕ)))
    (query : Restriction ((d9m r p d K)+(d9b r p d)) (d9m r p d K) ((d9n r p d)+(d9b r p d)) (d9n r p d) → State ((d9n r p d)+(d9b r p d)) (d9n r p d) → Term ((d9n r p d)+(d9b r p d)) (d9n r p d) → List (Vtx ((d9n r p d)+(d9b r p d)) (d9n r p d)))
    (sat : Restriction ((d9m r p d K)+(d9b r p d)) (d9m r p d K) ((d9n r p d)+(d9b r p d)) (d9n r p d) → State ((d9n r p d)+(d9b r p d)) (d9n r p d) → List (Vtx ((d9n r p d)+(d9b r p d)) (d9n r p d)))
    (hsatL : ∀ ρ st, (sat ρ st).length ≤ 2 * (d9k r))
    (hqueryL : ∀ ρ st J, (query ρ st J).length ≤ 2 * (d9k r))
    -- H3: the word data
    (bit : ι × Fin (5 * 2^r + 2) → Restriction ((d9m r p d K)+(d9b r p d)) (d9m r p d K) ((d9n r p d)+(d9b r p d)) (d9n r p d) → Finset (E ((d9n r p d)+(d9b r p d)) (d9n r p d)) → E ((d9n r p d)+(d9b r p d)) (d9n r p d) →
      Bool)
    (Wp : ι × Fin (5 * 2^r + 2) → ∀ j, WordParamsX (Restriction ((d9m r p d K)+(d9b r p d)) (d9m r p d K) ((d9n r p d)+(d9b r p d)) (d9n r p d)) ((d9n r p d)+(d9b r p d)) (d9n r p d) j (2*(d9n r p d))
      ((d9n r p d)/4096) (21 * 2^141 * (6*(r+1))))
    -- saturation bounds at the witness
    (hsat : ∀ i, ∀ x : Σ _ : Restriction ((d9m r p d K)+(d9b r p d)) (d9m r p d K) ((d9n r p d)+(d9b r p d)) (d9n r p d), Finset (E ((d9n r p d)+(d9b r p d)) (d9n r p d)), x.1 ∈ (goodΩ (d9_nm r p d K hK) (SBad (n := (d9n r p d)) (unhit G (mkG G g) τ.fixed) (CtR G (mkG G g) τ.fixed τ.row τ.col) (fun i => TheoremP.Light.relab τ.row τ.col (Lt₀ i)) (TheoremP.Light.padU (fun i => TheoremP.Light.relab τ.row τ.col (Gt₀ i)) (d9k r)) (6*(r+1)))) →
      x.2 ∈ supportFamily (d9n r p d) (d9b r p d) (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (stageFamL r (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) x.1 i) (query x.1) (sat x.1) →
      ∀ dd ∈ slotsAux (stageFamL r (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) x.1 i) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamL r (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) ρ i) query sat x).log.reverse ∅ ∅,
      ((d9n r p d):ℝ) ≤ (dd.1.card : ℝ) ∧ ((dd.1 ∩ dd.2.1).card : ℝ) < ((d9n r p d):ℝ)/4 ∧
        ((dd.1 ∩ dd.2.2).card : ℝ) < ((d9n r p d):ℝ)/4)
    -- H3: the words lie in the extended word set
    (hwords : ∀ i ∈ (univ : Finset (ι × Fin (5 * 2^r + 2))), ∀ j, ∀ y ∈
      ((goodΩ (d9_nm r p d K hK) (SBad (n := (d9n r p d)) (unhit G (mkG G g) τ.fixed) (CtR G (mkG G g) τ.fixed τ.row τ.col) (fun i => TheoremP.Light.relab τ.row τ.col (Lt₀ i)) (TheoremP.Light.padU (fun i => TheoremP.Light.relab τ.row τ.col (Gt₀ i)) (d9k r)) (6*(r+1)))).sigma fun ρ =>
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
      ↑(((goodΩ (d9_nm r p d K hK) (SBad (n := (d9n r p d)) (unhit G (mkG G g) τ.fixed) (CtR G (mkG G g) τ.fixed τ.row τ.col) (fun i => TheoremP.Light.relab τ.row τ.col (Lt₀ i)) (TheoremP.Light.padU (fun i => TheoremP.Light.relab τ.row τ.col (Gt₀ i)) (d9k r)) (6*(r+1)))).sigma fun ρ =>
        (supportFamily (d9n r p d) (d9b r p d) (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (stageFamL r (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) ρ i) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        fun x => transcripts CState.opts CState.next
          (s₀U (fun ρ => stageFamL r (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) ρ i) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamL r (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) ρ i) query sat) x).slots.length
          (s₀U (fun ρ => stageFamL r (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) ρ i) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (fun ρ => stageFamL r (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col)) ρ i) query sat) x))),
      ∀ {F : CNF (P × Q)}, F ⊆ FPHPT P Q → ¬ Refutation G F := by
  obtain ⟨-, -, -, -, -, -, -, -, hbn⟩ := window_numbers p (r := r) (t := 6*(r+1)) hd rfl rfl rfl
    rfl rfl
  have hb1 : 1 ≤ (d9b r p d) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hnm := d9_nm r p d K hK
  have hbM : (d9b r p d) ≤ (d9m r p d K) := hbn.trans hnm
  have hM : 0 < (d9m r p d K) := lt_of_lt_of_le hb1 hbM
  obtain ⟨g, hreal⟩ := tiles_realize (b := d9b r p d) (M := d9m r p d K) p (d9n r p d) hkt hq hl hp
  obtain ⟨H, U, V, hr, eU, eV, hU1, hU2, hV1, hV2, hJ0⟩ := first_matching_fin (F := forbO G (mkG G g))
    (I := univ.filter fun j => G.depth j = 1) (X := (univ : Finset (Fin (2*(d9m r p d K)+(d9b r p d)))))
    (Y := (univ : Finset (Fin (2*(d9m r p d K))))) (r := r) rfl
    ((card_le_univ _).trans (by simpa using hs)) hM hbM (by simp) (by simp)
  let τ := firstRestriction hr eU eV hU1 hU2 hV1 hV2
  have hJ : ∀ i ∈ unhit G (mkG G g) τ.fixed,
      (JtR G τ.row τ.col (mkG G g) i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*(d9m r p d K) := by
    intro i hi
    simp only [unhit, mem_filter, mem_univ, true_and] at hi
    rw [JtR_eq]
    exact hJ0 i (by simp [hi.1]) hi.2
  refine ⟨g, τ, hJ, ?_⟩
  intro Gt₀ Lt₀ hL₀ hrow₀ hcol₀ query sat hsatL hqueryL bit Wp hsat hwords hinj F hF
  obtain ⟨hL, hrow, hcol, hU⟩ := orig_inputsS (k := d9k r) τ.row τ.col Gt₀ Lt₀ (unhit G (mkG G g) τ.fixed) hL₀ hrow₀ hcol₀ hs
  have hHb : ∀ j, (HbR G (mkG G g) τ.fixed τ.row τ.col j).card < 2^20 * (6*(r+1)) := by
    intro j
    unfold HbR
    split_ifs with hj
    · exact denseV_card hM (by omega) _ (hJ j hj)
    · simp
  obtain ⟨ρ, hρ, K₀, hKD, main⟩ := d9_finalSD r p K d hd hK hK' G hs (unhit G (mkG G g) τ.fixed)
    (CtR G (mkG G g) τ.fixed τ.row τ.col) _ _ ((card_le_univ _).trans hs) (CtR_card _ _ _ _ _ hJ) (fun i hi => hL i hi)
    (fun i hi x _ => by exact_mod_cast hrow i hi x) (fun i hi y _ => by exact_mod_cast hcol i hi y) hU
    g τ (HbR G (mkG G g) τ.fixed τ.row τ.col) hHb query sat hsatL hqueryL bit Wp hsat hwords hinj
  obtain ⟨S, x, hx, ha, hr', atoms, row⟩ := hreal K₀ τ ρ
  refine main S x hx ha hr' (fun j s h1 e c hc => ?_) (fun C hC => row.input C (hF hC))
  exact NetData.zero_reads (G := G) atoms (values G (fun _ => 0)).choose_spec (fun _ _ => rfl)
    (by have := G.lowerOr e c hc; omega)

end TheoremP.Mobius.Stage
