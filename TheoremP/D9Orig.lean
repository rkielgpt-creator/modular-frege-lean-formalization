module

public import TheoremP.D9MainS
public import TheoremP.D9PHP

@[expose] public section

/-!
# The original-board inputs `hL`, `hrow`, `hcol`, `hU`, inherited under the first matching;
# killed terms of the circuit (A3-50 answer)

Prior art checked (23 Dec, 00:40 UTC): GPT's A3-50 answer, as the lead read it on p-vs-np-research
#502: the edge count `≤ 4096 t M` (MS l. 7), the low degrees `≤ M/(2^50 t)` (l. 19, 23) and the
union count `≤ (S+1)^(k+1)` (l. 24) are original-board inputs, with the old `M`, inherited under
restriction with no reclassification.  `card_relab_le`, `first_matching_fin` (D9FirstFin, constant
seat) relabel the remaining board; `d9_php` (mine) takes `hL hrow hcol hU` on the M-board.  No
other seat's file is edited.

* `relab_card_le`, `nbr_relab_le`, `nbc_relab_le`: relabelling (any injective `eU`, `eV`) does
  not raise the edge count or any row/column degree.
* `padU L k`: the unions of `k+1` padded positions (`Option ι`, `none` = `∅`).
  `padU_card`: `≤ (|ι|+1)^(k+1)`.  `mem_padU`: every union of at most `k+1` of the `L i` is in it.
  `relab_padU`: `padU` of the relabelled sets is the relabelling of `padU` of the originals (the
  union count is inherited).
* **`orig_inputs`**: from original-board `Lt₀` with `|Lt₀ i| ≤ 4096 t M` and degrees
  `≤ M/(2^50 t)` on the `(2M+b) × 2M` board, the relabelled `Lt = relab eU eV ∘ Lt₀` and
  `𝒰 = padU Lt (k)` satisfy `d9_php`'s `hL`, `hrow`, `hcol`, `hU` (with `|ι| ≤ 2^r`), for all
  `i`, with the same old `M` (no reclassification).
* **`d9_phpO`**: `d9_php` with `hL hrow hcol hU` discharged: it takes original-board `Lt₀` with
  the A3-50 bounds and uses `Lt = relab eU eV ∘ Lt₀`, `𝒰 = padU (relab eU eV ∘ Gt₀) (d9k r)`.
  **Two families** (lead's ruling, 23 Dec, referee's split): `Gt₀` (to be `lightO`) gives the
  unions `𝒰` (and is the class family `Jt` of `clsO`); `Lt₀` (to be `lowO`, the light edges with
  both ends unclassed) is the low graph of property 3, the only family with low degrees (MS l. 23).
* **`alive_termOf_iff`** (for `hbot`, item 3): the term of an OR with forbidden set `Jset` is
  alive at `ρ` iff `ρ.fixed` misses `Jset`.  So an OR of the original net is killed by `ρ` exactly
  when one of its literals has an edge in `ρ.fixed`, i.e. is the constant 1 under `ρ`; when it is
  alive every literal stays a literal on the residual (edges at a matched vertex give the empty
  residual, the `zero` literal).  Depths: the port never recomputes depth after restriction;
  `d9_net`, `d9_final`, `d9_php` read `G.depth`/`G.atGate` of the original net throughout.

Written by the Lean seat on the 6d−9 port (thread session, Opus 5.5), P vs NP team (account 3),
23 Dec 2026.  HELD, H10.  Trust: F once built.
-/

noncomputable section
namespace TheoremP.Light
open Finset Classical

variable {α β ι : Type} [DecidableEq α] [DecidableEq β]

lemma relab_card_le [Fintype α] [Fintype β] {p q : ℕ} (eU : Fin p ↪ α) (eV : Fin q ↪ β)
    (F : Finset (α × β)) :
    (relab eU eV F ∩ univ ×ˢ univ).card ≤ (F ∩ univ ×ˢ univ).card :=
  card_relab_le eU eV (fun _ => mem_univ _) (fun _ => mem_univ _) F

lemma nbr_relab_le [Fintype β] {p q : ℕ} (eU : Fin p ↪ α) (eV : Fin q ↪ β) (F : Finset (α × β))
    (x : Fin p) : (nbr (relab eU eV F) x univ).card ≤ (nbr F (eU x) univ).card := by
  refine card_le_card_of_injOn eV (fun y hy => ?_) eV.injective.injOn
  simp only [nbr, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_relab] at hy ⊢
  exact hy

lemma nbc_relab_le [Fintype α] {p q : ℕ} (eU : Fin p ↪ α) (eV : Fin q ↪ β) (F : Finset (α × β))
    (y : Fin q) : (nbc (relab eU eV F) y univ).card ≤ (nbc F (eV y) univ).card := by
  refine card_le_card_of_injOn eU (fun x hx => ?_) eU.injective.injOn
  simp only [nbc, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_relab] at hx ⊢
  exact hx

/-- The unions of `k+1` padded positions. -/
def padU {X : Type} [DecidableEq X] [Fintype ι] (L : ι → Finset X) (k : ℕ) : Finset (Finset X) :=
  univ.image fun f : Fin (k+1) → Option ι => univ.biUnion fun j => (f j).elim ∅ L

lemma padU_card {X : Type} [DecidableEq X] [Fintype ι] (L : ι → Finset X) (k : ℕ) :
    (padU L k).card ≤ (Fintype.card ι + 1)^(k+1) := by
  unfold padU
  refine card_image_le.trans ?_
  simp [Fintype.card_option]

lemma mem_padU {X : Type} [DecidableEq X] [Fintype ι] (L : ι → Finset X) (k : ℕ) (S : Finset ι)
    (hS : S.card ≤ k+1) : S.biUnion L ∈ padU L k := by
  unfold padU
  refine mem_image.2 ⟨fun j => S.toList[j.1]?, mem_univ _, ?_⟩
  ext e
  simp only [mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    cases h : S.toList[j.1]? with
    | none => rw [h] at hj; simp at hj
    | some i =>
      rw [h] at hj
      exact ⟨i, Finset.mem_toList.1 (List.mem_of_getElem? h), hj⟩
  · rintro ⟨i, hi, he⟩
    obtain ⟨j, hj, hji⟩ := List.getElem_of_mem (Finset.mem_toList.2 hi)
    have hj' : j < k+1 := by rw [Finset.length_toList] at hj; omega
    refine ⟨⟨j, hj'⟩, ?_⟩
    simp only [List.getElem?_eq_getElem hj, hji, Option.elim]
    exact he

lemma relab_biUnion {p q : ℕ} {κ : Type} (eU : Fin p ↪ α) (eV : Fin q ↪ β) (s : Finset κ)
    (L : κ → Finset (α × β)) : relab eU eV (s.biUnion L) = s.biUnion fun j => relab eU eV (L j) := by
  ext x; simp [mem_relab]

lemma relab_padU [Fintype ι] {p q : ℕ} (eU : Fin p ↪ α) (eV : Fin q ↪ β)
    (L : ι → Finset (α × β)) (k : ℕ) :
    padU (fun i => relab eU eV (L i)) k = (padU L k).image (relab eU eV) := by
  unfold padU
  rw [image_image]
  refine image_congr fun f _ => ?_
  simp only [Function.comp_apply, relab_biUnion]
  refine biUnion_congr rfl fun j _ => ?_
  cases f j <;> simp [relab]; rfl

end TheoremP.Light

namespace TheoremP.Mobius.Stage
open Finset Classical Matching
open TheoremP.Light (relab padU padU_card relab_card_le nbr_relab_le nbc_relab_le)

/-- **The original-board inputs, inherited.** -/
theorem orig_inputs {ι : Type} [Fintype ι] {M B M' B' t r k : ℕ}
    (eU : Fin (M'+B') ↪ Fin (2*M+B)) (eV : Fin M' ↪ Fin (2*M))
    (Gt₀ Lt₀ : ι → Finset (Fin (2*M+B) × Fin (2*M)))
    (hL₀ : ∀ i, (Lt₀ i ∩ univ ×ˢ univ).card ≤ 4096*t*M)
    (hrow₀ : ∀ i x, ((TheoremP.Light.nbr (Lt₀ i) x univ).card : ℝ) ≤ (M:ℝ)/(2^50*t))
    (hcol₀ : ∀ i y, ((TheoremP.Light.nbc (Lt₀ i) y univ).card : ℝ) ≤ (M:ℝ)/(2^50*t))
    (hι : Fintype.card ι ≤ 2^r) :
    (∀ i, ((fun i => relab eU eV (Lt₀ i)) i ∩ univ ×ˢ univ).card ≤ 4096*t*M) ∧
    (∀ i (x : Fin (M'+B')), ((TheoremP.Light.nbr (relab eU eV (Lt₀ i)) x univ).card : ℝ) ≤ (M:ℝ)/(2^50*t)) ∧
    (∀ i (y : Fin M'), ((TheoremP.Light.nbc (relab eU eV (Lt₀ i)) y univ).card : ℝ) ≤ (M:ℝ)/(2^50*t)) ∧
    (padU (fun i => relab eU eV (Gt₀ i)) k).card ≤ (2^r+1)^(k+1) := by
  refine ⟨fun i => (relab_card_le eU eV _).trans (hL₀ i), fun i x => ?_, fun i y => ?_, ?_⟩
  · exact le_trans (by exact_mod_cast nbr_relab_le eU eV _ x) (hrow₀ i (eU x))
  · exact le_trans (by exact_mod_cast nbc_relab_le eU eV _ y) (hcol₀ i (eV y))
  · exact (padU_card _ k).trans (Nat.pow_le_pow_left (by omega) _)

/-- `orig_inputs` on a set `S` of ORs only (`d9_php` needs `hL`, `hrow`, `hcol` only on the
unhit ORs). -/
theorem orig_inputsS {ι : Type} [Fintype ι] {M B M' B' t r k : ℕ}
    (eU : Fin (M'+B') ↪ Fin (2*M+B)) (eV : Fin M' ↪ Fin (2*M))
    (Gt₀ Lt₀ : ι → Finset (Fin (2*M+B) × Fin (2*M))) (S : Finset ι)
    (hL₀ : ∀ i ∈ S, (Lt₀ i ∩ univ ×ˢ univ).card ≤ 4096*t*M)
    (hrow₀ : ∀ i ∈ S, ∀ x, ((TheoremP.Light.nbr (Lt₀ i) x univ).card : ℝ) ≤ (M:ℝ)/(2^50*t))
    (hcol₀ : ∀ i ∈ S, ∀ y, ((TheoremP.Light.nbc (Lt₀ i) y univ).card : ℝ) ≤ (M:ℝ)/(2^50*t))
    (hι : Fintype.card ι ≤ 2^r) :
    (∀ i ∈ S, ((fun i => relab eU eV (Lt₀ i)) i ∩ univ ×ˢ univ).card ≤ 4096*t*M) ∧
    (∀ i ∈ S, ∀ (x : Fin (M'+B')), ((TheoremP.Light.nbr (relab eU eV (Lt₀ i)) x univ).card : ℝ) ≤ (M:ℝ)/(2^50*t)) ∧
    (∀ i ∈ S, ∀ (y : Fin M'), ((TheoremP.Light.nbc (relab eU eV (Lt₀ i)) y univ).card : ℝ) ≤ (M:ℝ)/(2^50*t)) ∧
    (padU (fun i => relab eU eV (Gt₀ i)) k).card ≤ (2^r+1)^(k+1) := by
  refine ⟨fun i hi => (relab_card_le eU eV _).trans (hL₀ i hi), fun i hi x => ?_, fun i hi y => ?_, ?_⟩
  · exact le_trans (by exact_mod_cast nbr_relab_le eU eV _ x) (hrow₀ i hi (eU x))
  · exact le_trans (by exact_mod_cast nbc_relab_le eU eV _ y) (hcol₀ i hi (eV y))
  · exact (padU_card _ k).trans (Nat.pow_le_pow_left (by omega) _)

variable {a b m n : ℕ}

/-- **An OR's term is alive iff `ρ.fixed` misses its forbidden set.** -/
theorem alive_termOf_iff (ρ : Restriction a b m n) (Jset : Finset (E a b))
    (Hs : Finset (Vtx a b)) : Alive ρ (Leaves.termOf Jset Hs) ↔ Disjoint ρ.fixed Jset := by
  unfold Alive Leaves.termOf
  simp only [edgesAt, mem_sdiff, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine disjoint_left.2 fun e he heJ => ?_
    by_cases hw : ∃ w ∈ Hs, At w e
    · obtain ⟨w, hw, hat⟩ := hw
      exact (h1 w hw e he hat).2 heJ
    · push Not at hw
      exact disjoint_left.1 h2 he (mem_filter.2 ⟨heJ, fun w hw' hat => hw w hw' hat⟩)
  · intro h
    refine ⟨fun w _ e he hat => ⟨hat, disjoint_left.1 h he⟩, ?_⟩
    exact disjoint_of_subset_right (filter_subset _ _) h

open Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF TheoremP.Graded.D9Assembly
  TheoremP.Mobius.NetData TheoremP.Graded.LocalGate MvPolynomial TheoremP.Light TheoremP.Light.Classes in
/-- **`d9_php` from original-board `Lt₀`** (A3-50: old `M`, inherited, `𝒰` = padded unions). -/
theorem d9_phpO (r p K d : ℕ) [Fact p.Prime] (hd : 2 ≤ d) (hK : 2^162 ≤ K) (hK' : K ≤ 2^230)
    {P Q ι : Type} [Fintype Q] [Fintype ι] [LinearOrder ι] (G : Net p (P × Q) ι d)
    (hs : Fintype.card ι ≤ 2^r)
    (mkO : ι → Finset (E (2*(d9m r p d K)+(d9b r p d)) (2*(d9m r p d K)))) :
    ∃ H U V, Restricts (univ : Finset (Fin (2*(d9m r p d K)+(d9b r p d)))) (univ : Finset (Fin (2*(d9m r p d K)))) (d9m r p d K) H U V ∧
    ∃ (eU : Fin ((d9m r p d K)+(d9b r p d)) ↪ Fin (2*(d9m r p d K)+(d9b r p d))) (eV : Fin (d9m r p d K) ↪ Fin (2*(d9m r p d K))),
      ∀ (Gt₀ Lt₀ : ι → Finset (Fin (2*(d9m r p d K)+(d9b r p d)) × Fin (2*(d9m r p d K))))
    (hL₀ : ∀ i, (Lt₀ i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*(d9m r p d K))
    (hrow₀ : ∀ i x, ((TheoremP.Light.nbr (Lt₀ i) x univ).card : ℝ) ≤ ((d9m r p d K):ℝ)/(2^50*(6*(r+1) : ℕ)))
    (hcol₀ : ∀ i y, ((TheoremP.Light.nbc (Lt₀ i) y univ).card : ℝ) ≤ ((d9m r p d K):ℝ)/(2^50*(6*(r+1) : ℕ)))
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
    (hsat : ∀ i, ∀ x : Σ _ : Restriction ((d9m r p d K)+(d9b r p d)) (d9m r p d K) ((d9n r p d)+(d9b r p d)) (d9n r p d), Finset (E ((d9n r p d)+(d9b r p d)) (d9n r p d)),
      x.2 ∈ supportFamily (d9n r p d) (d9b r p d) (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (FD r (netLists (d9n r p d) G (mkR eU eV mkO) (HbR G mkO H eU eV)) i x.1) (query x.1) (sat x.1) →
      ∀ dd ∈ slotsAux (FD r (netLists (d9n r p d) G (mkR eU eV mkO) (HbR G mkO H eU eV)) i x.1) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (FD r (netLists (d9n r p d) G (mkR eU eV mkO) (HbR G mkO H eU eV)) i) query sat x).log.reverse ∅ ∅,
      ((d9n r p d):ℝ) ≤ (dd.1.card : ℝ) ∧ ((dd.1 ∩ dd.2.1).card : ℝ) < ((d9n r p d):ℝ)/4 ∧
        ((dd.1 ∩ dd.2.2).card : ℝ) < ((d9n r p d):ℝ)/4)
    -- H3: the words lie in the extended word set
    (hwords : ∀ i ∈ (univ : Finset (ι × Fin (5 * 2^r + 2))), ∀ j, ∀ y ∈
      ((goodΩ (d9_nm r p d K hK) (SBad (n := (d9n r p d)) (unhit G mkO H) (CtR G mkO H eU eV) (fun i => TheoremP.Light.relab eU eV (Lt₀ i)) (TheoremP.Light.padU (fun i => TheoremP.Light.relab eU eV (Gt₀ i)) (d9k r)) (6*(r+1)))).sigma fun ρ =>
        (supportFamily (d9n r p d) (d9b r p d) (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (FD r (netLists (d9n r p d) G (mkR eU eV mkO) (HbR G mkO H eU eV)) i ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        (fun x => transcripts CState.opts CState.next
          (s₀U (FD r (netLists (d9n r p d) G (mkR eU eV mkO) (HbR G mkO H eU eV)) i) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (FD r (netLists (d9n r p d) G (mkR eU eV mkO) (HbR G mkO H eU eV)) i) query sat) x).slots.length
          (s₀U (FD r (netLists (d9n r p d) G (mkR eU eV mkO) (HbR G mkO H eU eV)) i) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (FD r (netLists (d9n r p d) G (mkR eU eV mkO) (HbR G mkO H eU eV)) i) query sat) x)),
      mkWordX (TreeSide.ofLog (fun ρ _ => FD r (netLists (d9n r p d) G (mkR eU eV mkO) (HbR G mkO H eU eV)) i ρ)
          (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (FD r (netLists (d9n r p d) G (mkR eU eV mkO) (HbR G mkO H eU eV)) i) query sat ⟨ρ, T⟩).log)
          (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (FD r (netLists (d9n r p d) G (mkR eU eV mkO) (HbR G mkO H eU eV)) i) query sat ⟨ρ, T⟩).used₀) (bit i)
          (tagD r (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (netLists (d9n r p d) G (mkR eU eV mkO) (HbR G mkO H eU eV)) query sat i))
        (Wp i j) y ∈ wordsX j (2*(d9n r p d)) ((d9n r p d)/4096) (21 * 2^141 * (6*(r+1))))
    -- H3: H-inj (`EdgeBase` + `HSound`)
    (hinj : ∀ i ∈ (univ : Finset (ι × Fin (5 * 2^r + 2))), ∀ j, Set.InjOn
      (fun y => enc (EncData.ofRestriction
          (fun ρ T => centersAux (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (FD r (netLists (d9n r p d) G (mkR eU eV mkO) (HbR G mkO H eU eV)) i) query sat ⟨ρ, T⟩).log.reverse)
          (mkWordX (TreeSide.ofLog (fun ρ _ => FD r (netLists (d9n r p d) G (mkR eU eV mkO) (HbR G mkO H eU eV)) i ρ)
            (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (FD r (netLists (d9n r p d) G (mkR eU eV mkO) (HbR G mkO H eU eV)) i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (FD r (netLists (d9n r p d) G (mkR eU eV mkO) (HbR G mkO H eU eV)) i) query sat ⟨ρ, T⟩).used₀) (bit i)
            (tagD r (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (netLists (d9n r p d) G (mkR eU eV mkO) (HbR G mkO H eU eV)) query sat i))
            (Wp i j)))
        (TreeSide.ofLog (fun ρ _ => FD r (netLists (d9n r p d) G (mkR eU eV mkO) (HbR G mkO H eU eV)) i ρ)
            (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (FD r (netLists (d9n r p d) G (mkR eU eV mkO) (HbR G mkO H eU eV)) i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (FD r (netLists (d9n r p d) G (mkR eU eV mkO) (HbR G mkO H eU eV)) i) query sat ⟨ρ, T⟩).used₀) (bit i)
            (tagD r (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (netLists (d9n r p d) G (mkR eU eV mkO) (HbR G mkO H eU eV)) query sat i)) y)
      ↑(((goodΩ (d9_nm r p d K hK) (SBad (n := (d9n r p d)) (unhit G mkO H) (CtR G mkO H eU eV) (fun i => TheoremP.Light.relab eU eV (Lt₀ i)) (TheoremP.Light.padU (fun i => TheoremP.Light.relab eU eV (Gt₀ i)) (d9k r)) (6*(r+1)))).sigma fun ρ =>
        (supportFamily (d9n r p d) (d9b r p d) (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (FD r (netLists (d9n r p d) G (mkR eU eV mkO) (HbR G mkO H eU eV)) i ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        fun x => transcripts CState.opts CState.next
          (s₀U (FD r (netLists (d9n r p d) G (mkR eU eV mkO) (HbR G mkO H eU eV)) i) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (FD r (netLists (d9n r p d) G (mkR eU eV mkO) (HbR G mkO H eU eV)) i) query sat) x).slots.length
          (s₀U (FD r (netLists (d9n r p d) G (mkR eU eV mkO) (HbR G mkO H eU eV)) i) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (FD r (netLists (d9n r p d) G (mkR eU eV mkO) (HbR G mkO H eU eV)) i) query sat) x))),
      (∀ K₀, K₀ + 16 * (d9Δ r p d) ≤ (d9n r p d) → ∀ ρ ∈ (goodΩ (d9_nm r p d K hK) (SBad (n := (d9n r p d)) (unhit G mkO H) (CtR G mkO H eU eV) (fun i => TheoremP.Light.relab eU eV (Lt₀ i)) (TheoremP.Light.padU (fun i => TheoremP.Light.relab eU eV (Gt₀ i)) (d9k r)) (6*(r+1)))),
        ∃ (S : System p (P × Q) (Alg (ZMod p) ((d9n r p d)+(d9b r p d)) (d9n r p d))) (x : E ((d9n r p d)+(d9b r p d)) (d9n r p d) → P × Q),
          EdgeMap S x ∧ (∀ s, S.A s = A (ZMod p) (K₀+s)) ∧ (∀ s, S.R s = R (ZMod p) (K₀+s)) ∧
          (∀ j s, G.depth j = 1 → G.atGate j = .dis s → ∀ c ∈ s,
            Literal S x (val0 G c) (ρ.residual ((mkR eU eV mkO) c))) ∧ RowLaws S) →
      ∀ {F : CNF (P × Q)}, F ⊆ FPHPT P Q → ¬ Refutation G F := by
  obtain ⟨H, U, V, hr, eU, eV, h⟩ := d9_php r p K d hd hK hK' G hs mkO
  refine ⟨H, U, V, hr, eU, eV, fun Gt₀ Lt₀ hL₀ hrow₀ hcol₀ => ?_⟩
  obtain ⟨hL, hrow, hcol, hU⟩ := orig_inputs (k := d9k r) eU eV Gt₀ Lt₀ hL₀ hrow₀ hcol₀ hs
  exact h _ _ (fun i _ => hL i) (fun i _ x _ => by exact_mod_cast hrow i x)
    (fun i _ y _ => by exact_mod_cast hcol i y) hU

end TheoremP.Mobius.Stage
