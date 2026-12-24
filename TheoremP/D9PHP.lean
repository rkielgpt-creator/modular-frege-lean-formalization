module

public import TheoremP.D9Net
public import TheoremP.D9FirstFin
public import TheoremP.D9Dense
public import TheoremP.NetPHP

@[expose] public section

/-!
# The 6d−9 port for functional pigeonhole nets: first matching, dense sets and the input

Prior art checked (23 Dec, 00:10 UTC): `D9Net.d9_final` takes, on the M-board
`Fin (m+b) × Fin m`, the circuit's terms `Is`/`Jt` with `hJ` (≤ 4096·t·m edges), heavy sets with
`hHb` (< 2^20 t), and `S.Input` per system.  `D9FirstFin.first_matching_fin` (constant seat,
PR 921) gives `hJ` on the relabelled board after the first matching (MS l. 7); `D9Dense.dense_le`
bounds the dense vertices by 819200 t < 2^20 t (MS l. 9); `GradedBoard.RowLaws.input` gives
`S.Input (FPHPT P Q)`, and `NetPHP.functional_net` takes systems through `Realizes`.  Nothing
composes them for D9.  This file does; other seats' files are untouched.

* `forbO`, `unhit`, `mkR`, `JtR`, `denseV`, `HbR`: the circuit's forbidden sets on the original
  `(2M+b) × 2M` board (the union of its children's marks `mkO`), the depth-1 ORs the first matching
  leaves unhit, the marks and forbidden sets relabelled to the M-board, the dense vertices
  (rows and columns of degree > M/100 in the term), and the heavy sets (dense on unhit terms).
* `d9_php`: for a net over `P × Q` with ≤ 2^r gates and marks `mkO`: there is a first matching
  such that, for any low parts and unions with `hL hrow hcol hU` and the D9 inputs, if every
  restriction `ρ` of the good event and every shift can be realised by a system with the literal
  reading `hlit` and the row laws (`Realizes`, as in `functional_net`), the net refutes no
  `F ⊆ FPHPT P Q`.  `hJ`, `hIs`, `hHb` and `inp` are discharged.

Written by the thread "Check the research companion against the repo" (account 3),
23 Dec 2026.  Trust: F once built.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF
  TheoremP.Graded.D9Assembly TheoremP.Mobius.NetData TheoremP.Graded.LocalGate MvPolynomial
  TheoremP.Light TheoremP.Light.Classes

/-- The forbidden set of gate `j` on the original board: the union of its children's marks. -/
def forbO {p d a c : ℕ} {σ ι : Type} (G : Net p σ ι d) (mkO : ι → Finset (E a c)) (j : ι) :
    Finset (E a c) := (children G j).biUnion mkO

/-- The ORs of depth 1 that the first matching `H` leaves unhit. -/
def unhit {p d a c : ℕ} {σ ι : Type} [Fintype ι] (G : Net p σ ι d) (mkO : ι → Finset (E a c))
    (H : Finset (E a c)) : Finset ι :=
  univ.filter fun j => G.depth j = 1 ∧ Disjoint (forbO G mkO j) H

/-- The marks relabelled to the M-board. -/
def mkR {a c M B : ℕ} {ι : Type} (eU : Fin (M+B) ↪ Fin a) (eV : Fin M ↪ Fin c)
    (mkO : ι → Finset (E a c)) : ι → Finset (E (M+B) M) := fun j => relab eU eV (mkO j)

/-- The forbidden sets on the M-board. -/
def JtR {p d a c M B : ℕ} {σ ι : Type} (G : Net p σ ι d) (eU : Fin (M+B) ↪ Fin a)
    (eV : Fin M ↪ Fin c) (mkO : ι → Finset (E a c)) : ι → Finset (E (M+B) M) :=
  fun j => (children G j).biUnion (mkR eU eV mkO)

/-- The dense vertices of a term on the M-board (MS l. 9: degree > M/100). -/
def denseV {M B : ℕ} (J : Finset (E (M+B) M)) : Finset (Vtx (M+B) M) :=
  (heavy J univ univ ((M:ℝ)/100)).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    (heavyCol J univ univ ((M:ℝ)/100)).map ⟨Sum.inr, Sum.inr_injective⟩

/-- The heavy sets: dense vertices of the unhit terms, empty elsewhere. -/
def HbR {p d a c M B : ℕ} {σ ι : Type} [Fintype ι] (G : Net p σ ι d) (mkO : ι → Finset (E a c))
    (H : Finset (E a c)) (eU : Fin (M+B) ↪ Fin a) (eV : Fin M ↪ Fin c) :
    ι → Finset (Vtx (M+B) M) :=
  fun j => if j ∈ unhit G mkO H then denseV (JtR G eU eV mkO j) else ∅

/-- **The class family of the sampling properties** (MS l. 9, 17, 19–22: properties 1 and 2
run on `C(J)`, the diffuse part): the forbidden set minus the edges at the dense vertices, i.e.
the `C` of the base term `termOf (JtR j) (HbR j)`, the M-board image of `lightO` (lead's ruling,
23 Dec).  The full `JtR` is kept for the dense sets `HbR` only (`D9Dense`). -/
def CtR {p d a c M B : ℕ} {σ ι : Type} [Fintype ι] (G : Net p σ ι d) (mkO : ι → Finset (E a c))
    (H : Finset (E a c)) (eU : Fin (M+B) ↪ Fin a) (eV : Fin M ↪ Fin c) :
    ι → Finset (E (M+B) M) :=
  fun j => (Leaves.termOf (JtR G eU eV mkO j) (HbR G mkO H eU eV j)).C

lemma CtR_sub {p d a c M B : ℕ} {σ ι : Type} [Fintype ι] (G : Net p σ ι d)
    (mkO : ι → Finset (E a c)) (H : Finset (E a c)) (eU : Fin (M+B) ↪ Fin a) (eV : Fin M ↪ Fin c)
    (j : ι) : CtR G mkO H eU eV j ⊆ JtR G eU eV mkO j := filter_subset _ _

lemma CtR_card {p d a c M B : ℕ} {σ ι : Type} [Fintype ι] (G : Net p σ ι d)
    (mkO : ι → Finset (E a c)) (H : Finset (E a c)) (eU : Fin (M+B) ↪ Fin a) (eV : Fin M ↪ Fin c)
    {S : Finset ι} {N : ℕ} (hJ : ∀ i ∈ S, (JtR G eU eV mkO i ∩ univ ×ˢ univ).card ≤ N) :
    ∀ i ∈ S, (CtR G mkO H eU eV i ∩ univ ×ˢ univ).card ≤ N :=
  fun i hi => le_trans (card_le_card (inter_subset_inter_right (CtR_sub G mkO H eU eV i))) (hJ i hi)

lemma JtR_eq {p d a c M B : ℕ} {σ ι : Type} (G : Net p σ ι d) (eU : Fin (M+B) ↪ Fin a)
    (eV : Fin M ↪ Fin c) (mkO : ι → Finset (E a c)) (j : ι) :
    JtR G eU eV mkO j = relab eU eV (forbO G mkO j) := by
  ext x; simp [JtR, mkR, forbO, mem_relab]

lemma denseV_card {M B t : ℕ} (hM : 0 < M) (ht : 0 < t) (J : Finset (E (M+B) M))
    (hJ : (J ∩ univ ×ˢ univ).card ≤ 4096*t*M) : (denseV J).card < 2^20 * t := by
  obtain ⟨h1, -⟩ := dense_le J univ univ hM hJ
  have hc : (denseV J).card ≤ (heavy J univ univ ((M:ℝ)/100)).card +
      (heavyCol J univ univ ((M:ℝ)/100)).card := by
    refine (card_union_le _ _).trans ?_; simp
  have h2 : ((denseV J).card : ℝ) ≤ 819200 * t := le_trans (by exact_mod_cast hc) h1
  have h3 : (denseV J).card ≤ 819200 * t := by exact_mod_cast h2
  omega

set_option maxHeartbeats 8000000 in
/-- **The 6d−9 port for functional pigeonhole nets** (`d9_final` with `hJ`, `hIs`, `hHb`, `inp`
discharged): first matching (`first_matching_fin`, MS l. 7) on the original
`(2M+b) × 2M` board, dense sets (`dense_le`, MS l. 9), and the row laws' input
(`RowLaws.input`), systems through a `Realizes`-style hypothesis (`NetPHP.functional_net`).
Remaining inputs: `hL hrow hcol hU` (pending A3-50), `hsatL hqueryL`, `hsat hwords hinj`, and
in `realize` the literal reading `hlit` (A3-50 item (4)). -/
theorem d9_php (r p K d : ℕ) [Fact p.Prime] (hd : 2 ≤ d) (hK : 2^162 ≤ K) (hK' : K ≤ 2^230)
    {P Q ι : Type} [Fintype Q] [Fintype ι] [LinearOrder ι] (G : Net p (P × Q) ι d)
    (hs : Fintype.card ι ≤ 2^r)
    (mkO : ι → Finset (E (2*(d9m r p d K)+(d9b r p d)) (2*(d9m r p d K)))) :
    ∃ H U V, Restricts (univ : Finset (Fin (2*(d9m r p d K)+(d9b r p d)))) (univ : Finset (Fin (2*(d9m r p d K)))) (d9m r p d K) H U V ∧
    ∃ (eU : Fin ((d9m r p d K)+(d9b r p d)) ↪ Fin (2*(d9m r p d K)+(d9b r p d))) (eV : Fin (d9m r p d K) ↪ Fin (2*(d9m r p d K))),
      ∀ (Lt : ι → Finset (Fin ((d9m r p d K)+(d9b r p d)) × Fin (d9m r p d K)))
    (𝒰 : Finset (Finset (Fin ((d9m r p d K)+(d9b r p d)) × Fin (d9m r p d K))))
    (hL : ∀ i ∈ (unhit G mkO H), (Lt i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*(d9m r p d K))
    (hrow : ∀ i ∈ (unhit G mkO H), ∀ x ∈ (univ : Finset (Fin ((d9m r p d K)+(d9b r p d)))),
      ((TheoremP.Light.nbr (Lt i) x univ).card : ℝ) ≤ ((d9m r p d K):ℝ)/(2^50*(6*(r+1) : ℕ)))
    (hcol : ∀ i ∈ (unhit G mkO H), ∀ y ∈ (univ : Finset (Fin (d9m r p d K))),
      ((TheoremP.Light.nbc (Lt i) y univ).card : ℝ) ≤ ((d9m r p d K):ℝ)/(2^50*(6*(r+1) : ℕ)))
    (hU : 𝒰.card ≤ (2^r+1)^((d9k r)+1))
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
      ((goodΩ (d9_nm r p d K hK) (SBad (n := (d9n r p d)) (unhit G mkO H) (CtR G mkO H eU eV) Lt 𝒰 (6*(r+1)))).sigma fun ρ =>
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
      ↑(((goodΩ (d9_nm r p d K hK) (SBad (n := (d9n r p d)) (unhit G mkO H) (CtR G mkO H eU eV) Lt 𝒰 (6*(r+1)))).sigma fun ρ =>
        (supportFamily (d9n r p d) (d9b r p d) (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (FD r (netLists (d9n r p d) G (mkR eU eV mkO) (HbR G mkO H eU eV)) i ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        fun x => transcripts CState.opts CState.next
          (s₀U (FD r (netLists (d9n r p d) G (mkR eU eV mkO) (HbR G mkO H eU eV)) i) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (FD r (netLists (d9n r p d) G (mkR eU eV mkO) (HbR G mkO H eU eV)) i) query sat) x).slots.length
          (s₀U (FD r (netLists (d9n r p d) G (mkR eU eV mkO) (HbR G mkO H eU eV)) i) (supWit (2*(d9k r)) (d9k r) (16*(d9Δ r p d)) (FD r (netLists (d9n r p d) G (mkR eU eV mkO) (HbR G mkO H eU eV)) i) query sat) x))),
      (∀ K₀, K₀ + 16 * (d9Δ r p d) ≤ (d9n r p d) → ∀ ρ ∈ (goodΩ (d9_nm r p d K hK) (SBad (n := (d9n r p d)) (unhit G mkO H) (CtR G mkO H eU eV) Lt 𝒰 (6*(r+1)))),
        ∃ (S : System p (P × Q) (Alg (ZMod p) ((d9n r p d)+(d9b r p d)) (d9n r p d))) (x : E ((d9n r p d)+(d9b r p d)) (d9n r p d) → P × Q),
          EdgeMap S x ∧ (∀ s, S.A s = A (ZMod p) (K₀+s)) ∧ (∀ s, S.R s = R (ZMod p) (K₀+s)) ∧
          (∀ j s, G.depth j = 1 → G.atGate j = .dis s → ∀ c ∈ s,
            Literal S x (val0 G c) (ρ.residual ((mkR eU eV mkO) c))) ∧ RowLaws S) →
      ∀ {F : CNF (P × Q)}, F ⊆ FPHPT P Q → ¬ Refutation G F := by
  obtain ⟨-, -, -, -, -, -, -, -, hbn⟩ := window_numbers p (r := r) (t := 6*(r+1)) hd rfl rfl rfl
    rfl rfl
  have hb1 : 1 ≤ (d9b r p d) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hnm := d9_nm r p d K hK
  have hbM : (d9b r p d) ≤ (d9m r p d K) := hbn.trans hnm
  have hM : 0 < (d9m r p d K) := lt_of_lt_of_le hb1 hbM
  obtain ⟨H, U, V, hr, eU, eV, -, -, -, -, hJ0⟩ := first_matching_fin (F := forbO G mkO)
    (I := univ.filter fun j => G.depth j = 1) (X := (univ : Finset (Fin (2*(d9m r p d K)+(d9b r p d)))))
    (Y := (univ : Finset (Fin (2*(d9m r p d K))))) (r := r) rfl
    ((card_le_univ _).trans (by simpa using hs)) hM hbM (by simp) (by simp)
  refine ⟨H, U, V, hr, eU, eV, ?_⟩
  intro Lt 𝒰 hL hrow hcol hU query sat hsatL hqueryL bit Wp hsat hwords hinj realize F hF
  have hJ : ∀ i ∈ unhit G mkO H, (JtR G eU eV mkO i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*(d9m r p d K) := by
    intro i hi
    simp only [unhit, mem_filter, mem_univ, true_and] at hi
    rw [JtR_eq]
    exact hJ0 i (by simp [hi.1]) hi.2
  have hHb : ∀ j, (HbR G mkO H eU eV j).card < 2^20 * (6*(r+1)) := by
    intro j
    unfold HbR
    split_ifs with hj
    · exact denseV_card hM (by omega) _ (hJ j hj)
    · simp
  obtain ⟨ρ, hρ, K₀, hKD, main⟩ := d9_final r p K d hd hK hK' G hs (unhit G mkO H) (CtR G mkO H eU eV)
    Lt 𝒰 ((card_le_univ _).trans hs) (CtR_card _ _ _ _ _ hJ) hL hrow hcol hU (mkR eU eV mkO) (HbR G mkO H eU eV) hHb
    query sat hsatL hqueryL bit Wp hsat hwords hinj
  obtain ⟨S, x, hx, ha, hr', hlit, row⟩ := realize K₀ hKD ρ hρ
  exact main S x hx ha hr' hlit (fun C hC => row.input C (hF hC))

end TheoremP.Mobius.Stage
