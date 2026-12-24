module

public import TheoremP.D9H2Top
public import TheoremP.D9ChildLit

@[expose] public section

/-!
# H2 at the top for the literal odd side (`OddFamL`), and the literal structure of a term

Prior art checked (22 Dec, 23:05 UTC): `D9H2Top.h2_top` gives `H2mid` on `OddFam (Js ρ)` from
`hlink`; `OddFam` lacks the diffuse-alone singletons `[diffTerm J_i]` that
`D9ChildLit.odd_gate_lit` needs (`OddFamL`), and no `Js'` makes `OddFam Js' ⊇ OddFamL Js`
(the families `Js ++ [J_i]` force `Js' = Js`).  So, without editing `D9H2Top`:

* `D9H2Top.h2_top_fam` (constants seat): `h2_top` for any family predicate.
* `h2_top_lit`: `h2_top_fam` with `OddFamL (Js ρ)`, composed with `odd_gate_params_lit`: one `ρ`, one
  window, and the odd side's join law at budget `8k(p + 7)` at every `v ∈ T`.
* `termOf Jset Hs` (MixedTransfer/DenseActivation: dense vertices `H(J)`, allowed edges at
  `w ∈ H(J)` = the edges at `w` outside `J`, diffuse part `C(J)` = the edges of `J` not incident
  to `H(J)`) and `termOf_lits`: if the bottom OR's literal edge sets are inside `Jset` and cover
  it, the three literal-structure hypotheses of `bottom_lit` hold.

Written by the thread "Check the research companion against the repo" (account 3),
22 Dec 2026.  Trust: F once built.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Leaves
open Finset Matching Stage Classical
variable {m n : ℕ}

/-- **A term from its forbidden set** (DenseActivation l. 9; MixedTransfer, "Returning to the
original bottom literals"): dense vertices `Hs`, allowed edges at `w` the edges at `w` outside
`Jset`, diffuse part the edges of `Jset` at no dense vertex. -/
def termOf (Jset : Finset (E m n)) (Hs : Finset (Vtx m n)) : Term m n :=
  ⟨Hs, fun w => edgesAt w \ Jset, Jset.filter fun e => ∀ w ∈ Hs, e ∉ edgesAt w⟩

/-- **The literal structure of `bottom_lit` from the forbidden set**: if the bottom OR's literal
edge sets lie in `Jset` and cover it. -/
theorem termOf_lits {ι : Type} {I : Finset ι} {T : ι → Finset (E m n)}
    (Jset : Finset (E m n)) (Hs : Finset (Vtx m n))
    (hsub : ∀ i ∈ I, T i ⊆ Jset) (hcov : ∀ e ∈ Jset, ∃ i ∈ I, e ∈ T i) :
    (∀ w ∈ (termOf Jset Hs).H, (termOf Jset Hs).A w ⊆ edgesAt w) ∧
    (∀ i ∈ I, ∀ e ∈ T i, (∃ w ∈ (termOf Jset Hs).H, e ∈ edgesAt w \ (termOf Jset Hs).A w) ∨
      e ∈ (termOf Jset Hs).C) ∧
    (∀ w ∈ (termOf Jset Hs).H, ∀ e ∈ edgesAt w \ (termOf Jset Hs).A w, ∃ i ∈ I, e ∈ T i) ∧
    (∀ c ∈ (termOf Jset Hs).C, ∃ i ∈ I, c ∈ T i) := by
  refine ⟨fun w _ => sdiff_subset, fun i hi e he => ?_, fun w _ e he => ?_, fun c hc => ?_⟩
  · have heJ := hsub i hi he
    by_cases h : ∃ w ∈ Hs, e ∈ edgesAt w
    · obtain ⟨w, hw, hew⟩ := h
      left
      refine ⟨w, hw, ?_⟩
      simp only [termOf, mem_sdiff, not_and, not_not]
      exact ⟨hew, fun _ => heJ⟩
    · right
      simp only [termOf, mem_filter]
      push_neg at h
      exact ⟨heJ, h⟩
  · simp only [termOf, mem_sdiff, not_and, not_not] at he
    exact hcov e (he.2 he.1)
  · exact hcov c (mem_filter.1 hc).1

/-- **The diffuse part misses the allowed edges and the covering edges** (`termOf`): `C(J)` has
no edge at a dense vertex, while every allowed or covering edge is at one (`D9HinjSplit`'s
`hC`). -/
theorem termOf_C_disjoint (Jset : Finset (E m n)) (Hs : Finset (Vtx m n))
    (Eset : Finset (E m n)) :
    (∀ w ∈ (termOf Jset Hs).H, Disjoint (termOf Jset Hs).C ((termOf Jset Hs).A w)) ∧
    Disjoint (termOf Jset Hs).C (covering Eset (termOf Jset Hs)) := by
  constructor
  · intro w hw
    rw [Finset.disjoint_left]
    intro e heC heA
    exact (mem_filter.1 heC).2 w hw (mem_sdiff.1 heA).1
  · rw [Finset.disjoint_left]
    intro e heC hcov
    obtain ⟨w, hw, -, heA⟩ := (mem_filter.1 hcov).2
    exact (mem_filter.1 heC).2 w hw (mem_sdiff.1 heA).1

/-- The default term (for `getD`). -/
def termNil : Term m n := ⟨∅, fun _ => ∅, ∅⟩

/-- **The `OddFamL` families, enumerated**: kind `0..5` and position `i`. -/
def oddF (Js : List (Term m n)) : ℕ × ℕ → List (Term m n)
  | (0, _) => Js
  | (1, i) => Js.take i
  | (2, i) => [Js.getD i termNil]
  | (3, i) => Js.take i ++ [Js.getD i termNil]
  | (4, i) => Js ++ [Js.getD i termNil]
  | (_, i) => [diffTerm (Js.getD i termNil)]

/-- The index set: `6(M + 1)` families for lists of length `≤ M`. -/
def oddI (M : ℕ) : Finset (ℕ × ℕ) := range 6 ×ˢ range (M + 1)

lemma oddI_card (M : ℕ) : (oddI M).card = 6 * (M + 1) := by simp [oddI]

/-- **`hlink` for `OddFamL`**: every `OddFamL` family is one of the `oddF`. -/
theorem oddF_link {Js : List (Term m n)} {M : ℕ} (hM : Js.length ≤ M) (fam : List (Term m n))
    (h : OddFamL Js fam) : ∃ i ∈ oddI M, oddF Js i = fam := by
  have hg : ∀ i (hi : i < Js.length), Js.getD i termNil = Js[i] := fun i hi =>
    List.getD_eq_getElem _ _ hi
  have mem : ∀ a i, a < 6 → i ≤ M → (a, i) ∈ oddI M := fun a i ha hi => by
    simp only [oddI, mem_product, mem_range]; omega
  rcases h with (rfl | ⟨i, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
  · exact ⟨(0, 0), mem 0 0 (by omega) (by omega), rfl⟩
  · by_cases hiM : i ≤ M
    · exact ⟨(1, i), mem 1 i (by omega) hiM, rfl⟩
    · exact ⟨(0, 0), mem 0 0 (by omega) (by omega),
        (List.take_of_length_le (show Js.length ≤ i by omega)).symm⟩
  · exact ⟨(2, i), mem 2 i (by omega) (by omega), by simp only [oddF, hg i hi]⟩
  · exact ⟨(3, i), mem 3 i (by omega) (by omega), by simp only [oddF, hg i hi]⟩
  · exact ⟨(4, i), mem 4 i (by omega) (by omega), by simp only [oddF, hg i hi]⟩
  · exact ⟨(5, i), mem 5 i (by omega) (by omega), by simp only [oddF, hg i hi]⟩

end TheoremP.Mobius.Leaves

namespace TheoremP.Mobius.Stage
open Finset Classical Matching Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF

variable {m n b : ℕ}

set_option maxHeartbeats 4000000 in
/-- **H2 at the top for the literal odd side**: `h2_top_fam` on the `OddFamL` families (`oddF`,
`hlink` discharged by `oddF_link`), composed with `odd_gate_params_lit` (`H = 2k`). -/
theorem h2_top_lit (M : ℕ)
    (Ω : Finset (Restriction (m+b) m (n+b) n)) (hΩ : Ω.Nonempty)
    (k ks D : ℕ) (hk : 9 ≤ k) (hI : 128000 * (6 * (M + 1)) ≤ 4^k)
    (F : ℕ × ℕ → Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (Js : Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (hFd : ∀ i ρ, F i ρ = Leaves.oddF (Js ρ) i) (hM : ∀ ρ, (Js ρ).length ≤ M)
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (n' : ℝ) (hn' : 3 ≤ n') (hD12 : 12 * (D:ℝ) ≤ n')
    (N₂ L : ℕ) {Aw : ℝ} (hn0 : 0 < n) (hA0 : 0 ≤ Aw) (hAx : 3 * Aw / n ≤ 3/4096)
    (hN : (N₂ : ℝ) * (3 / n) ≤ 6) (hL : (L : ℝ) * (3 / n) ≤ 3/4096)
    (hb : b ≤ n) (hnm : 2*n ≤ m) (hA : 4*(n:ℝ)^2 ≤ (m:ℝ)*Aw)
    (hLy : ((layer (m+b) m (m-n)).card : ℝ) ≤ 2 * Ω.card)
    -- the word data (second seat)
    (bit : ℕ × ℕ → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)
    (tagRest : ℕ × ℕ → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Fin 4 × Bool)
    (hrest : ∀ i ρ T e, (tagRest i ρ T e).1 ≠ 0)
    (Wp : ℕ × ℕ → ∀ j, WordParams (Restriction (m+b) m (n+b) n) (n+b) n j N₂ L)
    -- saturation bounds (third seat): slot degrees at the witness
    (hsat : ∀ i, ∀ x : Σ _ : Restriction (m+b) m (n+b) n, Finset (E (n+b) n),
      x.2 ∈ supportFamily n b ks k D (F i x.1) (query x.1) (sat x.1) →
      ∀ d ∈ slotsAux (F i x.1) (supWit ks k D (F i) query sat x).log.reverse ∅ ∅,
      n' ≤ (d.1.card : ℝ) ∧ ((d.1 ∩ d.2.1).card : ℝ) < n'/4 ∧ ((d.1 ∩ d.2.2).card : ℝ) < n'/4)
    -- saturation bounds (third seat): `hlayer` (i)
    (hwords : ∀ i ∈ Leaves.oddI M, ∀ j, ∀ y ∈
      (Ω.sigma fun ρ => (supportFamily n b ks k D (F i ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        (fun x => transcripts CState.opts CState.next
          (s₀U (F i) (supWit ks k D (F i) query sat) x).slots.length
          (s₀U (F i) (supWit ks k D (F i) query sat) x)),
      mkWord (TreeSide.ofLog (fun ρ _ => F i ρ)
          (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).log)
          (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).used₀) (bit i) (tagRest i))
        (Wp i j) y ∈ Deferred.words j N₂ L)
    -- H-inj (second seat's edge steps, dyadic seat's `hsound`)
    (hinj : ∀ i ∈ Leaves.oddI M, ∀ j, Set.InjOn
      (fun y => enc (EncData.ofRestriction
          (fun ρ T => centersAux (supWit ks k D (F i) query sat ⟨ρ, T⟩).log.reverse)
          (mkWord (TreeSide.ofLog (fun ρ _ => F i ρ)
            (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).used₀) (bit i) (tagRest i))
            (Wp i j)))
        (TreeSide.ofLog (fun ρ _ => F i ρ)
            (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).used₀) (bit i) (tagRest i)) y)
      ↑((Ω.sigma fun ρ => (supportFamily n b ks k D (F i ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        fun x => transcripts CState.opts CState.next
          (s₀U (F i) (supWit ks k D (F i) query sat) x).slots.length
          (s₀U (F i) (supWit ks k D (F i) query sat) x)))
    -- the tail step (`controlled_tail`)
    (p a η Sz : ℕ) [Fact p.Prime]
    (hη : 1 ≤ η) (hDη : 16*η ≤ D) (hB : 65536*D ≤ p^a)
    (hlog : 65536*(η:ℝ)*Real.log (2*((p^a : ℕ) : ℝ)) ≤ ((p^a : ℕ) : ℝ))
    (hS : 65536*(η:ℝ)*Real.log (2*((Sz:ℝ)+1)) ≤ ((p^a : ℕ) : ℝ))
    (hbp : b = p^a) (hnη : n = 2*(16384*b*η^2)^2) (hks : ks = 2 * k) (hkH : 2 * (k + 2 * k) ≤ D)
    (hsatL : ∀ ρ st, (sat ρ st).length ≤ 2 * k)
    (hqueryL : ∀ ρ st J, (query ρ st J).length ≤ 2 * k)
 :
    ∃ ρ ∈ Ω, ∃ K h κ : ℕ, K+D ≤ n ∧ 100000*(Sz+1)^6*κ ≤ h ∧
      ∀ {σ : Type} (S : System p σ (Alg (ZMod p) (n+b) n)) (x : E (n+b) n → σ),
        EdgeMap S x → (∀ s, S.A s = A (ZMod p) (K+s)) → (∀ s, S.R s = R (ZMod p) (K+s)) →
        Control S D η h κ ∧ ∃ W Y T, GoodWindow S D η h W Y ∧ T ≤ W ∧ T ≤ S.A 0 ∧
          100*gap W T ≤ h ∧
          ∀ v ∈ T, Board S x → ∀ B : ℕ → Poly p σ,
            (∀ i (hi : i < (Js ρ).length),
              B i = Leaves.gP (p := p) k (query ρ) (sat ρ) x [(Js ρ)[i]] ^ (p - 1)) →
            TheoremP.Graded.LocalGate.JoinLaw S (8 * k * (p + 7)) (range (Js ρ).length) B
              (Leaves.Yp (p := p) k (query ρ) (sat ρ) x (Js ρ) (Js ρ).length) v := by
  obtain ⟨ρ, hρ, K, h, κ, hkd, hκ, rest⟩ := h2_top_fam (Leaves.oddI M) Ω hΩ k (2 * k) ks D hk
    (by rw [Leaves.oddI_card]; exact hI) F query sat n' hn' hD12 N₂ L hn0 hA0 hAx hN hL hb hnm hA
    hLy bit tagRest hrest Wp hsat hwords hinj p a η Sz hη hDη hB hlog hS hbp hnη hks hkH
    (fun ρ => Leaves.OddFamL (Js ρ)) (fun ρ _ fam hfam => by
      obtain ⟨i, hi, he⟩ := Leaves.oddF_link (hM ρ) fam hfam
      exact ⟨i, hi, by rw [hFd]; exact he⟩)
  refine ⟨ρ, hρ, K, h, κ, hkd, hκ, fun S x hx ha hr => ?_⟩
  obtain ⟨hc, W, Y, T, win, t1, t2, t3, hT⟩ := rest S x hx ha hr
  refine ⟨hc, W, Y, T, win, t1, t2, t3, fun v hv Bd B hBd => ?_⟩
  exact Leaves.odd_gate_params_lit hx Bd (t2 hv) k (by omega) (query ρ) (sat ρ) (Js ρ) B hBd
    (hsatL ρ) (hqueryL ρ) (hT v hv)

end TheoremP.Mobius.Stage
