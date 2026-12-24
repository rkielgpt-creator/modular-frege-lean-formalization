module

public import TheoremP.D9HinjSplit
public import TheoremP.D9H2TopX

@[expose] public section

/-!
# `FictDecodable` for the witness tree side (port item 2, `hinj`)

Prior art checked (22 Dec, 23:55 UTC): `D9HinjSplit.FictDecodable` (second seat's statement) is
a hypothesis of `hinj_of_split`; no proof on main.  Building blocks used as they are:
`pairEdge_unique` (D9Inj), `s₀_opp`, `pairEdge_of_opp` (D9StepsFict), `cstate_fresh`
(D9DecoderState), `transcripts_length` (D9Fict), `hlayer_supWit` (D9FreshWit: `ρ′` lies in a
layer, so it is a matching).  No other seat's file is edited.

The text: MixedSwitching (MS) at 31605cfd, l. 89 (each fictitious partner is chosen originally
free and avoiding the endpoints of `T` and earlier fictitious partners, and `ρ′` is a matching)
and l. 108 ("This also recovers all fictitious choices by the differences at their oriented
centers").

The proof: `ρ′` is a matching (layer membership), so its preimage under `ρ.edge` is one
(`isMatching_preimage_edge`).  The true `i`-th label `l[i]` lies in the `i`-th slot, which is on
the side opposite the `i`-th center `w` (`s₀_opp`), so `pairEdge w l[i]` is a fictitious edge and
its image is in `ρ′`.  Any label `lab` whose edge at `w` also lands in `ρ′` gives a second edge of
the pulled-back matching at `w`, so `lab = l[i]` (`pairEdge_unique`).  `ρ.fixed` and the new
commitments need no separate argument: the matching property covers them.

* `isMatching_preimage_edge`.
* `fictDecodable_of`: `FictDecodable` for any `EncData.ofRestriction` with the witness centers,
  any word, given that `ρ′` is a matching on the inputs.
* `fictDecodable_supWit`: `FictDecodable` for the witness tree side on any set `Z` of supports
  (`x.2 ∈ supportFamily …`), with any word (`mkWordX` included).

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching TheoremP.Mobius.Deferred

variable {m n b : ℕ}

/-- The preimage of a matching under `ρ.edge` is a matching. -/
lemma isMatching_preimage_edge {M N a c : ℕ} (r : Restriction M N a c) {X : Finset (E M N)}
    (hX : IsMatching X) : IsMatching (X.preimage r.edge r.edge.injective.injOn) := by
  intro e he f hf
  rw [mem_preimage] at he hf
  have h := hX _ he _ hf
  simp only [Restriction.edge, Function.Embedding.coe_prodMap, Prod.map_fst, Prod.map_snd] at h
  constructor
  · intro h1; exact r.col.injective (h.1 (by rw [h1]))
  · intro h1; exact r.row.injective (h.2 (by rw [h1]))

/-- The slots of `s₀` are as many as the centers. -/
lemma s₀_slots_length (family : List (Term m n)) (log : List (Step m n))
    (used₀ : Finset (Vtx m n)) :
    (s₀ family log used₀).slots.length = (centersAux log.reverse).length := by
  have h := congrArg List.length (slots_opp family log.reverse ∅ ∅)
  simpa [s₀] using h

/-- **`FictDecodable`, given that `ρ′` is a matching.** -/
theorem fictDecodable_of {W : Type}
    (fam : Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (wlog : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → List (Step (n+b) n))
    (used : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → Finset (Vtx (n+b) n))
    (bit : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)
    (tagRest : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Fin 4 × Bool)
    (word : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → W)
    (Z : Set (Σ _ : Restriction (m+b) m (n+b) n, Finset (E (n+b) n)))
    (hm : ∀ y ∈ Inputs (TreeSide.ofLog (fun ρ _ => fam ρ) wlog used bit tagRest) Z,
      IsMatching (enc (EncData.ofRestriction (fun ρ T => centersAux (wlog ρ T).reverse) word)
        (TreeSide.ofLog (fun ρ _ => fam ρ) wlog used bit tagRest) y).1) :
    FictDecodable (EncData.ofRestriction (fun ρ T => centersAux (wlog ρ T).reverse) word)
      (TreeSide.ofLog (fun ρ _ => fam ρ) wlog used bit tagRest) Z := by
  intro y hy i hi lab
  set S := TreeSide.ofLog (fun ρ _ => fam ρ) wlog used bit tagRest
  set Dt := EncData.ofRestriction (fun ρ T => centersAux (wlog ρ T).reverse) word
  set ws := centersAux (wlog y.1.1 y.1.2).reverse with hws
  set s := s₀ (fam y.1.1) (wlog y.1.1 y.1.2) (used y.1.1 y.1.2) with hs
  have hy' : y.2 ∈ transcripts CState.opts CState.next s.slots.length s := hy.2
  have hla := transcripts_length CState.opts CState.next _ s y.2 hy'
  have hsl : s.slots.length = ws.length := s₀_slots_length _ _ _
  have hiw : i < ws.length := by omega
  have hi2 : i < (s.slots.take s.slots.length).length := by rw [List.take_length]; omega
  obtain ⟨-, -, hF⟩ := cstate_fresh _ s y.2 hy'
  have hL := List.forall₂_iff_get.1 hF
  have hmem := (hL.2 i hi2 hi).1
  have hopp := s₀_opp (fam y.1.1) (wlog y.1.1 y.1.2) (used y.1.1 y.1.2) s.slots.length i
    hi2 hiw
  obtain ⟨e0, he0⟩ := pairEdge_of_opp (hopp (by simpa using hmem))
  -- the true edge is fictitious, so its image is in `ρ′`
  have hfe : e0 ∈ fictEdges Dt y := by
    simp only [fictEdges]
    refine List.mem_filterMap.2 ⟨(ws[i], y.2[i]), ?_, he0⟩
    rw [List.mem_iff_getElem]
    refine ⟨i, by rw [List.length_zip]; exact lt_min hiw hi, ?_⟩
    simp [Dt, EncData.ofRestriction, ws]
  have hρ0 : Dt.emb y.1.1 e0 ∈ (enc Dt S y).1 := by
    simp only [enc, rhoPrime]
    exact mem_union_right _ (List.mem_toFinset.2 (List.mem_map.2 ⟨e0, hfe, rfl⟩))
  have hc : (Dt.centers y.1.1 y.1.2)[i]? = some ws[i] := List.getElem?_eq_getElem hiw
  constructor
  · rintro ⟨w, e, hw, he, hρ⟩
    rw [hc, Option.some.injEq] at hw
    subst hw
    have hM := isMatching_preimage_edge y.1.1 (hm y hy)
    exact pairEdge_unique hM he he0 (mem_preimage.2 hρ) (mem_preimage.2 hρ0)
  · rintro rfl
    exact ⟨ws[i], e0, hc, he0, hρ0⟩

/-- **`FictDecodable` for the witness tree side** (`supWit`'s log and `used₀`), on any set of
supports, with any word. -/
theorem fictDecodable_supWit {W : Type} (ks kt D : ℕ)
    (fam : Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (bit : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)
    (tagRest : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Fin 4 × Bool)
    (hrest : ∀ ρ T e, (tagRest ρ T e).1 ≠ 0)
    (word : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → W)
    (Z : Set (Σ _ : Restriction (m+b) m (n+b) n, Finset (E (n+b) n)))
    (hZ : ∀ x ∈ Z, x.2 ∈ supportFamily n b ks kt D (fam x.1) (query x.1) (sat x.1)) :
    FictDecodable
      (EncData.ofRestriction (fun ρ T => centersAux (supWit ks kt D fam query sat ⟨ρ, T⟩).log.reverse)
        word)
      (TreeSide.ofLog (fun ρ _ => fam ρ) (fun ρ T => (supWit ks kt D fam query sat ⟨ρ, T⟩).log)
        (fun ρ T => (supWit ks kt D fam query sat ⟨ρ, T⟩).used₀) bit tagRest) Z := by
  refine fictDecodable_of fam _ _ bit tagRest word Z fun y hy => ?_
  have Wp : WordParams (Restriction (m+b) m (n+b) n) (n+b) n
      ((TreeSide.ofLog (fun ρ _ => fam ρ) (fun ρ T => (supWit ks kt D fam query sat ⟨ρ, T⟩).log)
        (fun ρ T => (supWit ks kt D fam query sat ⟨ρ, T⟩).used₀) bit tagRest).order
          y.1.1 y.1.2).length 1 1 := ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩
  obtain ⟨-, hlay⟩ := hlayer_supWit (ks := ks) (kt := kt) (D := D) fam query sat bit tagRest Wp y
    (hZ _ hy.1) (hrest _ _) hy.2 rfl
  exact (mem_filter.1 hlay).2.1

end TheoremP.Mobius.Stage
