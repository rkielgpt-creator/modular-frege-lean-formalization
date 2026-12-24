module

public import TheoremP.D9OrderLen
public import TheoremP.D9StepsF
public import TheoremP.D9Link

@[expose] public section

/-!
# `FictDecodable` for the full-board split, and `hinj` from `EdgeBaseF` alone

Prior art checked (23 Dec, 00:25 UTC): `FictDecodable` (D9HinjSplit) is the same predicate in
`hinj_of_split` and in the full-board `hinj_of_splitF` (D9StepsF): both take
`FictDecodable Dt S Z` for the same `EncData`/`TreeSide`.  The constant seat's
`fictDecodable_supWit` (D9FictDec) already proves it for the witness tree side
(`EncData.ofRestriction`, `TreeSide.ofLog` of `supWit`) for any family, query, saturation query,
word (`mkWordX` included) and set of supports.  `hinj_supWit` (D9OrderLen) is the old-split
corollary.  The name `D9Fict` is taken on main (`transcripts_length`), so this file is `D9FictFull`.  No other seat's file is edited; `D9Enc`, `D9StepsF`, `mkWordX`, `EdgeBaseF` untouched.

The text: MixedSwitching (MS) at 31605cfd, l. 36–40 (the fictitious partner at each oriented star
center is an edge of the augmented matching) and l. 102–106 (the decoder reads it from `ρ′`, once
`ρ` and `T` are decoded).  The proof is `fictDecodable_supWit`: `ρ′` is a matching (layer), so
its `ρ.edge` preimage is one, and the edge at the `i`-th center is unique.

* `fictDecodable_F`: `FictDecodable` in `hinj_of_splitF`'s form, for the witness tree side.
* `hinjF_supWit`: `hinj` for the witness tree side on the full board from `EdgeBaseF` alone
  (`OrderOK`, `hlen`, injective `ρ.edge`, `FictDecodable` all discharged).
* `fictDecodable_D9`: the instance at the D9 data: families `FD r (netLists n G mk Hb) i`
  (`= (FbNet i).map (Term.pull ρ)`, `FD_pull`) and the gated class query on the ρ-independent
  original-degree classes `clsO` (`clsMS`).  The fictitious decoding does not read the classes:
  it holds for every query, so `clsO` enters only through `hqueryL_MS`.

Written by the Lean seat on the 6d−9 port (thread session, Opus 5.5), P vs NP team (account 3),
23 Dec 2026.  HELD, H10.  Trust: F once built.
-/

noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching TheoremP.Mobius.Deferred TheoremP.Mobius.NetData Graded ModFrege

variable {m n b : ℕ}

section
variable (ks kt D : ℕ)
    (fam : Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (bit : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)
    (tagRest : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Fin 4 × Bool)

/-- **`FictDecodable` for the full-board split** (witness tree side, any word). -/
theorem fictDecodable_F {W : Type}
    (word : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → W)
    (hrest : ∀ ρ T e, (tagRest ρ T e).1 ≠ 0)
    (Z : Set (Σ _ : Restriction (m+b) m (n+b) n, Finset (E (n+b) n)))
    (hZ : ∀ x ∈ Z, x.2 ∈ supportFamily n b ks kt D (fam x.1) (query x.1) (sat x.1)) :
    FictDecodable
      (EncData.ofRestriction (fun ρ T => centersAux (supWit ks kt D fam query sat ⟨ρ, T⟩).log.reverse)
        word)
      (TreeSide.ofLog (fun ρ _ => fam ρ) (fun ρ T => (supWit ks kt D fam query sat ⟨ρ, T⟩).log)
        (fun ρ T => (supWit ks kt D fam query sat ⟨ρ, T⟩).used₀) bit tagRest) Z :=
  fictDecodable_supWit ks kt D fam query sat bit tagRest hrest word Z hZ

/-- **`hinj` on the full board from `EdgeBaseF` alone** (witness tree side). -/
theorem hinjF_supWit {W : Type}
    (word : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → W)
    (hrest : ∀ ρ T e, (tagRest ρ T e).1 ≠ 0)
    (Z : Set (Σ _ : Restriction (m+b) m (n+b) n, Finset (E (n+b) n)))
    (hZ : ∀ x ∈ Z, x.2 ∈ supportFamily n b ks kt D (fam x.1) (query x.1) (sat x.1))
    (hE : EdgeBaseF
      (EncData.ofRestriction (fun ρ T => centersAux (supWit ks kt D fam query sat ⟨ρ, T⟩).log.reverse)
        word)
      (TreeSide.ofLog (fun ρ _ => fam ρ) (fun ρ T => (supWit ks kt D fam query sat ⟨ρ, T⟩).log)
        (fun ρ T => (supWit ks kt D fam query sat ⟨ρ, T⟩).used₀) bit tagRest) Z) :
    Set.InjOn (enc
      (EncData.ofRestriction (fun ρ T => centersAux (supWit ks kt D fam query sat ⟨ρ, T⟩).log.reverse)
        word)
      (TreeSide.ofLog (fun ρ _ => fam ρ) (fun ρ T => (supWit ks kt D fam query sat ⟨ρ, T⟩).log)
        (fun ρ T => (supWit ks kt D fam query sat ⟨ρ, T⟩).used₀) bit tagRest))
      (Inputs (TreeSide.ofLog (fun ρ _ => fam ρ)
        (fun ρ T => (supWit ks kt D fam query sat ⟨ρ, T⟩).log)
        (fun ρ T => (supWit ks kt D fam query sat ⟨ρ, T⟩).used₀) bit tagRest) Z) :=
  hinj_of_splitF _ _ Z (orderOK_supWit ks kt D fam query sat bit tagRest Z hZ)
    (fun ρ => ρ.edge.injective)
    (flenW ks kt D fam query sat) (hlen_supWit ks kt D fam query sat bit tagRest Z) hE
    (fictDecodable_F ks kt D fam query sat bit tagRest word hrest Z hZ)
end

/-- **The D9 instance**: families `FD r (netLists n G mk Hb) i`, the gated class query on the
original-degree classes `clsO` (read through `clsMS`). -/
theorem fictDecodable_D9 {W : Type} {p d : ℕ} {σ ι : Type} [LinearOrder ι] {ιs : Type}
    (ks kt D r : ℕ) {hnm : n ≤ m} (G : Net p σ ι d)
    (mk : ι → Finset (E (m+b) m)) (Hb : ι → Finset (Vtx (m+b) m)) (i : ι × Fin (5 * 2^r + 2))
    (Ω' : Finset (Restriction (m+b) m (n+b) n))
    (Jt : ιs → Finset (Fin (m+b) × Fin m))
    (src : Restriction (m+b) m (n+b) n → Term (n+b) n → ιs) (θ : ℝ)
    (pop : Restriction (m+b) m (n+b) n → Term (n+b) n → ℕ → ℝ) (c C tR : ℝ)
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (bit : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)
    (tagRest : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Fin 4 × Bool)
    (word : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → W)
    (hrest : ∀ ρ T e, (tagRest ρ T e).1 ≠ 0)
    (Z : Set (Σ _ : Restriction (m+b) m (n+b) n, Finset (E (n+b) n)))
    (hZ : ∀ x ∈ Z, x.2 ∈ supportFamily n b ks kt D (FD r (netLists n G mk Hb) i x.1)
      ((queryG (hnm := hnm) Ω' (fun ρ => TheoremP.D9Classes.classQuery
        (fun (st : State (n+b) n) w => FreeV st.P w) (clsMS Jt src θ ρ) (pop ρ) c C tR)) x.1)
      (sat x.1)) :
    FictDecodable
      (EncData.ofRestriction (fun ρ T => centersAux (supWit ks kt D (FD r (netLists n G mk Hb) i)
        (queryG (hnm := hnm) Ω' (fun ρ => TheoremP.D9Classes.classQuery
          (fun (st : State (n+b) n) w => FreeV st.P w) (clsMS Jt src θ ρ) (pop ρ) c C tR))
        sat ⟨ρ, T⟩).log.reverse) word)
      (TreeSide.ofLog (fun ρ _ => FD r (netLists n G mk Hb) i ρ)
        (fun ρ T => (supWit ks kt D (FD r (netLists n G mk Hb) i)
          (queryG (hnm := hnm) Ω' (fun ρ => TheoremP.D9Classes.classQuery
            (fun (st : State (n+b) n) w => FreeV st.P w) (clsMS Jt src θ ρ) (pop ρ) c C tR))
          sat ⟨ρ, T⟩).log)
        (fun ρ T => (supWit ks kt D (FD r (netLists n G mk Hb) i)
          (queryG (hnm := hnm) Ω' (fun ρ => TheoremP.D9Classes.classQuery
            (fun (st : State (n+b) n) w => FreeV st.P w) (clsMS Jt src θ ρ) (pop ρ) c C tR))
          sat ⟨ρ, T⟩).used₀) bit tagRest) Z :=
  fictDecodable_F ks kt D _ _ sat bit tagRest word hrest Z hZ

end TheoremP.Mobius.Stage
