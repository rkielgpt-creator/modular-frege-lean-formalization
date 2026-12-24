module

public import TheoremP.D9Incidence
public import TheoremP.D9TreeFact
public import TheoremP.D9FictFull
public import TheoremP.D9H2TopX
public import TheoremP.D9Global

@[expose] public section

/-!
# Support images on the selected witness

The incidence identity of PR 990 applies to the *actual* support family.
The order, center coverage, canonical restriction and recovery of fictitious
choices are discharged here. An image reader need only return the full-board
edge set. It need not return a restriction, an order or a transcript.

Private H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Deferred Switch.DNF

variable {m n b : ℕ}
local notation "R" => Restriction (m+b) m (n+b) n
local notation "Et" => E (n+b) n
local notation "V" => Vtx (n+b) n

variable (ks k D : ℕ) (fam : (Restriction (m+b) m (n+b) n) → List (Term (n+b) n))
    (query : (Restriction (m+b) m (n+b) n) → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : (Restriction (m+b) m (n+b) n) → State (n+b) n → List (Vtx (n+b) n))

theorem supWit_covered (x : Σ _ : R, Finset Et)
    (hx : x.2 ∈ supportFamily n b ks k D (fam x.1) (query x.1) (sat x.1)) :
    ∀ w ∈ centersAux (supWit ks k D fam query sat x).log.reverse, ∃ f ∈ x.2, At w f := by
  obtain ⟨_,⟨p,ht,hT,hl⟩,_⟩ := supWit_used_final ks k D fam query sat x hx
  rw [hl]
  intro w hw
  have hI := root_inv _ _ _ _ _ _ _ ht
  obtain ⟨f,hf,hat⟩ := star_center _ _ _ hI hw
  exact ⟨f, (mem_allSupports_iff hT).2.2 hf, hat⟩

def witnessSide (bit : R → Finset Et → Et → Bool)
    (tag : R → Finset Et → Et → Fin 4 × Bool) : TreeSide R (n+b) n V :=
  TreeSide.ofLog (fun ρ _ => fam ρ)
    (fun ρ T => (supWit ks k D fam query sat ⟨ρ,T⟩).log)
    (fun ρ T => (supWit ks k D fam query sat ⟨ρ,T⟩).used₀) bit tag

def witnessCenters (ρ : R) (T : Finset Et) : List V :=
  centersAux (supWit ks k D fam query sat ⟨ρ,T⟩).log.reverse

variable {W : Type} {hn : n ≤ m}
    {Bad : Finset (Fin (m+b)) × Finset (Fin m) → Prop}
    (bit : (Restriction (m+b) m (n+b) n) → Finset (E (n+b) n) → (E (n+b) n) → Bool) (tag : (Restriction (m+b) m (n+b) n) → Finset (E (n+b) n) → (E (n+b) n) → Fin 4 × Bool)
    (word : (Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n)) → W)

/-- A deterministic full-board support image is sufficient even without
a separate decoder for the centers and the commitment list. -/
theorem hinj_image_supWit (hrest : ∀ ρ T e, (tag ρ T e).1 ≠ 0)
    (Z : Set (Σ _ : R, Finset Et))
    (hz : ∀ x ∈ Z, x.1 ∈ goodΩ hn Bad)
    (hs : ∀ x ∈ Z, x.2 ∈ supportFamily n b ks k D (fam x.1) (query x.1) (sat x.1)) :
    let S := witnessSide ks k D fam query sat bit tag
    let Dt := EncData.ofRestriction (witnessCenters ks k D fam query sat) word
    (∀ y ∈ Inputs S Z, ∀ z ∈ Inputs S Z, enc Dt S y = enc Dt S z →
      y.1.2.map y.1.1.edge = z.1.2.map z.1.1.edge) →
    Set.InjOn (enc Dt S) (Inputs S Z) := by
  intro S Dt h
  apply hinjF_supWit ks k D fam query sat bit tag word hrest Z hs
  apply edgeBaseF_of_pair Dt S Z
  let imageD := fun o =>
    if h : ∃ z ∈ Inputs S Z, enc Dt S z = o then
      (Classical.choose h).1.2.map (Classical.choose h).1.1.edge
    else ∅
  have hi : ∀ y ∈ Inputs S Z, imageD (enc Dt S y) = y.1.2.map y.1.1.edge := by
    intro y hy
    have he : ∃ z ∈ Inputs S Z, enc Dt S z = enc Dt S y := ⟨y, hy, rfl⟩
    simp only [imageD, dite_eq_left he]
    exact h _ (Classical.choose_spec he).1 _ hy (Classical.choose_spec he).2
  refine ⟨fun o =>
    match canonOf hn (eraseIncident o.1 (imageD o)) with
    | none => none
    | some ρ => some ⟨ρ, univ.filter fun e => ρ.edge e ∈ imageD o⟩, ?_⟩
  intro y hy
  have ho := orderOK_supWit ks k D fam query sat bit tag Z hs _ hy.1
  have hc := supWit_covered ks k D fam query sat y.1 (hs _ hy.1)
  simp only [hi y hy]
  rw [eraseIncident_enc (witnessCenters ks k D fam query sat) word S y ho hc,
    canonOf_fixed (hz _ hy.1)]
  ext e
  simp

end TheoremP.Mobius.Stage
