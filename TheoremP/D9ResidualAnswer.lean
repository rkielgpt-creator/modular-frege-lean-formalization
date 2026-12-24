module

public import TheoremP.D9ReadResidual
public import TheoremP.D9Uninserted

@[expose] public section

/-!
# The residual digit after the simultaneous block

The same list works for a positive answer and for a retained absence.
It is computed from the output image and the decoded positive prefix.
Its size and the freeness of the true endpoints are proved on this
very list. Neither a matching hypothesis on the augmented set nor
information about which edges are fictitious is required.

Private H10.
-/
noncomputable section
namespace TheoremP.Mobius.Deferred
open Finset Classical Matching TheoremP.Mobius.Stage

variable {m n b : ℕ} {W : Type}
local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "Ed" => E (n+b) n
local notation "Y" => Input Rs (n+b) n (Vtx (n+b) n)

variable (ks k D : ℕ)
    (fam : Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (bit : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)
    (rest : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Fin 4 × Bool)
    (word : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → W)
    (y : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n))

local notation "wit" => supWit ks k D fam query sat
local notation "logF" => (fun ρ T => UnionWitness.log (wit (Sigma.mk ρ T)))
local notation "initF" => (fun ρ T => UnionWitness.used₀ (wit (Sigma.mk ρ T)))
local notation "side" => TreeSide.ofLog (fun ρ _ => fam ρ) logF initF bit rest
local notation "dt" => EncData.ofRestriction (fun ρ T => centersAux (List.reverse (logF ρ T))) word

set_option maxHeartbeats 1800000 in
theorem readResidualAt_supWit [NeZero (n/4096)]
    (hx : y.1.2 ∈ supportFamily n b ks k D (fam y.1.1) (query y.1.1) (sat y.1.1))
    (hy : y.2 ∈ transcripts CState.opts CState.next
      (s₀U fam wit y.1).slots.length (s₀U fam wit y.1))
    {e : Ed} (he : e ∈ y.1.2)
    (htag : ((side).tag y.1.1 y.1.2 e).1 = 3)
    (hcap : ClassRemainder (fam y.1.1) (n/4096) (query y.1.1))
    {J : Term (n+b) n} (hJ : J ∈ fam y.1.1)
    {C : Finset (E (m+b) m)} (hC : J.C = y.1.1.residual C) (hmem : e ∈ J.C)
    {st postS : State (n+b) n} {l : List (Step (n+b) n)}
    (hs : StarSegment (query y.1.1 st J) st postS l)
    (hc : ∀ w ∈ query y.1.1 st J, ¬ FreeV postS.P w)
    (hp : postS.P ⊆ y.1.2) (hpe : e ∉ postS.P) :
    let R := (enc dt side y).1 ∪ postS.P.map y.1.1.edge
    let f := y.1.1.edge e
    (resCands R C).length ≤ n/4096 ∧
      resField.read R C (resField.idx (n/4096) R C f) = some f := by
  intro R f
  have hf := noninserted_supWit ks k D fam query sat bit rest word y hx hy he
    (by rw [htag]; decide) (by rw [htag]; decide) postS.P hp hpe
  have hfix : y.1.1.fixed ⊆ (enc dt side y).1 := by
    intro g hg
    exact mem_union_left _ (mem_union_left _ hg)
  have ha : y.1.1.extend postS.P ⊆ R := union_subset_union hfix (Subset.refl _)
  have hlen := resCands_after_class hcap hJ hC hs hc ha
  rw [hC, mem_residual] at hmem
  exact ⟨hlen, residual_read_uninserted (m := m) (b := b) hmem hf hlen⟩

end TheoremP.Mobius.Deferred
