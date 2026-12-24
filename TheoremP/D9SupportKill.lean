module

public import TheoremP.D9SupportFam
public import TheoremP.D9Kill

@[expose] public section

/-!
# H2 in `KillF` form from the support family (port item 2)

`support_killF`: from the decoder's weight bound on `supportFamily` (capped at `2|T| ≤ D`,
with `2(k + H) ≤ D`), `controlled_tail` gives a tail subspace on which, for every seed `Es`
of size `< ks` and every `U ⊆ Es`,
`KillF S x v Es (globalFamily Es U k fam query sat) (k + H) Es.card` holds: the exact form the
companion's consumers (`D9StageK`, `D9GateMid`, `D9SignedCut`) take (`KillF.up` raises the
offset to `2|Es|`).

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Graded Graded.Tail Switch RankApprox ModFrege

theorem support_killF (p a D η Sz : ℕ) [Fact p.Prime]
    (hη : 1 ≤ η) (hD : 16*η ≤ D) (hB : 65536*D ≤ p^a)
    (hlog : 65536*(η:ℝ)*Real.log (2*((p^a : ℕ) : ℝ)) ≤ ((p^a : ℕ) : ℝ))
    (hS : 65536*(η:ℝ)*Real.log (2*((Sz:ℝ)+1)) ≤ ((p^a : ℕ) : ℝ))
    {n b : ℕ} (hb : b = p^a) (hn : n = 2*(16384*b*η^2)^2) {ks k H : ℕ}
    (hkH : 2 * (k + H) ≤ D)
    {fam : List (Term (n+b) n)} {query : State (n+b) n → Term (n+b) n → List (Vtx (n+b) n)}
    {sat : State (n+b) n → List (Vtx (n+b) n)}
    (hw : weightSum (supportFamily n b ks k D fam query sat) ≤ 1/100) :
    ∃ K h κ : ℕ, K+D ≤ n ∧ 100000*(Sz+1)^6*κ ≤ h ∧
      ∀ {σ : Type} (S : System p σ (Alg (ZMod p) (n+b) n)) (x : E (n+b) n → σ),
        EdgeMap S x → (∀ s, S.A s = A (ZMod p) (K+s)) → (∀ s, S.R s = R (ZMod p) (K+s)) →
        Control S D η h κ ∧ ∃ W Y T, GoodWindow S D η h W Y ∧ T ≤ W ∧ T ≤ S.A 0 ∧
          100*gap W T ≤ h ∧
          ∀ v ∈ T, ∀ Es : Finset (E (n+b) n), IsMatching Es → Es.card < ks → ∀ U ⊆ Es,
            Leaves.KillF S x v Es (globalFamily Es U k fam query sat) (k + H) Es.card := by
  have hF : ∀ X ∈ supportFamily n b ks k D fam query sat, IsMatching X ∧ 2*X.card ≤ D :=
    fun X hX => ⟨(mem_supportFamily hX).1, (mem_supportFamily hX).2.2⟩
  obtain ⟨K,h,κ,hkd,hκ,rest⟩ := d9_tail p a D η Sz hη hD hB hlog hS hb hn _ hF hw
  refine ⟨K,h,κ,hkd,hκ,?_⟩
  intro σ S x hx ha hr
  obtain ⟨hc,W,Y,T,win,h1,h2,h3,hT⟩ := rest S x hx ha hr
  refine ⟨hc,W,Y,T,win,h1,h2,h3,fun v hv Es hm hc' U hU => ?_⟩
  refine Leaves.killF_of_old fun T' hT' hle => hT v hv T' ?_
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨⟨Es, U⟩,
    mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hm, hc'⟩, mem_powerset.mpr hU⟩, hT'⟩,
    by omega⟩

end TheoremP.Mobius.Stage
