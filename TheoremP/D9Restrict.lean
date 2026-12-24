module

public import TheoremP.CommonShared
public import TheoremP.D9Item2

@[expose] public section

/-!
# From the chosen restriction to the tails (port item 2, last step)

`d9_tail` is the `6d−9` copy of `shared_restriction`'s tail step: a family `F` of matchings
on the restricted board with `2|X| ≤ D` and `weightSum F ≤ 1/100` (the output of
`assembly_H2` / `assembly_treeSide`) gives, through `controlled_tail`, a start `K`, a window
`W` and a subspace `T ≤ W ≤ A_0` of gap cost `≤ h` on which `X_T ≡ 0` at level `2|X|` for
every `X ∈ F`, for **every** graded system on the levels `A(K+s)`, `R(K+s)` (the system is
chosen after the restriction).  `d9_hF` then gives H2 `hF` in `single_H2`'s form at every
`v ∈ T`.

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Graded Graded.Tail Switch RankApprox ModFrege

/-- **The tail step for the `6d−9` family.** -/
theorem d9_tail (p a D η Sz : ℕ) [Fact p.Prime]
    (hη : 1 ≤ η) (hD : 16*η ≤ D) (hB : 65536*D ≤ p^a)
    (hlog : 65536*(η:ℝ)*Real.log (2*((p^a : ℕ) : ℝ)) ≤ ((p^a : ℕ) : ℝ))
    (hS : 65536*(η:ℝ)*Real.log (2*((Sz:ℝ)+1)) ≤ ((p^a : ℕ) : ℝ))
    {n b : ℕ} (hb : b = p^a) (hn : n = 2*(16384*b*η^2)^2)
    (F : Finset (Finset (E (n+b) n)))
    (hF : ∀ X ∈ F, IsMatching X ∧ 2*X.card ≤ D) (hw : weightSum F ≤ 1/100) :
    ∃ K h κ : ℕ, K+D ≤ n ∧ 100000*(Sz+1)^6*κ ≤ h ∧
      ∀ {σ : Type} (S : System p σ (Alg (ZMod p) (n+b) n)) (x : E (n+b) n → σ),
        EdgeMap S x → (∀ s, S.A s = A (ZMod p) (K+s)) → (∀ s, S.R s = R (ZMod p) (K+s)) →
        Control S D η h κ ∧ ∃ W Y T, GoodWindow S D η h W Y ∧ T ≤ W ∧ T ≤ S.A 0 ∧
          100*gap W T ≤ h ∧
          ∀ v ∈ T, ∀ X ∈ F, ZeroAt S v (2*X.card) (MvPolynomial.rename x (mon (K := ZMod p) X)) := by
  subst b
  subst n
  obtain ⟨K,h,κ,hkd,hκ,ctl,tail⟩ := controlled_tail p a D η Sz hη hD hB hlog hS
  refine ⟨K,h,κ,hkd,hκ,?_⟩
  intro σ S x hx ha hr
  have hc := ctl S ha hr
  obtain ⟨W,Y,win⟩ := makeWindow hc
  have hW := win.sub
  rw [ha,Nat.add_zero] at hW
  obtain ⟨T,hcost,hkill⟩ := tail W hW F hF hw
  refine ⟨hc,W,Y,W ⊓ T,win,inf_le_left,inf_le_left.trans win.sub,?_,?_⟩
  · have e : W ⊓ (W ⊓ T) = W ⊓ T := inf_eq_right.mpr inf_le_left
    rw [gap,e]
    exact hcost
  · intro v hv X hX
    rw [ZeroAt,hx.ev_mon,hr]
    exact hkill v hv.2 X hX

/-- **H2 for `single_H2`** at every vector of the tail subspace, from `assembly_H2`'s family. -/
theorem d9_hF (p a D η Sz : ℕ) [Fact p.Prime]
    (hη : 1 ≤ η) (hD : 16*η ≤ D) (hB : 65536*D ≤ p^a)
    (hlog : 65536*(η:ℝ)*Real.log (2*((p^a : ℕ) : ℝ)) ≤ ((p^a : ℕ) : ℝ))
    (hS : 65536*(η:ℝ)*Real.log (2*((Sz:ℝ)+1)) ≤ ((p^a : ℕ) : ℝ))
    {n b : ℕ} (hb : b = p^a) (hn : n = 2*(16384*b*η^2)^2) {k kt Dt : ℕ}
    {J : Term (n+b) n} {query : State (n+b) n → Term (n+b) n → List (Vtx (n+b) n)}
    {sat : State (n+b) n → List (Vtx (n+b) n)}
    (hfam : ∀ i ∈ smallIdx n b k, ∀ T ∈ famOf kt J query sat i,
      IsMatching T ∧ kt ≤ T.card ∧ T.card ≤ kt + Dt)
    (hDt : 2*(kt + Dt) ≤ D)
    (hw : weightSum ((smallIdx n b k).biUnion (famOf kt J query sat)) ≤ 1/100) :
    ∃ K h κ : ℕ, K+D ≤ n ∧ 100000*(Sz+1)^6*κ ≤ h ∧
      ∀ {σ : Type} (S : System p σ (Alg (ZMod p) (n+b) n)) (x : E (n+b) n → σ),
        EdgeMap S x → (∀ s, S.A s = A (ZMod p) (K+s)) → (∀ s, S.R s = R (ZMod p) (K+s)) →
        Control S D η h κ ∧ ∃ W Y T, GoodWindow S D η h W Y ∧ T ≤ W ∧ T ≤ S.A 0 ∧
          100*gap W T ≤ h ∧
          ∀ v ∈ T, ∀ E' : Finset (E (n+b) n), IsMatching E' → E'.card < k → ∀ U ⊆ E',
            ∀ T' ∈ globalFamily E' U kt [J] query sat,
              ZeroAt S v (2 * T'.card) (MvPolynomial.rename x (mon (K := ZMod p) T')) := by
  have hF : ∀ X ∈ (smallIdx n b k).biUnion (famOf kt J query sat),
      IsMatching X ∧ 2*X.card ≤ D := by
    intro X hX
    obtain ⟨i, hi, hX⟩ := mem_biUnion.mp hX
    obtain ⟨hm, _, hle⟩ := hfam i hi X hX
    exact ⟨hm, by omega⟩
  obtain ⟨K,h,κ,hkd,hκ,rest⟩ := d9_tail p a D η Sz hη hD hB hlog hS hb hn _ hF hw
  refine ⟨K,h,κ,hkd,hκ,?_⟩
  intro σ S x hx ha hr
  obtain ⟨hc,W,Y,T,win,h1,h2,h3,hT⟩ := rest S x hx ha hr
  exact ⟨hc,W,Y,T,win,h1,h2,h3,fun v hv => hF_of_family (hT v hv)⟩

end TheoremP.Mobius.Stage
