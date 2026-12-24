module

public import TheoremP.D9Restrict

@[expose] public section

/-!
# H-size is not needed (port item 2)

The count (`choose_deferred`) uses the upper size bound `|T| ≤ k + D` only as a range: the
series bound `320·(1/4)^k` does not depend on `D`.  A matching on `E (n+b) n` has at most `n`
edges (`matching_card_le`), so H-size holds with `D = n` for free (`hsize_free`).

The tail step needs `2|X| ≤ D` (the `controlled_tail` budget), and `D ≪ n`; it is applied to
the members of size `≤ D/2` only (`famLe`), whose weight is no larger (`weightSum_filter_le`).
That is enough: a cut's tails are only asked of supports of nonzero weight, whose size is at
most the degree at the cut (`k + block height`, `D9Trunc.cut_degree`), and
`tails_of_supports_le` asks `hF` only on those.

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Graded Graded.Tail Switch RankApprox ModFrege

/-- A matching on `E a c` has at most `c` edges. -/
lemma matching_card_le {a c : ℕ} {T : Finset (E a c)} (h : IsMatching T) : T.card ≤ c := by
  have hinj : Set.InjOn (fun e : E a c => e.2) ↑T := by
    intro e he f hf hef
    exact Prod.ext ((h e he f hf).mpr hef) hef
  calc T.card = (T.image fun e => e.2).card := (card_image_of_injOn hinj).symm
    _ ≤ (univ : Finset (Fin c)).card := card_le_univ _
    _ = c := by simp

/-- **H-size for free**, with `D = n`. -/
lemma hsize_free {n b k kt : ℕ} {J : Term (n+b) n}
    {query : State (n+b) n → Term (n+b) n → List (Vtx (n+b) n)}
    {sat : State (n+b) n → List (Vtx (n+b) n)} :
    ∀ i ∈ smallIdx n b k, ∀ T ∈ famOf kt J query sat i, T.card ≤ kt + n :=
  fun _ _ _ hT => (matching_card_le (mem_globalFamily hT).1).trans (Nat.le_add_left _ _)

lemma weightSum_filter_le {a c : ℕ} (F : Finset (Finset (E a c))) (P : Finset (E a c) → Prop)
    [DecidablePred P] :
    weightSum (F.filter P) ≤ weightSum F := by
  unfold weightSum
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

/-- `Tails` at a cut from `X_T ≡ 0` on the members of size `≤ D` only. -/
theorem tails_of_supports_le {m n p : ℕ} [Fact p.Prime] {σ : Type}
    {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ}
    {v : Alg (ZMod p) m n} {k D : ℕ} {P B : Finset (E m n)}
    {acc : Poly p (E m n)} (ha : Above P acc) (hz : Within (P ∪ B) acc)
    (hF : ∀ T ∈ allSupports k P B, T.card ≤ D →
      ZeroAt S v (2*T.card) (MvPolynomial.rename x (Mobius.mon (K := ZMod p) T))) :
    Tails S x v k D (table acc) :=
  fun U hU hk hD hw => hF U (mem_allSupports ha hz hU hk hw) hD

set_option maxHeartbeats 1000000 in
/-- **H2 for the members of size `≤ D/2`**, with no size hypothesis on the family. -/
theorem d9_hF_le (p a D η Sz : ℕ) [Fact p.Prime]
    (hη : 1 ≤ η) (hD : 16*η ≤ D) (hB : 65536*D ≤ p^a)
    (hlog : 65536*(η:ℝ)*Real.log (2*((p^a : ℕ) : ℝ)) ≤ ((p^a : ℕ) : ℝ))
    (hS : 65536*(η:ℝ)*Real.log (2*((Sz:ℝ)+1)) ≤ ((p^a : ℕ) : ℝ))
    {n b : ℕ} (hb : b = p^a) (hn : n = 2*(16384*b*η^2)^2) {k kt : ℕ}
    {J : Term (n+b) n} {query : State (n+b) n → Term (n+b) n → List (Vtx (n+b) n)}
    {sat : State (n+b) n → List (Vtx (n+b) n)}
    (hw : weightSum ((smallIdx n b k).biUnion (famOf kt J query sat)) ≤ 1/100) :
    ∃ K h κ : ℕ, K+D ≤ n ∧ 100000*(Sz+1)^6*κ ≤ h ∧
      ∀ {σ : Type} (S : System p σ (Alg (ZMod p) (n+b) n)) (x : E (n+b) n → σ),
        EdgeMap S x → (∀ s, S.A s = A (ZMod p) (K+s)) → (∀ s, S.R s = R (ZMod p) (K+s)) →
        Control S D η h κ ∧ ∃ W Y T, GoodWindow S D η h W Y ∧ T ≤ W ∧ T ≤ S.A 0 ∧
          100*gap W T ≤ h ∧
          ∀ v ∈ T, ∀ E' : Finset (E (n+b) n), IsMatching E' → E'.card < k → ∀ U ⊆ E',
            ∀ T' ∈ globalFamily E' U kt [J] query sat, 2 * T'.card ≤ D →
              ZeroAt S v (2 * T'.card) (MvPolynomial.rename x (Mobius.mon (K := ZMod p) T')) := by
  set F := ((smallIdx n b k).biUnion (famOf kt J query sat)).filter fun X => 2 * X.card ≤ D
  have hF : ∀ X ∈ F, IsMatching X ∧ 2*X.card ≤ D := by
    intro X hX
    obtain ⟨hX, hle⟩ := mem_filter.mp hX
    obtain ⟨i, _, hX⟩ := mem_biUnion.mp hX
    exact ⟨(mem_globalFamily hX).1, hle⟩
  obtain ⟨K,h,κ,hkd,hκ,rest⟩ := d9_tail p a D η Sz hη hD hB hlog hS hb hn F hF
    ((weightSum_filter_le _ (fun X => 2 * X.card ≤ D)).trans hw)
  refine ⟨K,h,κ,hkd,hκ,?_⟩
  intro σ S x hx ha hr
  obtain ⟨hc,W,Y,T,win,h1,h2,h3,hT⟩ := rest S x hx ha hr
  refine ⟨hc,W,Y,T,win,h1,h2,h3,fun v hv E' hm hc' U hU T' hT' hle => hT v hv T' ?_⟩
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨⟨E', U⟩,
    mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hm, hc'⟩, mem_powerset.mpr hU⟩, hT'⟩, hle⟩

end TheoremP.Mobius.Stage
