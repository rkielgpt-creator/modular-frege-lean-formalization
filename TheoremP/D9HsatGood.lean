module

public import TheoremP.D9H2Window

@[expose] public section

/-!
# `hsat` on the good event: `h2_top_famX` and `h2_top_window` with `x.1 ∈ Ω`

Prior art checked (23 Dec, 02:50 UTC): `hsat` is asked for **every** `ρ` in `h2_top_famX`
(D9H2TopX, constant seat) and `h2_top_window` (D9H2Window, constant seat), but its only
consumer, `assembly_listX`'s `hInv`, is already gated to `x.1 ∈ Ω`, and `supWit_inv_all` reads
`hsl` only at its own `x`.  The slot bounds are sampling facts (`D9SlotBound`), so they hold on
the good event only.  No other seat's file is edited: the two theorems are copied here with
the gated binder.

* `supWit_inv_at`: `supWit_inv_all` with `hsl` at the one `x` only.
* **`h2_top_famXΩ`**, **`h2_top_windowΩ`**: `h2_top_famX`, `h2_top_window` with
  `hsat : ∀ i x, x.1 ∈ Ω → …`; proofs unchanged except the `hInv` line.

Written by the thread "Check the research companion against the repo" (thread session,
Opus 5.5), P vs NP team (account 3), 23 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF
  TheoremP.Graded.D9Assembly

variable {m n b : ℕ}

/-- `supWit_inv_all` with the slot bounds asked at the one `x`. -/
theorem supWit_inv_at {γ : Type} (ks kt D : ℕ) (fam : γ → List (Term (n+b) n))
    (query : γ → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : γ → State (n+b) n → List (Vtx (n+b) n)) {n' : ℝ} (hn' : 0 ≤ n')
    (x : Σ _ : γ, Finset (E (n+b) n))
    (hsl : x.2 ∈ supportFamily n b ks kt D (fam x.1) (query x.1) (sat x.1) →
      ∀ d ∈ slotsAux (fam x.1) (supWit ks kt D fam query sat x).log.reverse ∅ ∅,
      n' ≤ (d.1.card : ℝ) ∧ ((d.1 ∩ d.2.1).card : ℝ) < n'/4 ∧ ((d.1 ∩ d.2.2).card : ℝ) < n'/4)
    (hD : 12 * (D:ℝ) ≤ n') :
    CState.Inv n' (s₀U fam (supWit ks kt D fam query sat) x).slots.length
      (s₀U fam (supWit ks kt D fam query sat) x) := by
  by_cases hx : x.2 ∈ supportFamily n b ks kt D (fam x.1) (query x.1) (sat x.1)
  · exact supWit_inv ks kt D fam query sat x hx (hsl hx) hD
  · have hw : supWit ks kt D fam query sat x = ⟨[], ∅⟩ := by
      rw [supWit, dif_neg hx]
    refine ⟨rfl, ?_, ?_⟩
    · intro d hd
      simp [s₀U, s₀, hw, slotsAux] at hd
    · simp [s₀U, s₀, hw, slotsAux]
      linarith

set_option maxHeartbeats 4000000 in
theorem h2_top_famXΩ {ι : Type} (I : Finset ι)
    (Ω : Finset (Restriction (m+b) m (n+b) n)) (hΩ : Ω.Nonempty)
    (k H ks D : ℕ) (hk : 9 ≤ k) (hI : 128000 * I.card ≤ 4^k)
    (F : ι → Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (n' : ℝ) (hn' : 3 ≤ n') (hD12 : 12 * (D:ℝ) ≤ n')
    (N₂ L Qw : ℕ) {Aw : ℝ} (hn0 : 0 < n) (hA0 : 0 ≤ Aw)
    (hNF : (N₂:ℝ) ≤ 6 * (n'/3)) (hAQ : 3 * (6 * Aw * Qw) / n ≤ 3/4096)
    (hN : (N₂ : ℝ) * (3 / n) ≤ 6) (hL : (L : ℝ) * (3 / n) ≤ 3/4096)
    (hb : b ≤ n) (hnm : 2*n ≤ m) (hA : 4*(n:ℝ)^2 ≤ (m:ℝ)*Aw)
    (hLy : ((layer (m+b) m (m-n)).card : ℝ) ≤ 2 * Ω.card)
    -- the word data (second seat)
    (bit : ι → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)
    (tagRest : ι → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Fin 4 × Bool)
    (hrest : ∀ i ρ T e, (tagRest i ρ T e).1 ≠ 0)
    (Wp : ι → ∀ j, WordParamsX (Restriction (m+b) m (n+b) n) (n+b) n j N₂ L Qw)
    -- saturation bounds (third seat): slot degrees at the witness
    (hsat : ∀ i, ∀ x : Σ _ : Restriction (m+b) m (n+b) n, Finset (E (n+b) n), x.1 ∈ Ω →
      x.2 ∈ supportFamily n b ks k D (F i x.1) (query x.1) (sat x.1) →
      ∀ d ∈ slotsAux (F i x.1) (supWit ks k D (F i) query sat x).log.reverse ∅ ∅,
      n' ≤ (d.1.card : ℝ) ∧ ((d.1 ∩ d.2.1).card : ℝ) < n'/4 ∧ ((d.1 ∩ d.2.2).card : ℝ) < n'/4)
    -- saturation bounds (third seat): `hlayer` (i)
    (hwords : ∀ i ∈ I, ∀ j, ∀ y ∈
      (Ω.sigma fun ρ => (supportFamily n b ks k D (F i ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        (fun x => transcripts CState.opts CState.next
          (s₀U (F i) (supWit ks k D (F i) query sat) x).slots.length
          (s₀U (F i) (supWit ks k D (F i) query sat) x)),
      mkWordX (TreeSide.ofLog (fun ρ _ => F i ρ)
          (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).log)
          (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).used₀) (bit i) (tagRest i))
        (Wp i j) y ∈ wordsX j N₂ L Qw)
    -- H-inj (second seat's edge steps, dyadic seat's `hsound`)
    (hinj : ∀ i ∈ I, ∀ j, Set.InjOn
      (fun y => enc (EncData.ofRestriction
          (fun ρ T => centersAux (supWit ks k D (F i) query sat ⟨ρ, T⟩).log.reverse)
          (mkWordX (TreeSide.ofLog (fun ρ _ => F i ρ)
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
    (hbp : b = p^a) (hnη : n = 2*(16384*b*η^2)^2) (hks : ks = 2 * k) (hkH : 2 * (k + H) ≤ D)
    -- the literal link (companion reader)
    (Good : Restriction (m+b) m (n+b) n → List (Term (n+b) n) → Prop)
    (hlink : ∀ ρ ∈ Ω, ∀ fam, Good ρ fam → ∃ i ∈ I, F i ρ = fam) :
    ∃ ρ ∈ Ω, ∃ K h κ : ℕ, K+D ≤ n ∧ 100000*(Sz+1)^6*κ ≤ h ∧
      ∀ {σ : Type} (S : System p σ (Alg (ZMod p) (n+b) n)) (x : E (n+b) n → σ),
        EdgeMap S x → (∀ s, S.A s = A (ZMod p) (K+s)) → (∀ s, S.R s = R (ZMod p) (K+s)) →
        Control S D η h κ ∧ ∃ W Y T, GoodWindow S D η h W Y ∧ T ≤ W ∧ T ≤ S.A 0 ∧
          100*gap W T ≤ h ∧
          ∀ v ∈ T, ∀ fam, Good ρ fam →
            Leaves.H2mid S x v k (query ρ) (sat ρ) fam H := by
  -- the decoder
  set Fam : Restriction (m+b) m (n+b) n → ι → Finset (Finset (E (n+b) n)) :=
    fun ρ i => supportFamily n b ks k D (F i ρ) (query ρ) (sat ρ) with hFam
  have hmem : ∀ ρ i X, X ∈ Fam ρ i → IsMatching X ∧ k ≤ X.card := fun ρ i X hX =>
    ⟨(mem_supportFamily hX).1, (mem_supportFamily hX).2.1⟩
  obtain ⟨ρ, hρ, hw⟩ := assembly_listX (m := m) Ω hΩ I k hI Fam hmem n' hn'
    (fun i x => s₀U (F i) (supWit ks k D (F i) query sat) x)
    (fun i x hx => supWit_inv_at ks k D (F i) query sat (by linarith) x
      (hsat i x hx) hD12)
    N₂ L Qw hn0 hA0 hNF hAQ hN hL
    (fun i j y => enc (EncData.ofRestriction
          (fun ρ T => centersAux (supWit ks k D (F i) query sat ⟨ρ, T⟩).log.reverse)
          (mkWordX (TreeSide.ofLog (fun ρ _ => F i ρ)
            (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).used₀) (bit i) (tagRest i))
            (Wp i j)))
        (TreeSide.ofLog (fun ρ _ => F i ρ)
            (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).used₀) (bit i) (tagRest i)) y)
    hinj
    (fun i hi j y hy => by
      obtain ⟨hy1, hy2⟩ := mem_sigma.mp hy
      obtain ⟨-, hyT⟩ := mem_sigma.mp hy1
      obtain ⟨hyF, hcard⟩ := mem_filter.mp hyT
      have hst := supWit_treeStars ks k D (F i) query sat y.1 hyF
      have hj : ((TreeSide.ofLog (fun ρ _ => F i ρ)
            (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).used₀) (bit i)
            (tagRest i)).order y.1.1 y.1.2).length = j := by
        rw [← hcard]
        exact orderOf_length _ _ hst
      obtain ⟨h2, h3⟩ := hlayer_supWit (F i) query sat (bit i) (tagRest i)
        (Wp i j).toWordParams y hyF (hrest i y.1.1 y.1.2) hy2 hj
      exact ⟨hwords i hi j y hy, h2, h3⟩)
    hb hnm hA hLy
  -- one tail window for all families
  obtain ⟨K, h, κ, hkd, hκ, rest⟩ := support_killF_list p a D η Sz hη hDη hB hlog hS hbp hnη
    (ks := ks) (k := k) (H := H) hkH I (fam := fun i => F i ρ) (query := query ρ)
    (sat := sat ρ) hw
  refine ⟨ρ, hρ, K, h, κ, hkd, hκ, ?_⟩
  intro σ S x hx ha hr
  obtain ⟨hc, W, Y, T, win, h1, h2, h3, hT⟩ := rest S x hx ha hr
  refine ⟨hc, W, Y, T, win, h1, h2, h3, fun v hv fam hfam => ?_⟩
  obtain ⟨i, hi, rfl⟩ := hlink ρ hρ fam hfam
  exact Leaves.h2mid_of_killF fun Es hEs hcard U hU =>
    hT v hv i hi Es hEs (hks ▸ hcard) U hU

set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 600 in
/-- **H2 at the assembly's window** (`D = 16Δ`, `η = LC·R^(d−2)`; MT l. 12), extended words,
`Ω` = the sampling good event, families `γ × Fin (5·2^r+2)`. -/
theorem h2_top_windowΩ (r p K d : ℕ) [Fact p.Prime] {m n b k η Δ : ℕ}
    (hk : k = 2^20 * (6*(r+1))) (hd : 2 ≤ d)
    (hη : η = LC p * (rate p (6*(r+1)))^(d-2)) (hΔ : Δ = LC p * (rate p (6*(r+1)))^(d-1))
    (hb : b = p ^ Nat.clog p (2^30*(d+1)*Δ)) (hn : n = 2*(16384*b*η^2)^2)
    (hm : m = K * (6*(r+1)) * n) (hK : 2^162 ≤ K) (hK' : K ≤ 2^230) (hnm : n ≤ m)
    -- the circuit data (companion reader's `d9_main`): terms, low parts, unions
    {ιs : Type} (Is : Finset ιs) (Jt Lt : ιs → Finset (Fin (m+b) × Fin m))
    (𝒰 : Finset (Finset (Fin (m+b) × Fin m))) (hIs : Is.card ≤ 2^r)
    (hJ : ∀ i ∈ Is, (Jt i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*m)
    (hL : ∀ i ∈ Is, (Lt i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*m)
    (hrow : ∀ i ∈ Is, ∀ x ∈ (univ : Finset (Fin (m+b))),
      ((TheoremP.Light.nbr (Lt i) x univ).card : ℝ) ≤ (m:ℝ)/(2^50*(6*(r+1) : ℕ)))
    (hcol : ∀ i ∈ Is, ∀ y ∈ (univ : Finset (Fin m)),
      ((TheoremP.Light.nbc (Lt i) y univ).card : ℝ) ≤ (m:ℝ)/(2^50*(6*(r+1) : ℕ)))
    (hU : 𝒰.card ≤ (2^r+1)^(k+1))
    {γ : Type} [Fintype γ] (hγ : Fintype.card γ ≤ 2^r)
    (Ω : Finset (Restriction (m+b) m (n+b) n))
    (hΩ : Ω = goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1))))
    (F : γ × Fin (5 * 2^r + 2) → Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (bit : γ × Fin (5 * 2^r + 2) → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)
    (tagRest : γ × Fin (5 * 2^r + 2) → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) →
      E (n+b) n → Fin 4 × Bool)
    (hrest : ∀ i ρ T e, (tagRest i ρ T e).1 ≠ 0)
    (Wp : γ × Fin (5 * 2^r + 2) → ∀ j, WordParamsX (Restriction (m+b) m (n+b) n) (n+b) n j (2*n)
      (n/4096) (21 * 2^141 * (6*(r+1))))
    (hsat : ∀ i, ∀ x : Σ _ : Restriction (m+b) m (n+b) n, Finset (E (n+b) n), x.1 ∈ Ω →
      x.2 ∈ supportFamily n b (2*k) k (16*Δ) (F i x.1) (query x.1) (sat x.1) →
      ∀ d ∈ slotsAux (F i x.1) (supWit (2*k) k (16*Δ) (F i) query sat x).log.reverse ∅ ∅,
      (n:ℝ) ≤ (d.1.card : ℝ) ∧ ((d.1 ∩ d.2.1).card : ℝ) < (n:ℝ)/4 ∧ ((d.1 ∩ d.2.2).card : ℝ) < (n:ℝ)/4)
    (hwords : ∀ i ∈ (univ : Finset (γ × Fin (5 * 2^r + 2))), ∀ j, ∀ y ∈
      (Ω.sigma fun ρ => (supportFamily n b (2*k) k (16*Δ) (F i ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        (fun x => transcripts CState.opts CState.next
          (s₀U (F i) (supWit (2*k) k (16*Δ) (F i) query sat) x).slots.length
          (s₀U (F i) (supWit (2*k) k (16*Δ) (F i) query sat) x)),
      mkWordX (TreeSide.ofLog (fun ρ _ => F i ρ)
          (fun ρ T => (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).log)
          (fun ρ T => (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).used₀) (bit i) (tagRest i))
        (Wp i j) y ∈ wordsX j (2*n) (n/4096) (21 * 2^141 * (6*(r+1))))
    (hinj : ∀ i ∈ (univ : Finset (γ × Fin (5 * 2^r + 2))), ∀ j, Set.InjOn
      (fun y => enc (EncData.ofRestriction
          (fun ρ T => centersAux (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).log.reverse)
          (mkWordX (TreeSide.ofLog (fun ρ _ => F i ρ)
            (fun ρ T => (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).used₀) (bit i) (tagRest i))
            (Wp i j)))
        (TreeSide.ofLog (fun ρ _ => F i ρ)
            (fun ρ T => (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).used₀) (bit i) (tagRest i)) y)
      ↑((Ω.sigma fun ρ => (supportFamily n b (2*k) k (16*Δ) (F i ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        fun x => transcripts CState.opts CState.next
          (s₀U (F i) (supWit (2*k) k (16*Δ) (F i) query sat) x).slots.length
          (s₀U (F i) (supWit (2*k) k (16*Δ) (F i) query sat) x)))
    (Js : γ → Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (hlink : ∀ g, ∀ ρ ∈ Ω, ∀ fam, Leaves.OddFamL (Js g ρ) fam → ∃ i, F (g, i) ρ = fam) :
    ∃ ρ ∈ Ω, ∃ K h κ : ℕ, K+16*Δ ≤ n ∧ 100000*(2^r+1)^6*κ ≤ h ∧
      ∀ {σ : Type} (S : System p σ (Alg (ZMod p) (n+b) n)) (x : E (n+b) n → σ),
        EdgeMap S x → (∀ s, S.A s = A (ZMod p) (K+s)) → (∀ s, S.R s = R (ZMod p) (K+s)) →
        Control S (16*Δ) η h κ ∧ ∃ W Y T, GoodWindow S (16*Δ) η h W Y ∧ T ≤ W ∧ T ≤ S.A 0 ∧
          100*gap W T ≤ h ∧
          ∀ v ∈ T, ∀ g fam, Leaves.OddFamL (Js g ρ) fam →
            Leaves.H2mid S x v k (query ρ) (sat ρ) fam (2*k) := by
  -- the numbers
  have hI : 128000 * (univ : Finset (γ × Fin (5 * 2^r + 2))).card ≤ 4^k := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fin]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hγ)) (count_window r hk)
  obtain ⟨hX, hη1, hηΔ, hΔt, hB, hlog, hS, hn329, hbn⟩ :=
    window_numbers p (r := r) hd rfl hη hΔ hb hn
  have hr1 : 1 ≤ r + 1 := by omega
  have ht2 : 6*(r+1) ≤ (6*(r+1))^2 := Nat.le_self_pow two_ne_zero _
  have hn269 : 2^269 * (6*(r+1))^2 ≤ n :=
    le_trans (Nat.mul_le_mul_right _ (by norm_num)) hn329
  have hKn : 2^40 * K * (6*(r+1)) ≤ n := by
    calc 2^40 * K * (6*(r+1)) ≤ 2^40 * 2^230 * (6*(r+1)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK')
      _ ≤ 2^329 * (6*(r+1))^2 := Nat.mul_le_mul (by norm_num) ht2
      _ ≤ n := hn329
  have hk9 : 9 ≤ k := by rw [hk]; omega
  have hkΔ : k ≤ Δ := by rw [hk]; omega
  have hn0 : 0 < n := by omega
  have hnR : (0:ℝ) < n := by exact_mod_cast hn0
  have hK0 : (0:ℝ) < K := by
    have : 0 < K := lt_of_lt_of_le (by positivity) hK
    exact_mod_cast this
  have ht0 : (0:ℝ) < ((6*(r+1) : ℕ) : ℝ) := by positivity
  -- the good event
  obtain ⟨hΩne, hLy⟩ := hLy_sampling (n := n) (b := b) Is Jt Lt 𝒰 (r := r) (K := K) (k := k) rfl hIs
    hn269 hm (le_trans (by norm_num) hK) (le_trans hK' (by norm_num)) hKn hbn hJ hL hrow hcol (by rw [hk]) hU
  subst hΩ
  refine h2_top_famXΩ (univ : Finset (γ × Fin (5 * 2^r + 2))) _ hΩne k (2*k) (2*k) (16*Δ) hk9
    hI
    F query sat (n:ℝ) (by exact_mod_cast (show 3 ≤ n by omega))
    (by exact_mod_cast (show 12 * (16*Δ) ≤ n by omega))
    (2*n) (n/4096) (21 * 2^141 * (6*(r+1))) (Aw := 4 * (n:ℝ) * (1 + (b:ℝ)/m) / (K * ((6*(r+1) : ℕ) : ℝ)))
    hn0 (by positivity)
    (by push_cast; linarith)
    (by
      -- the column factor `1 + b/m` (columns use `(m+b)/deg`) and the unary class code
      have h63 : 63 * b ≤ m := by
        rw [hm]
        calc 63 * b ≤ 63 * n := by omega
          _ ≤ K * n := Nat.mul_le_mul_right _ (le_trans (by norm_num) hK)
          _ ≤ K * (6*(r+1)) * n := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
      have hm0 : (0:ℝ) < m := by
        have : 0 < m := by omega
        exact_mod_cast this
      have hbm : (b:ℝ)/m ≤ 1/63 := by
        rw [div_le_iff₀ hm0]
        have : ((63 * b : ℕ) : ℝ) ≤ m := by exact_mod_cast h63
        push_cast at this; linarith
      have hb0 : (0:ℝ) ≤ (b:ℝ)/m := by positivity
      have hK2 : (2^162:ℝ) ≤ K := by exact_mod_cast hK
      have hQ : (((21 * 2^141 * (6*(r+1)) : ℕ)) : ℝ) = 21 * 2^141 * ((6*(r+1) : ℕ) : ℝ) := by
        push_cast; ring
      rw [hQ, div_le_iff₀ hnR]
      rw [show 3 * (6 * (4 * (n:ℝ) * (1 + (b:ℝ)/m) / (K * ((6*(r+1) : ℕ) : ℝ))) *
          (21 * 2^141 * ((6*(r+1) : ℕ) : ℝ))) = 1512 * 2^141 * ((1 + (b:ℝ)/m) * n) / K by
        field_simp; ring]
      rw [div_le_iff₀ hK0]
      have h1 : (1 + (b:ℝ)/m) * n ≤ 64/63 * n := by nlinarith
      have h2 : (2:ℝ)^162 * n ≤ K * n := by nlinarith
      nlinarith)
    (by push_cast; rw [show 2 * (n:ℝ) * (3 / n) = 6 by field_simp; ring])
    (by
      have h1 : ((n/4096 : ℕ) : ℝ) ≤ (n:ℝ)/4096 := by
        rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self n 4096
      calc ((n/4096 : ℕ) : ℝ) * (3/n) ≤ (n:ℝ)/4096 * (3/n) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 3/4096 := by field_simp)
    hbn (by
      rw [hm]
      calc 2*n ≤ K * n := Nat.mul_le_mul_right _ (le_trans (by norm_num) hK)
        _ ≤ K * (6*(r+1)) * n := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega)))
    (by
      have hmR : (m:ℝ) = K * ((6*(r+1) : ℕ) : ℝ) * n := by rw [hm]; push_cast; ring
      have hm0 : (0:ℝ) < m := by rw [hmR]; positivity
      have hx : (m:ℝ) * (4 * (n:ℝ) * (1 + (b:ℝ)/m) / (K * ((6*(r+1) : ℕ) : ℝ))) =
          4 * (n:ℝ)^2 + 4 * n * b / (K * ((6*(r+1) : ℕ) : ℝ)) := by
        field_simp
        rw [hmR]; ring
      rw [hx]
      have : (0:ℝ) ≤ 4 * n * b / (K * ((6*(r+1) : ℕ) : ℝ)) := by positivity
      linarith)
    hLy bit tagRest hrest Wp hsat hwords hinj p (Nat.clog p (2^30*(d+1)*Δ)) η (2^r)
    hη1 (by omega) (by rw [← hb]; omega) (by rw [← hb]; exact hlog) (by rw [← hb]; exact hS)
    hb hn rfl (by omega) (fun ρ fam => ∃ g, Leaves.OddFamL (Js g ρ) fam)
    (fun ρ hρ fam ⟨g, hf⟩ => by
      obtain ⟨i, hi⟩ := hlink g ρ hρ fam hf
      exact ⟨(g, i), mem_univ _, hi⟩) |>.imp fun ρ ⟨hρ, K, h, κ, h1, h2, rest⟩ =>
      ⟨hρ, K, h, κ, h1, h2, fun S x hx ha hr => by
        obtain ⟨hc, W, Y, T, win, a1, a2, a3, hT⟩ := rest S x hx ha hr
        exact ⟨hc, W, Y, T, win, a1, a2, a3, fun v hv g fam hf => hT v hv fam ⟨g, hf⟩⟩⟩

end TheoremP.Mobius.Stage
