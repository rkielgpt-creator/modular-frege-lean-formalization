module

public import TheoremP.D9GlobalSweep
public import TheoremP.D9TwoFam
public import TheoremP.D9CommitTag

@[expose] public section

/-!
# Masked terms at the D9 assembly interface

This is the version of D9Realize for tags on the unused allowed sets.
The decoder obligations are grouped in `MaskCode.Budget`. The saturation
policy and its length bound are fixed, and the term lists retain their
codes through pullback, singleton selection and the literal gate laws.
The base assembly and counting arguments are unchanged.
-/
noncomputable section
namespace TheoremP.Mobius.Leaves
open Finset MvPolynomial Matching Classical ModFrege Stage Graded TheoremP.SubsetInversion
  TheoremP.Graded.LocalGate TheoremP.Graded.D9Assembly RankApprox
variable {m n p : ℕ} [Fact p.Prime] {σ : Type}
  {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ}

/-- Only the allowed sets outside `Hs` carry the mask. -/
def maskTerm (M Jset : Finset (E m n)) (Hs : Finset (Vtx m n)) : Term m n :=
  {termOf Jset Hs with A := fun w => if w ∈ Hs then (termOf Jset Hs).A w else M}

theorem small_mask (hx : EdgeMap S x) (Bd : Board S x) {T : Submodule (ZMod p) (Alg (ZMod p) m n)}
    (hT : T ≤ S.A 0) {t k : ℕ} (hkC : k ≤ kC t)
    {query : State m n → Term m n → List (Vtx m n)} {sat : State m n → List (Vtx m n)}
    (hsat : ∀ st, (sat st).length ≤ 2 * k) (hquery : ∀ st J, (query st J).length ≤ 2 * k)
    {γ ι : Type} {Js : γ → List (Term m n)}
    (hF : ∀ v ∈ T, ∀ g fam, OddFamL (Js g) fam → H2mid S x v k query sat fam (2 * k))
    {A : ι → Poly p σ} {s : Finset ι} (g : γ) (j : ℕ) (hj : j < (Js g).length)
    {M : Finset (E m n)} (Jset : Finset (E m n)) (Hs : Finset (Vtx m n)) (Tl : ι → Finset (E m n))
    (hJ : (Js g)[j] = maskTerm M Jset Hs) (hHs : Hs.card < k) (hl : ∀ c ∈ s, Literal S x (A c) (Tl c))
    (hsub : ∀ c ∈ s, Tl c ⊆ Jset) (hcov : ∀ e ∈ Jset, ∃ c ∈ s, e ∈ Tl c) :
    ∀ v ∈ T, JoinLaw S (aC p t) s A (1 - gP (p := p) k query sat x [(Js g)[j]] ^ (p - 1)) v := by
  intro v hv
  have hp2 := (Fact.out : p.Prime).two_le
  have hbot : 2 * k * (p + 7) ≤ aC p t := by unfold aC; nlinarith
  obtain ⟨hA, hedges, hcover, hcoverC⟩ := termOf_lits (I := s) (T := Tl) Jset Hs hsub hcov
  have hJH : ((Js g)[j]).H.card < k := by rw [hJ]; exact hHs
  refine JoinLaw.mono (bottom_lit_params hx Bd (hT hv) k _ hJH ?_ query sat hsat hquery
    (hF v hv g _ (Or.inl (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩)))))
    (hF v hv g _ (Or.inr ⟨j, hj, rfl⟩)) hl ?_ ?_ ?_) hbot
  · rw [hJ]
    intro w hw
    change w ∈ Hs at hw
    simpa only [maskTerm, ite_eq_left hw] using hA w hw
  · rw [hJ]
    intro i hi e he
    rcases hedges i hi e he with ⟨w,hw,he'⟩ | he'
    · refine Or.inl ⟨w,hw,?_⟩
      simpa only [maskTerm, ite_eq_left (show w ∈ Hs from hw)] using he'
    · exact Or.inr he'
  · rw [hJ]
    intro w hw e he
    exact hcover _ hw e (by
      simpa only [maskTerm, ite_eq_left (show w ∈ Hs from hw)] using he)
  · rw [hJ]
    exact hcoverC

end TheoremP.Mobius.Leaves
namespace TheoremP.Mobius.Stage
open Finset Classical Matching
open Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF TheoremP.Graded.D9Assembly
  TheoremP.Mobius.NetData TheoremP.Graded.LocalGate MvPolynomial

variable {m n b : ℕ}

/-- The remaining counting inputs for the global policy, in the exact
word format of `h2_top_windowΩ`. -/
def MaskCode.Budget {γ : Type} [Fintype γ] (code : MaskCode m n b)
    (r k Δ : ℕ) (Lb : γ → List (Term (m+b) m))
    (Ω : Finset (Restriction (m+b) m (n+b) n)) : Prop :=
  let F := code.family r Lb
  let sat := code.policy k
  ∃ query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n),
    (∀ ρ st J, (query ρ st J).length ≤ 2*k) ∧
  ∃ bit : γ × Fin (5 * 2^r + 2) → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool,
  ∃ Wp : γ × Fin (5 * 2^r + 2) → ∀ j, WordParamsX (Restriction (m+b) m (n+b) n) (n+b) n j (2*n)
      (n/4096) (21 * 2^141 * (6*(r+1))),
  let tagRest := commitTagF (2*k) k (16*Δ) F query sat;
    (∀ i, ∀ x : Σ _ : Restriction (m+b) m (n+b) n, Finset (E (n+b) n), x.1 ∈ Ω →
      x.2 ∈ supportFamily n b (2*k) k (16*Δ) (F i x.1) (query x.1) (sat x.1) →
      ∀ d ∈ slotsAux (F i x.1) (supWit (2*k) k (16*Δ) (F i) query sat x).log.reverse ∅ ∅,
      (n:ℝ) ≤ (d.1.card : ℝ) ∧ ((d.1 ∩ d.2.1).card : ℝ) < (n:ℝ)/4 ∧ ((d.1 ∩ d.2.2).card : ℝ) < (n:ℝ)/4)
    ∧ (∀ i ∈ (univ : Finset (γ × Fin (5 * 2^r + 2))), ∀ j, ∀ y ∈
      (Ω.sigma fun ρ => (supportFamily n b (2*k) k (16*Δ) (F i ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        (fun x => transcripts CState.opts CState.next
          (s₀U (F i) (supWit (2*k) k (16*Δ) (F i) query sat) x).slots.length
          (s₀U (F i) (supWit (2*k) k (16*Δ) (F i) query sat) x)),
      mkWordX (TreeSide.ofLog (fun ρ _ => F i ρ)
          (fun ρ T => (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).log)
          (fun ρ T => (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).used₀) (bit i) (tagRest i))
        (Wp i j) y ∈ wordsX j (2*n) (n/4096) (21 * 2^141 * (6*(r+1))))
    ∧ (∀ i ∈ (univ : Finset (γ × Fin (5 * 2^r + 2))), ∀ j, Set.InjOn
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

set_option maxHeartbeats 8000000 in
/-- Assembly from a masked budget. The same tag represents one bottom
term throughout all odd lists in which it occurs. -/
theorem d9_netMask (r p K d : ℕ) [Fact p.Prime] {k η Δ : ℕ}
    (hk : k = 2^20 * (6*(r+1))) (hd : 2 ≤ d)
    (hη : η = LC p * (rate p (6*(r+1)))^(d-2)) (hΔ : Δ = LC p * (rate p (6*(r+1)))^(d-1))
    (hb : b = p ^ Nat.clog p (2^30*(d+1)*Δ)) (hn : n = 2*(16384*b*η^2)^2)
    (hm : m = K * (6*(r+1)) * n) (hK : 2^162 ≤ K) (hK' : K ≤ 2^230) (hnm : n ≤ m)
    -- circuit term data, from the upstream circuit normal form (MS l. 7, 19, 23, 24)
    {ιs : Type} (Is : Finset ιs) (Jt Lt : ιs → Finset (Fin (m+b) × Fin m))
    (𝒰 : Finset (Finset (Fin (m+b) × Fin m))) (hIs : Is.card ≤ 2^r)
    (hJ : ∀ i ∈ Is, (Jt i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*m)
    (hL : ∀ i ∈ Is, (Lt i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*m)
    (hrow : ∀ i ∈ Is, ∀ x ∈ (univ : Finset (Fin (m+b))),
      ((TheoremP.Light.nbr (Lt i) x univ).card : ℝ) ≤ (m:ℝ)/(2^50*(6*(r+1) : ℕ)))
    (hcol : ∀ i ∈ Is, ∀ y ∈ (univ : Finset (Fin m)),
      ((TheoremP.Light.nbc (Lt i) y univ).card : ℝ) ≤ (m:ℝ)/(2^50*(6*(r+1) : ℕ)))
    (hU : 𝒰.card ≤ (2^r+1)^(k+1))
    -- the odd lists, one per depth-two OR
    {ι₀ : Type} [Fintype ι₀] (hγ : Fintype.card ι₀ ≤ 2^r)
    (Lb : ι₀ → List (Term (m+b) m)) (hN : ∀ g, (Lb g).length ≤ 2^r)
    (code : MaskCode m n b)
    (cert : code.Budget r k Δ Lb (goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1))))) :
    ∃ ρ ∈ (goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))), ∃ K₀ : ℕ, K₀ + 16 * Δ ≤ n ∧
      ∀ {σ : Type} (S : System p σ (Alg (ZMod p) (n+b) n)) (x : E (n+b) n → σ),
      EdgeMap S x → ((∀ s, S.A s = A (ZMod p) (K₀+s)) → (∀ s, S.R s = R (ZMod p) (K₀+s)) →
        ∀ {ι : Type} [Fintype ι] [LinearOrder ι] (G : Net p σ ι d), Fintype.card ι ≤ 2^r →
        ∀ (Jset : ι → Finset (E (n+b) n)) (Hs : ι → Finset (Vtx (n+b) n))
          (tag : ι → Finset (E (n+b) n)) (Tl : ι → ι → Finset (E (n+b) n)) (kill : ι → Prop),
        (∀ j s, G.depth j = 1 → G.atGate j = .dis s → ¬ kill j →
          (∃ g jj, ∃ hjj : jj < (aliveFamily ρ ((Lb g).map (code.mark ρ))).length,
            (aliveFamily ρ ((Lb g).map (code.mark ρ)))[jj] = Leaves.maskTerm (tag j) (Jset j) (Hs j)) ∧
          (Hs j).card < k ∧ (∀ c ∈ s, Literal S x (val0 G c) (Tl j c)) ∧
          (∀ c ∈ s, Tl j c ⊆ Jset j) ∧ (∀ e ∈ Jset j, ∃ c ∈ s, e ∈ Tl j c)) →
        (∀ j s, G.depth j = 1 → G.atGate j = .dis s → kill j → ∃ c ∈ s, S.ev (val0 G c) = 1) →
        (∀ i s, G.depth i = 2 → G.atGate i = .dis s →
          ∃ g, ∃ ch : ℕ → ι, (NetData.odd G i).filter (fun c => ¬ kill (NetData.base G c)) =
              (range (aliveFamily ρ ((Lb g).map (code.mark ρ))).length).image ch ∧
            ∀ jj (hjj : jj < (aliveFamily ρ ((Lb g).map (code.mark ρ))).length),
              (aliveFamily ρ ((Lb g).map (code.mark ρ)))[jj] =
              Leaves.maskTerm (tag (NetData.base G (ch jj))) (Jset (NetData.base G (ch jj))) (Hs (NetData.base G (ch jj)))) →
        ∀ {Fc : CNF σ}, S.Input Fc → ¬ Refutation G Fc) := by
  obtain ⟨query,hqueryL,bit,Wp,hsat,hwords,hinj⟩ := cert
  let sat := code.policy k
  have hsatL : ∀ ρ st, (sat ρ st).length ≤ 2 * k := code.policy_length k
  obtain ⟨ρ, hρ, K₀, hh, κ, hKD, hκ, rest⟩ := h2_top_windowΩ r p K d hk hd hη hΔ hb hn hm hK hK' hnm
    Is Jt Lt 𝒰 hIs hJ hL hrow hcol hU hγ _ rfl (code.family r Lb) query sat bit
    (commitTagF (2*k) k (16*Δ) (code.family r Lb) query sat)
    (fun i ρ T e => hrest_tagRestOf _ _ e) Wp hsat hwords hinj
    (fun g ρ => aliveFamily ρ ((Lb g).map (code.mark ρ))) (fun j ρ _ => code.hlink r Lb hN j ρ)
  refine ⟨ρ, hρ, K₀, hKD, fun {σ} S x hx ha hr => ?_⟩
  have Bd : Board S x := TheoremP.Mobius.Board.of_levels hx ha hr
  obtain ⟨hc, W, Z, T, win, -, hT0, t3, hF⟩ := rest S x hx ha hr
  intro ι _ _ G hs Jset Hs tag Tl kill hbotd hkill hlist Fc inp
  have hkC : k = kC (6*(r+1)) := hk
  have ht : 6*(r+1) = 6*(r+1) := rfl
  have hp2 := (Fact.out : p.Prime).two_le
  -- the bottom value of a list term
  let bot : ι → Poly p σ := fun j =>
    1 - Leaves.gP (p := p) k (query ρ) (sat ρ) x [Leaves.maskTerm (tag j) (Jset j) (Hs j)] ^ (p - 1)
  -- choices at depth ≤ 1: a killed OR is the constant 1
  let D1 : ι → Poly p σ := fun j =>
    if 0 < G.depth j ∧ G.depth j ≤ 1 ∧ ∃ s, G.atGate j = .dis s then
      (if kill j then 1 else bot j) else 0
  obtain ⟨B1, v1⟩ := values G D1
  have h01 : ∀ i, G.depth i = 0 → D1 i = 0 := fun i hi => by simp [D1, hi]
  have hD1 : ∀ j s, G.depth j = 1 → G.atGate j = .dis s → ¬ kill j → B1 j = bot j :=
    fun j s h1 e hk' => by
      rw [v1.dis e]; simp only [D1]; rw [ite_eq_left ⟨by omega, by omega, s, e⟩, ite_eq_right hk']
  have hD1k : ∀ j s, G.depth j = 1 → G.atGate j = .dis s → kill j → B1 j = 1 :=
    fun j s h1 e hk' => by
      rw [v1.dis e]; simp only [D1]; rw [ite_eq_left ⟨by omega, by omega, s, e⟩, ite_eq_left hk']
  have hbotdeg : ∀ j, (bot j).totalDegree ≤ muC p (6*(r+1)) := fun j => by
    refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
    refine (Leaves.pow_degree' _ (Leaves.gP_degree (p := p) k _ _ x _) _).trans ?_
    unfold muC; rw [hkC]
    calc (p - 1) * (2 * kC (6*(r+1))) = 2 * kC (6*(r+1)) * (p - 1) := by ring
      _ ≤ _ := le_rfl
  -- values of depth-0 children are the canonical ones
  have hlit0 : ∀ j s, G.depth j = 1 → G.atGate j = .dis s → ∀ c ∈ s, B1 c = val0 G c :=
    fun j s h1 e c hc => val0_eq G v1 h01 c (by have := G.lowerOr e c hc; omega)
  -- the fused value at each OR of depth 2
  have choose2 : ∀ i, ∃ y, ∀ s, G.depth i = 2 → G.atGate i = .dis s →
      Leaves.GateLitC S x W T (6*(r+1)) (limitCost r (Module.finrank (ZMod p) W) κ) k (query ρ)
        (sat ρ) (fun g => aliveFamily ρ ((Lb g).map (code.mark ρ))) B1 s y := by
    intro i
    by_cases hi : G.depth i = 2 ∧ ∃ s, G.atGate i = .dis s
    · obtain ⟨h2, s, e⟩ := hi
      obtain ⟨g, ch, hodd, htm⟩ := hlist i s h2 e
      -- an odd child: sign `true`, base an OR of depth 1
      have hoddc : ∀ c ∈ NetData.odd G i, NetData.sign G c = true ∧
          G.depth (NetData.base G c) = 1 ∧ ∃ s', G.atGate (NetData.base G c) = .dis s' := by
        intro c hm
        obtain ⟨hmc, hq, hpos, s', e'⟩ := mem_filter.mp hm
        rw [children_dis G e] at hmc
        have hb1 : G.depth (NetData.base G c) = 1 := by
          have := (NetData.stem_spec G c).lower; dsimp only at this
          have := G.lowerOr e _ hmc; omega
        exact ⟨hq, hb1, s', e'⟩
      have hch : ∀ jj (hj : jj < (aliveFamily ρ ((Lb g).map (code.mark ρ))).length), B1 (ch jj) =
          Leaves.gP (p := p) k (query ρ) (sat ρ) x [(aliveFamily ρ ((Lb g).map (code.mark ρ)))[jj]] ^
            (p - 1) := by
        intro jj hj
        have hm : ch jj ∈ (NetData.odd G i).filter (fun c => ¬ kill (NetData.base G c)) :=
          hodd ▸ mem_image_of_mem ch (mem_range.2 hj)
        obtain ⟨hm, hnk⟩ := mem_filter.mp hm
        obtain ⟨hq, hb1, s', e'⟩ := hoddc _ hm
        rw [(NetData.stem_spec G (ch jj)).value B1 v1.neg, hq, hD1 _ s' hb1 e' hnk]
        simp only [NetData.flip, ite_true, bot, htm jj hj]
        ring
      set kO := (NetData.odd G i).filter (fun c => kill (NetData.base G c)) with hkO
      set u' := NetData.rest G i ∪ kO with hu'
      let q' : ι → Finset ι := fun c => if c ∈ kO then ∅ else NetData.expand G c
      have hrest_odd : ∀ c ∈ NetData.rest G i, c ∉ NetData.odd G i := by
        intro c hc hm
        obtain ⟨-, hn⟩ := mem_filter.mp hc
        obtain ⟨-, hq, hor⟩ := mem_filter.mp hm
        exact hn ⟨hq, hor⟩
      have hsmall : ∀ v ∈ T, ∀ c ∈ u', JoinLaw S (aC p (6*(r+1))) (q' c) B1 (B1 c) v := by
        intro v hv c hc
        rcases mem_union.1 hc with hc | hc
        · have hcq : q' c = NetData.expand G c := by
            simp only [q']; rw [ite_eq_right fun h => hrest_odd c hc (mem_filter.1 h).1]
          rw [hcq]
          obtain ⟨hjc, hn⟩ := mem_filter.mp hc
          rw [children_dis G e] at hjc
          have hdj : G.depth c ≤ 1 := by have := G.lowerOr e _ hjc; omega
          by_cases hor : NetData.IsOr G (NetData.base G c)
          · have hq : NetData.sign G c = false := Bool.eq_false_iff.mpr fun he => hn ⟨he, hor⟩
            obtain ⟨hpos, s', e'⟩ := hor
            have hb1 : G.depth (NetData.base G c) = 1 := by
              have := (NetData.stem_spec G c).lower; dsimp only at this; omega
            have hex : NetData.expand G c = s' := by
              simp only [NetData.expand, ite_eq_left (show NetData.IsOr G (NetData.base G c) from
                ⟨hpos, s', e'⟩), children_dis G e']
            have hval : B1 c = B1 (NetData.base G c) := by
              rw [(NetData.stem_spec G c).value B1 v1.neg, hq]; rfl
            by_cases hk' : kill (NetData.base G c)
            · obtain ⟨c', hc', h1⟩ := hkill _ s' hb1 e' hk'
              rw [hval, hD1k _ s' hb1 e' hk', hex]
              exact Leaves.joinLaw_one hc' (by rw [hlit0 _ s' hb1 e' c' hc']; exact h1)
            · obtain ⟨⟨g', jj, hlt, hJ⟩, hHs, hl, hsub, hcov⟩ := hbotd _ s' hb1 e' hk'
              have hB : B1 c = 1 - Leaves.gP (p := p) k (query ρ) (sat ρ) x
                  [(aliveFamily ρ ((Lb g').map (code.mark ρ)))[jj]] ^ (p - 1) := by
                rw [hval, hD1 _ s' hb1 e' hk']; simp only [bot, hJ]
              rw [hB, hex]
              exact Leaves.small_mask hx Bd hT0 hkC.le (hsatL ρ) (hqueryL ρ) hF g' jj hlt
                (Jset (NetData.base G c)) (Hs (NetData.base G c)) (Tl (NetData.base G c)) hJ hHs
                (fun c' hc' => by rw [hlit0 _ s' hb1 e' c' hc']; exact hl c' hc') hsub hcov v hv
          · have hex : NetData.expand G c = {c} := by simp only [NetData.expand, ite_eq_right hor]
            rw [hex]
            exact Leaves.small_single c (deg_one v1 h01 c hdj le_rfl fun h => (hor h).elim).2
        · have hcq : q' c = ∅ := by simp only [q']; rw [ite_eq_left hc]
          obtain ⟨hm, hk'⟩ := mem_filter.mp hc
          obtain ⟨hq, hb1, s', e'⟩ := hoddc _ hm
          have h0 : B1 c = 0 := by
            rw [(NetData.stem_spec G c).value B1 v1.neg, hq, hD1k _ s' hb1 e' hk']
            simp [NetData.flip]
          rw [hcq, h0]; exact Leaves.joinLaw_zero
      have hwsub : ∀ j, (∃ c ∈ u', j ∈ q' c) → j ∈ NetData.flat G i := by
        rintro j ⟨c, hc, hjc⟩
        rcases mem_union.1 hc with hc | hc
        · have hcq : q' c = NetData.expand G c := by
            simp only [q']; rw [ite_eq_right fun h => hrest_odd c hc (mem_filter.1 h).1]
          rw [hcq] at hjc
          simp only [NetData.flat, mem_biUnion]; exact ⟨c, hc, hjc⟩
        · simp only [q', ite_eq_left hc] at hjc; simp at hjc
      obtain ⟨Ao, hAo⟩ := Leaves.gateLit_ord_d9 (x := x) hd ht hη hΔ hc win (query ρ) (sat ρ)
        (fun g => aliveFamily ρ ((Lb g).map (code.mark ρ))) g ch hch (u := u') (f := B1)
        (q := q') (b := aC p (6*(r+1))) rfl
        (fun j hj => flat_degree v1 h01 i (by omega) e j (hwsub j (by simpa [mem_biUnion] using hj)))
        ((card_le_univ _).trans hs) hsmall le_rfl
      refine ⟨1 - (1 - Leaves.Yp (p := p) k (query ρ) (sat ρ) x
        (aliveFamily ρ ((Lb g).map (code.mark ρ))) (aliveFamily ρ ((Lb g).map (code.mark ρ))).length) * (1 - Ao),
        fun s'' h2' e'' => Or.inl ?_⟩
      have hss : s'' = s := Gate.dis.inj (e''.symm.trans e)
      have hsplit : s = (range (aliveFamily ρ ((Lb g).map (code.mark ρ))).length).image ch ∪ u' := by
        rw [← partition G e, ← hodd, hu', hkO]
        ext c; simp only [mem_union, mem_filter]; tauto
      rw [hss, hsplit]
      convert hAo
    · exact ⟨0, fun s h2 e => (hi ⟨h2, s, e⟩).elim⟩
  choose Y2 hY2 using choose2
  let D2 : ι → Poly p σ := fun j => if G.depth j ≤ 1 then D1 j else Y2 j
  obtain ⟨Ag, v2⟩ := values G D2
  have hsame : ∀ j, G.depth j ≤ 1 → Ag j = B1 j :=
    values_agree G v2 v1 (fun j hj => by simp [D2, hj])
  have vA : Values G Ag Ag := ⟨v2.input, v2.extra, v2.neg, v2.md, fun _ => rfl⟩
  have hA2 : ∀ j s, G.atGate j = .dis s → Ag j = D2 j := fun j s e => v2.dis e
  refine assembly_values G hd rfl rfl hη hΔ hs hc win hκ t3 Ag vA (fun i s h0 e => ?_)
    (fun i s h1 e => ?_) (fun i s h2 e => ?_) inp
  · rw [hA2 i s e]; simp [D2, D1, h0]
  · rw [hsame i h1, v1.dis e]
    simp only [D1]
    split_ifs
    · simp
    · exact hbotdeg i
    · simp
  · by_cases h0i : G.depth i = 0
    · have hs0 : s = ∅ := Finset.eq_empty_of_forall_notMem fun j hj => by
        have := G.lowerOr e j hj; omega
      have h0 : Ag i = 0 := by rw [hA2 i s e]; simp [D2,D1,h0i]
      rw [h0, hs0]
      refine Or.inl ⟨1, by ring, by simp, by simp [Boolean], W, ?_, fun v _ _ => ⟨by simp,
        fun r z _ _ => ?_⟩⟩
      · unfold gap; rw [inf_idem]; simp
      · rw [sub_self, mul_zero]; exact TheoremP.Mobius.zeroAt_of_ev (map_zero _)
    have hch : ∀ j ∈ s, Ag j = B1 j := fun j hj => hsame j (by have := G.lowerOr e j hj; omega)
    by_cases h1 : G.depth i = 1
    · by_cases hk' : kill i
      · obtain ⟨c, hc, h1c⟩ := hkill i s h1 e hk'
        refine Leaves.ors_litC hx Bd hT0 (by rw [hkC]; unfold kC; omega) hkC.le (hsatL ρ)
          (hqueryL ρ) hF (Or.inr ⟨by rw [hsame i (by omega), hD1k i s h1 e hk'], c, hc, ?_⟩)
        rw [hch c hc, hlit0 i s h1 e c hc]; exact h1c
      · rw [hsame i (by omega), hD1 i s h1 e hk']
        obtain ⟨⟨g', jj, hlt, hJ⟩, hHs, hl, hsub, hcov⟩ := hbotd i s h1 e hk'
        unfold bot
        rw [← hJ]
        refine Or.inl ⟨_, rfl, ?_, bool_neg (Leaves.bool_pow' _), W, ?_, fun v hv _ => ?_⟩
        · exact (Leaves.pow_degree' _ (Leaves.gP_degree (p := p) k _ _ x _) _).trans
            (by unfold muC; rw [hkC, mul_comm (p-1)])
        · unfold gap; rw [inf_idem]; simp
        · refine Leaves.small_mask hx Bd hT0 hkC.le (hsatL ρ) (hqueryL ρ) hF g' jj hlt
            (Jset i) (Hs i) (Tl i) hJ hHs (fun c hc => ?_) hsub hcov v hv
          rw [hch c hc, hlit0 i s h1 e c hc]; exact hl c hc
    · have h2' : G.depth i = 2 := by omega
      refine Leaves.ors_litC hx Bd hT0 (by rw [hkC]; unfold kC; omega) hkC.le (hsatL ρ)
        (hqueryL ρ) hF ?_
      rw [hA2 i s e]
      simp only [D2, ite_eq_right (show ¬ G.depth i ≤ 1 by omega)]
      rcases hY2 i s h2' e with h | ⟨h1', c, hc, he1⟩
      · exact Or.inl (Leaves.GateLit.congr (fun j hj => (hch j hj).symm) h)
      · exact Or.inr ⟨h1', c, hc, by rw [hch c hc]; exact he1⟩

end TheoremP.Mobius.Stage
