module

public import TheoremP.D9MaskNet
public import TheoremP.D9SweepSlots

@[expose] public section

/-!
# The tagged D9 terminal theorem

The saturation policy is fixed by the first matching and mask code.
The slot estimates are supplied by `MaskCode.slots`. The residual
counting obligations are validity and injectivity of the recorded word.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching
open Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF TheoremP.Graded.D9Assembly
  TheoremP.Mobius.NetData TheoremP.Graded.LocalGate MvPolynomial

variable {m n b : ℕ}

/-- The two remaining word obligations after fixing a bounded class query. -/
def MaskCode.Words {γ : Type} [Fintype γ] (code : MaskCode m n b)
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
    (∀ i ∈ (univ : Finset (γ × Fin (5 * 2^r + 2))), ∀ j, ∀ y ∈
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

theorem MaskCode.budget_of_words {ι α : Type} [Fintype ι]
    {Is : Finset α} {Jt Lt : α → Finset (E (m+b) m)}
    {t : ℕ} {hnm : n ≤ m} {L : ι → Finset (E (m+b) m)}
    {Lb : ι → List (Term (m+b) m)} {code : MaskCode m n b}
    (hdata : SweepData code Lb L) (hb : 9*b < 7*n) {r k Δ : ℕ}
    (h : code.Words r k Δ Lb (goodΩ hnm (SBad (n := n) Is Jt Lt (TheoremP.Light.padU L k) t))) :
    code.Budget r k Δ Lb (goodΩ hnm (SBad (n := n) Is Jt Lt (TheoremP.Light.padU L k) t)) := by
  obtain ⟨query,hqueryL,bit,Wp,hwords,hinj⟩ := h
  exact ⟨query,hqueryL,bit,Wp,fun i x hg _ => MaskCode.slots hdata hb r _ _ _ query i x hg,hwords,hinj⟩

section Realize
variable {p d a M : ℕ} {σ ι : Type} [LinearOrder ι]

lemma netAlive_mask {n : ℕ} (code : MaskCode M n b) (G : Net p σ ι d) (g : σ → Bool → NetData.Mark (a+b) a)
    (τ : Restriction (a+b) a (M+b) M) (Hb : ι → Finset (Vtx (M+b) M))
    (ρ : Restriction (M+b) M (n+b) n) {i : ι} (h2 : G.depth i = 2) :
    ∃ g', ∃ ch : ℕ → ι, (odd G i).filter (fun c => ¬ (DeadOR G g τ (base G c) ∨
        ¬ Alive ρ (botBase G (mkT G g τ) Hb (base G c)))) =
        (range (aliveFamily ρ ((netBaseD G g τ Hb g').map (code.mark ρ))).length).image ch ∧
      ∀ jj (hjj : jj < (aliveFamily ρ ((netBaseD G g τ Hb g').map (code.mark ρ))).length),
        (aliveFamily ρ ((netBaseD G g τ Hb g').map (code.mark ρ)))[jj] =
        Leaves.maskTerm (code.write (botBase G (mkT G g τ) Hb (base G (ch jj))).C)
          (ρ.residual ((children G (base G (ch jj))).biUnion (mkT G g τ)))
          (ρ.heavy (Hb (base G (ch jj)))) := by
  set l := (((odd G i).filter fun c => ¬ DeadOR G g τ (base G c)).sort (· ≤ ·)).filter
    (fun c => decide (Alive ρ (botBase G (mkT G g τ) Hb (base G c)))) with hl
  have hL : aliveFamily ρ ((netBaseD G g τ Hb i).map (code.mark ρ)) =
      l.map fun c => Term.pull ρ (code.mark ρ (botBase G (mkT G g τ) Hb (base G c))) := by
    simp only [aliveFamily, netBaseD, ite_eq_right (show G.depth i ≠ 1 by omega), ite_eq_left h2, hl, filter_map_list, List.map_map, Function.comp_def, code.mark_alive]
  refine ⟨i, fun jj => l.getD jj i, ?_, fun jj hjj => ?_⟩
  · rw [hL, List.length_map]
    ext c
    simp only [mem_image, mem_range, mem_filter, not_or, not_not]
    constructor
    · rintro ⟨hc, hnd, hal⟩
      have hcl : c ∈ l := List.mem_filter.2 ⟨(Finset.mem_sort _).2 (mem_filter.2 ⟨hc, hnd⟩),
        by simpa using hal⟩
      obtain ⟨jj, hjj, rfl⟩ := List.getElem_of_mem hcl
      exact ⟨jj, hjj, List.getD_eq_getElem _ _ hjj⟩
    · rintro ⟨jj, hjj, rfl⟩
      rw [List.getD_eq_getElem _ _ hjj]
      have hm := List.mem_filter.1 (List.getElem_mem hjj)
      have hm1 := mem_filter.1 ((Finset.mem_sort _).1 hm.1)
      exact ⟨hm1.1, hm1.2, by simpa using hm.2⟩
  · have hjj' : jj < l.length := by rw [hL, List.length_map] at hjj; exact hjj
    simp only [hL, List.getElem_map, List.getD_eq_getElem _ _ hjj']
    rw [code.mark_pull, ← botTerm_pull]; rfl

end Realize

set_option maxHeartbeats 8000000 in
theorem d9_finalMask (r p K d : ℕ) [Fact p.Prime] (hd : 2 ≤ d) (hK : 2^162 ≤ K) (hK' : K ≤ 2^230)
    {σ ι : Type} [Fintype ι] [LinearOrder ι] (G : Net p σ ι d) (hs : Fintype.card ι ≤ 2^r)
    {a : ℕ} (g : σ → Bool → NetData.Mark (a+(d9b r p d)) a)
    (τ : Restriction (a+(d9b r p d)) a ((d9m r p d K)+(d9b r p d)) (d9m r p d K))
    (Hb : ι → Finset (Vtx ((d9m r p d K)+(d9b r p d)) (d9m r p d K)))
    (hHb : ∀ j, (Hb j).card < 2^20 * (6*(r+1)))
    (code : MaskCode (d9m r p d K) (d9n r p d) (d9b r p d))
    {ιs : Type} (Is : Finset ιs) (Jt Lt : ιs → Finset (Fin ((d9m r p d K)+(d9b r p d)) × Fin (d9m r p d K)))
    (𝒰 : Finset (Finset (Fin ((d9m r p d K)+(d9b r p d)) × Fin (d9m r p d K)))) (hIs : Is.card ≤ 2^r)
    (hJ : ∀ i ∈ Is, (Jt i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*(d9m r p d K))
    (hL : ∀ i ∈ Is, (Lt i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*(d9m r p d K))
    (hrow : ∀ i ∈ Is, ∀ x ∈ (univ : Finset (Fin ((d9m r p d K)+(d9b r p d)))),
      ((TheoremP.Light.nbr (Lt i) x univ).card : ℝ) ≤ ((d9m r p d K):ℝ)/(2^50*(6*(r+1) : ℕ)))
    (hcol : ∀ i ∈ Is, ∀ y ∈ (univ : Finset (Fin (d9m r p d K))),
      ((TheoremP.Light.nbc (Lt i) y univ).card : ℝ) ≤ ((d9m r p d K):ℝ)/(2^50*(6*(r+1) : ℕ)))
    (hU : 𝒰.card ≤ (2^r+1)^((d9k r)+1))
    (cert : code.Budget r (d9k r) (d9Δ r p d) (netBaseD G g τ Hb)
      (goodΩ (d9_nm r p d K hK) (SBad (n := d9n r p d) Is Jt Lt 𝒰 (6*(r+1))))) :
    ∃ ρ ∈ (goodΩ (d9_nm r p d K hK) (SBad (n := (d9n r p d)) Is Jt Lt 𝒰 (6*(r+1)))), ∃ K₀ : ℕ, K₀ + 16 * (d9Δ r p d) ≤ (d9n r p d) ∧
      ∀ (S : System p σ (Alg (ZMod p) ((d9n r p d)+(d9b r p d)) (d9n r p d))) (x : E ((d9n r p d)+(d9b r p d)) (d9n r p d) → σ),
      EdgeMap S x → (∀ s, S.A s = A (ZMod p) (K₀+s)) → (∀ s, S.R s = R (ZMod p) (K₀+s)) →
      (∀ j s, G.depth j = 1 → G.atGate j = .dis s → ∀ c ∈ s,
        NetData.Reads τ ρ S x (val0 G c) (NetData.mark G g c)) →
      ∀ {Fc : CNF σ}, S.Input Fc → ¬ Refutation G Fc := by
  obtain ⟨ρ, hρ, K₀, hKD, main⟩ := d9_netMask r p K d rfl hd rfl rfl rfl rfl rfl hK hK'
    (d9_nm r p d K hK) Is Jt Lt 𝒰 hIs hJ hL hrow hcol hU hs (netBaseD G g τ Hb)
    (fun j => (netBaseD_length G g τ Hb j).trans hs) code cert
  refine ⟨ρ, hρ, K₀, hKD, fun S x hx ha hr hlit Fc inp => ?_⟩
  refine main S x hx ha hr G hs (fun j => ρ.residual ((children G j).biUnion (mkT G g τ)))
    (fun j => ρ.heavy (Hb j)) (fun j => code.write (botBase G (mkT G g τ) Hb j).C)
    (fun _ c => ρ.residual (mkT G g τ c))
    (fun j => DeadOR G g τ j ∨ ¬ Alive ρ (botBase G (mkT G g τ) Hb j)) (fun j s h1 e hk => ?_)
    (fun j s h1 e hk => ?_)
    (fun i s h2 e => by convert netAlive_mask code G g τ Hb ρ (i := i) h2) inp
  · rw [not_or, not_not] at hk
    obtain ⟨hnd, hal⟩ := hk
    have hdis : Disjoint ρ.fixed ((children G j).biUnion (mkT G g τ)) :=
      (alive_termOf_iff ρ _ _).1 hal
    have hb : aliveFamily ρ ((netBaseD G g τ Hb j).map (code.mark ρ)) =
        [Term.pull ρ (code.mark ρ (botBase G (mkT G g τ) Hb j))] := by
      simp only [netBaseD, ite_eq_left h1, ite_eq_right hnd, List.map_singleton,
        aliveFamily_single ρ _ ((code.mark_alive ρ _).2 hal)]
    have hb0 : (aliveFamily ρ ((netBaseD G g τ Hb j).map (code.mark ρ)))[0]'(by rw [hb]; simp) =
        Leaves.maskTerm (code.write (botBase G (mkT G g τ) Hb j).C)
          (ρ.residual ((children G j).biUnion (mkT G g τ))) (ρ.heavy (Hb j)) := by
      simp only [hb, List.getElem_singleton, code.mark_pull, ← botTerm_pull]
      rfl
    have hlive : ∀ c ∈ children G j, LiveLit τ (NetData.mark G g c) := fun c hc => by
      by_contra h; exact hnd ⟨c, hc, h⟩
    rw [children_dis G e] at hdis hb0 hlive ⊢
    refine ⟨⟨j, 0, by rw [hb]; simp, hb0⟩, (ρ.heavy_le _).trans_lt (hHb j),
      fun c hc => (hlit j s h1 e c hc).1 ((survives_iff (n := d9n r p d) τ ρ _).2
        ⟨hlive c hc, disjoint_of_subset_right (subset_biUnion_of_mem (mkT G g τ) hc) hdis⟩),
      fun c hc y hy => ?_, fun y hy => ?_⟩
    · unfold Restriction.residual at hy ⊢
      rw [Finset.mem_preimage] at hy ⊢
      exact Finset.mem_biUnion.2 ⟨c, hc, hy⟩
    · unfold Restriction.residual at hy
      rw [Finset.mem_preimage, Finset.mem_biUnion] at hy
      obtain ⟨c, hc, hy⟩ := hy
      refine ⟨c, hc, ?_⟩
      unfold Restriction.residual
      rw [Finset.mem_preimage]; exact hy
  · obtain ⟨c, hc, hcd⟩ : ∃ c ∈ s, ¬ NetData.Survives τ ρ (NetData.mark G g c) := by
      rcases hk with ⟨c, hc, hl⟩ | hk
      · rw [children_dis G e] at hc
        exact ⟨c, hc, fun h => hl ((survives_iff (n := d9n r p d) τ ρ _).1 h).1⟩
      · have hnd : ¬ Disjoint ρ.fixed ((children G j).biUnion (mkT G g τ)) := fun h =>
          hk ((alive_termOf_iff ρ _ _).2 h)
        rw [children_dis G e] at hnd
        by_contra hno
        push Not at hno
        exact hnd ((disjoint_biUnion_right _ _ _).2 fun c hc =>
          ((survives_iff (n := d9n r p d) τ ρ _).1 (hno c hc)).2)
    exact ⟨c, hc, (hlit j s h1 e c hc).2 hcd⟩

open TheoremP.Light TheoremP.Light.Classes in
set_option maxHeartbeats 8000000 in
/-- The terminal implication with a single, explicit saturation policy.
The first matching and mask code are chosen before the good restriction.
The only remaining certificate is the two word obligations for some
bounded class-query policy. -/
theorem d9_phpMask (r p K d : ℕ) [Fact p.Prime] (hd : 2 ≤ d) (hK : 2^162 ≤ K) (hK' : K ≤ 2^230)
    {P Q ι : Type} [Fintype P] [Fintype Q] [Fintype ι] [LinearOrder ι] (G : Net p (P × Q) ι d)
    (hs : Fintype.card ι ≤ 2^r)
    {kt : ℕ} (hkt : 1 ≤ kt) (hq : kt*(2*(d9m r p d K)) ≤ Fintype.card Q)
    (hl : 2*(d9m r p d K)+(d9b r p d) ≤ Fintype.card P) (hp : Fintype.card P ≤ Fintype.card Q + kt*(d9b r p d)) :
    ∃ g : P × Q → Bool → NetData.Mark (2*(d9m r p d K)+(d9b r p d)) (2*(d9m r p d K)),
    ∃ τ : Restriction (2*(d9m r p d K)+(d9b r p d)) (2*(d9m r p d K)) ((d9m r p d K)+(d9b r p d)) (d9m r p d K),
    let Hb := HbR G (mkG G g) τ.fixed τ.row τ.col
    let L := fun i => TheoremP.Light.relab τ.row τ.col (lightO G g τ Hb i)
    let L₀ := fun i => TheoremP.Light.relab τ.row τ.col
      (lowO G g τ Hb ((d9m r p d K : ℝ)/(2^51*(6*(r+1) : ℕ))) i)
    let Ω := goodΩ (d9_nm r p d K hK) (SBad (n := d9n r p d)
      (unhit G (mkG G g) τ.fixed) (CtR G (mkG G g) τ.fixed τ.row τ.col) L₀
      (TheoremP.Light.padU L (d9k r)) (6*(r+1)))
    ∃ code : MaskCode (d9m r p d K) (d9n r p d) (d9b r p d),
      SweepData code (netBaseD G g τ Hb) L ∧
      (∀ i ∈ unhit G (mkG G g) τ.fixed,
        (JtR G τ.row τ.col (mkG G g) i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*(d9m r p d K)) ∧
      (code.Words r (d9k r) (d9Δ r p d) (netBaseD G g τ Hb) Ω →
        ∀ {F : CNF (P × Q)}, F ⊆ FPHPT P Q → ¬ Refutation G F) := by
  obtain ⟨-, -, -, -, -, -, -, -, hbn⟩ := window_numbers p (r := r) (t := 6*(r+1)) hd rfl rfl rfl
    rfl rfl
  have hb1 : 1 ≤ (d9b r p d) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hnm := d9_nm r p d K hK
  have hbM : (d9b r p d) ≤ (d9m r p d K) := hbn.trans hnm
  have hM : 0 < (d9m r p d K) := lt_of_lt_of_le hb1 hbM
  obtain ⟨g, hreal⟩ := tiles_realize (b := d9b r p d) (M := d9m r p d K) p (d9n r p d) hkt hq hl hp
  obtain ⟨H, U, V, hr, eU, eV, hU1, hU2, hV1, hV2, hJ0⟩ := first_matching_fin (F := forbO G (mkG G g))
    (I := univ.filter fun j => G.depth j = 1) (X := (univ : Finset (Fin (2*(d9m r p d K)+(d9b r p d)))))
    (Y := (univ : Finset (Fin (2*(d9m r p d K))))) (r := r) rfl
    ((card_le_univ _).trans (by simpa using hs)) hM hbM (by simp) (by simp)
  let τ := firstRestriction hr eU eV hU1 hU2 hV1 hV2
  have hJ : ∀ i ∈ unhit G (mkG G g) τ.fixed,
      (JtR G τ.row τ.col (mkG G g) i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*(d9m r p d K) := by
    intro i hi
    simp only [unhit, mem_filter, mem_univ, true_and] at hi
    rw [JtR_eq]
    exact hJ0 i (by simp [hi.1]) hi.2
  obtain ⟨-,hkn,hb⟩ := sweep_regime r p d K (Fact.out : p.Prime).two_le hd hK
  obtain ⟨code,hdata⟩ := sweepData_exists G g τ hs hM hkn hJ
  refine ⟨g, τ, code, hdata, hJ, ?_⟩
  intro hwords F hF
  let Hb := HbR G (mkG G g) τ.fixed τ.row τ.col
  have hθ : (0:ℝ) ≤ (d9m r p d K : ℝ)/(2^51*(6*(r+1) : ℕ)) := by positivity
  have hθle : (d9m r p d K : ℝ)/(2^51*(6*(r+1) : ℕ)) ≤ (d9m r p d K : ℝ)/(2^50*(6*(r+1) : ℕ)) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have : (0:ℝ) ≤ ((6*(r+1) : ℕ) : ℝ) := by positivity
    nlinarith
  obtain ⟨hL, hrow, hcol, hU⟩ := orig_inputsS (k := d9k r) τ.row τ.col
    (lightO G g τ Hb) (lowO G g τ Hb ((d9m r p d K : ℝ)/(2^51*(6*(r+1) : ℕ))))
    (unhit G (mkG G g) τ.fixed) (lowO_card G g τ _ _ hJ)
    (fun i _ x => (lowO_row G g τ _ hθ i x).trans hθle)
    (fun i _ y => (lowO_col G g τ _ hθ i y).trans hθle) hs
  have hHb : ∀ j, (HbR G (mkG G g) τ.fixed τ.row τ.col j).card < 2^20 * (6*(r+1)) := by
    intro j
    unfold HbR
    split_ifs with hj
    · exact denseV_card hM (by omega) _ (hJ j hj)
    · simp
  obtain ⟨ρ, hρ, K₀, hKD, main⟩ := d9_finalMask r p K d hd hK hK' G hs g τ Hb hHb code
    (unhit G (mkG G g) τ.fixed) (CtR G (mkG G g) τ.fixed τ.row τ.col) _ _
    ((card_le_univ _).trans hs) (CtR_card _ _ _ _ _ hJ) (fun i hi => hL i hi)
    (fun i hi x _ => by exact_mod_cast hrow i hi x) (fun i hi y _ => by exact_mod_cast hcol i hi y) hU
    (MaskCode.budget_of_words hdata hb hwords)
  obtain ⟨S, x, hx, ha, hr', atoms, row⟩ := hreal K₀ τ ρ
  refine main S x hx ha hr' (fun j s h1 e c hc => ?_) (fun C hC => row.input C (hF hC))
  exact NetData.zero_reads (G := G) atoms (values G (fun _ => 0)).choose_spec (fun _ _ => rfl)
    (by have := G.lowerOr e c hc; omega)

end TheoremP.Mobius.Stage
