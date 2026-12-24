module

public import TheoremP.D9GlobalSweep
public import TheoremP.D9Unhit
public import TheoremP.D9SatSweep
public import TheoremP.D9TreeMax

@[expose] public section

/-!
# The slot bound for an original-degree sweep

Work with the actual witness of one fixed list. At each star position
the prior union is the one present just before its most recent stage.
The sweep exhausted its saturated vertices there. The current graph
is diffuse by D9Unhit. Both belong to the sampled unions.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Deferred

variable {m n b k : ℕ} {ι : Type} [Fintype ι]

def SlotOK (dd : Slot (n+b) n) : Prop :=
  (n:ℝ) ≤ (dd.1.card : ℝ) ∧ ((dd.1 ∩ dd.2.1).card : ℝ) < (n:ℝ)/4 ∧
    ((dd.1 ∩ dd.2.2).card : ℝ) < (n:ℝ)/4

private lemma row_deg (A : Finset (E (m+b) m)) (x : Fin (m+b)) :
    (TheoremP.Light.nbr A x univ).card = (A.filter (At (.inl x))).card := by
  let f : Fin m ↪ E (m+b) m := ⟨fun y => (x,y), fun _ _ h => congrArg Prod.snd h⟩
  rw [← card_map f]
  congr 1
  ext ⟨z,y⟩
  constructor
  · intro h
    obtain ⟨v,hv,he⟩ := mem_map.mp h
    rw [← he]
    exact mem_filter.mpr ⟨(mem_filter.mp hv).2,rfl⟩
  · intro h
    obtain ⟨hm,ha⟩ := mem_filter.mp h
    change z = x at ha
    subst z
    exact mem_map.mpr ⟨y, mem_filter.mpr ⟨mem_univ _,hm⟩,rfl⟩

private lemma col_deg (A : Finset (E (m+b) m)) (y : Fin m) :
    (TheoremP.Light.nbc A y univ).card = (A.filter (At (.inr y))).card := by
  let f : Fin (m+b) ↪ E (m+b) m := ⟨fun x => (x,y), fun _ _ h => congrArg Prod.fst h⟩
  rw [← card_map f]
  congr 1
  ext ⟨x,z⟩
  constructor
  · intro h
    obtain ⟨v,hv,he⟩ := mem_map.mp h
    rw [← he]
    exact mem_filter.mpr ⟨(mem_filter.mp hv).2,rfl⟩
  · intro h
    obtain ⟨hm,ha⟩ := mem_filter.mp h
    change z = y at ha
    subst z
    exact mem_map.mpr ⟨x, mem_filter.mpr ⟨mem_univ _,hm⟩,rfl⟩

private theorem one_slot {hnm : n ≤ m} {α : Type} {Is : Finset α}
    {Jt Lt : α → Finset (E (m+b) m)} {𝒰 : Finset (Finset (E (m+b) m))} {t : ℕ}
    {ρ : Restriction (m+b) m (n+b) n}
    (hg : ρ ∈ goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 t))
    (hb : 9*b < 7*n) (xs : List (Term (m+b) m)) (C : Finset (E (m+b) m))
    (hU : unionC xs ∈ 𝒰) (hC : C ∈ 𝒰) (hl : DiffuseDeg (b := b) C)
    (w : Vtx (n+b) n) (hw : ¬SatOrig xs (ρ.vertex w)) :
    SlotOK (b := b) (opp w, nbr (ρ.residual (unionC xs)) w, nbr (ρ.residual C) w) := by
  have hn : 0 < n := by omega
  have hm : (0:ℝ) < m := by exact_mod_cast hn.trans_le hnm
  cases w with
  | inl x =>
    apply slot_row hg hn hU hC
    · rw [row_deg]
      have h : 8 * ((unionC xs).filter (At (.inl (ρ.row x)))).card < m := lt_of_not_ge hw
      exact (by rw [lt_div_iff₀ (by norm_num), mul_comm]; exact_mod_cast h)
    · linarith [hl.1 (ρ.row x)]
  | inr y =>
    apply slot_col hg hb hU hC
    · rw [col_deg]
      have h : 8 * ((unionC xs).filter (At (.inr (ρ.col y)))).card < m+b := lt_of_not_ge hw
      exact (by rw [lt_div_iff₀ (by norm_num), mul_comm]; exact_mod_cast h)
    · push_cast
      linarith [hl.2 (ρ.col y), Nat.cast_nonneg (α := ℝ) b]

private theorem stageOrig_mem_len (base : List (Term (m+b) m)) (l : List (Step (n+b) n)) :
    (stageOrig base l).length ≤ l.countP isStageStep ∧ ∀ y ∈ stageOrig base l, y ∈ base := by
  induction l with
  | nil => simp [stageOrig]
  | cons s l ih =>
    cases s <;> try simpa [stageOrig, List.countP_cons, isStageStep] using ih
    rename_i i
    cases he : base[i]? with
    | none =>
      simp only [stageOrig, he]
      exact ⟨ih.1.trans (by simp [List.countP_cons, isStageStep]), ih.2⟩
    | some a =>
      simp only [stageOrig, he, List.length_cons, List.mem_cons]
      refine ⟨by simpa [List.countP_cons, isStageStep] using Nat.succ_le_succ ih.1, ?_⟩
      rintro y (rfl | hy)
      · exact List.mem_of_getElem? he
      · exact ih.2 y hy


private lemma prior_free {s : Step (n+b) n} {l : List (Step (n+b) n)}
    {w : Vtx (n+b) n} (h : FreeV (logP (s::l)) w) : FreeV (logP l) w := by
  intro e he
  apply h
  rw [← List.singleton_append, logP_append]
  exact mem_union_right _ he

section Induction
variable {α : Type} {Is : Finset α} {Jt Lt : α → Finset (E (m+b) m)}
    {t : ℕ} {hnm : n ≤ m} {ρ : Restriction (m+b) m (n+b) n}
    {L : ι → Finset (E (m+b) m)} {base : List (Term (m+b) m)}

set_option maxHeartbeats 2000000 in
private theorem slots_acc
    (hg : ρ ∈ goodΩ hnm (SBad (n := n) Is Jt Lt (TheoremP.Light.padU L k) t))
    (hb : 9*b < 7*n)
    (hbase : ∀ y ∈ base, (y.C = ∅ ∨ ∃ j, y.C = L j) ∧ DiffuseDeg (b := b) y.C)
    (l : List (Step (n+b) n)) (h : SweepLog ρ base l)
    (hc : l.countP isStageStep ≤ k+1) :
    ∃ (U C : Finset (E (n+b) n)),
      U ∪ C = ρ.residual (unionC (stageOrig base l)) ∧
      (∀ w, FreeV (logP l) w → SlotOK (b := b) (opp w, nbr U w, nbr C w)) ∧
      ∀ tail dd, dd ∈ slotsAux (base.map (Term.pull ρ)) (l.reverse ++ tail) ∅ ∅ →
        SlotOK (b := b) dd ∨ dd ∈ slotsAux (base.map (Term.pull ρ)) tail U C := by
  have hn : 0 < n := by omega
  have he : (∅ : Finset (E (m+b) m)) ∈ TheoremP.Light.padU L k := by
    simpa using TheoremP.Light.mem_padU L k ∅ (by simp)
  have h0 : DiffuseDeg (M := m) (b := b) ∅ := by
    simp [DiffuseDeg, TheoremP.Light.nbr, TheoremP.Light.nbc]
    constructor <;> intro <;> positivity
  induction l with
  | nil =>
    refine ⟨∅, ∅, by simp [stageOrig, unionC, residual_empty], ?_, fun _ _ hd => .inr hd⟩
    intro w _
    have hm := hn.trans_le hnm
    cases w <;> simp [SlotOK, opp_card_inl, opp_card_inr, nbr] <;>
      positivity
  | cons s l ih =>
    have ht : SweepLog ρ base l := fun v y u hy => h (s::v) y u (by simp [hy])
    have hs := h [] s l rfl
    have hcl : l.countP isStageStep ≤ k+1 := by
      rw [List.countP_cons] at hc
      omega
    obtain ⟨U,C,hUC,hfree,hread⟩ := ih ht hcl
    have hstep : ∀ tail dd,
        dd ∈ slotsAux (base.map (Term.pull ρ)) ((s::l).reverse ++ tail) ∅ ∅ →
        SlotOK (b := b) dd ∨ dd ∈ slotsAux (base.map (Term.pull ρ)) (s::tail) U C := by
      intro tail dd hd
      apply hread
      simpa using hd
    cases s with
    | stage i =>
      let A := stageOrig base l
      let X := ((base[i]?).map (·.C)).getD ∅
      have hU : unionC A ∈ TheoremP.Light.padU L k := by
        have ht' := stageOrig_mem_len base l
        exact unionC_padU L k A (ht'.1.trans hcl) fun y hy =>
          (hbase y (ht'.2 y hy)).1
      have hC : X ∈ TheoremP.Light.padU L k ∧ DiffuseDeg (b := b) X := by
        unfold X
        cases hf : base[i]? with
        | none => exact ⟨he,h0⟩
        | some a =>
          obtain ⟨ha,hd⟩ := hbase a (List.mem_of_getElem? hf)
          refine ⟨?_,hd⟩
          change a.C ∈ _
          rcases ha with hh | ⟨j,hh⟩
          · rwa [hh]
          · rw [hh]
            simpa using TheoremP.Light.mem_padU L k {j} (by simp)
      refine ⟨U ∪ C, ρ.residual X, ?_, ?_, ?_⟩
      · rw [hUC, ← residual_union]
        unfold X
        cases hf : base[i]? <;> simp [stageOrig, hf, unionC, union_comm]
      · intro w hw
        rw [hUC]
        exact one_slot hg hb A X hU hC.1 hC.2 w (hs w (prior_free hw))
      · intro tail dd hd
        refine (hstep tail dd hd).imp id ?_
        rw [slotsAux]
        have hx : ((((base.map (Term.pull ρ))[i]?).map (·.C)).getD ∅) = ρ.residual X := by
          unfold X
          rw [List.getElem?_map]
          cases base[i]? <;> simp [Term.pull, residual_empty]
        rw [hx]
        exact id
    | star w e =>
      refine ⟨U,C,by simpa [stageOrig] using hUC,fun v hv => hfree v (prior_free hv),?_⟩
      intro tail dd hd
      rcases hstep tail dd hd with hx | hx
      · exact .inl hx
      rw [slotsAux,List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact .inl (hfree w hs.2)
      · exact .inr hx
    | _ =>
      all_goals
        refine ⟨U,C,by simpa [stageOrig] using hUC,fun v hv => hfree v (prior_free hv),?_⟩
        intro tail dd hd
        simpa only [slotsAux] using hstep tail dd hd

theorem slots_of_sweep
    (hg : ρ ∈ goodΩ hnm (SBad (n := n) Is Jt Lt (TheoremP.Light.padU L k) t))
    (hb : 9*b < 7*n)
    (hbase : ∀ y ∈ base, (y.C = ∅ ∨ ∃ j, y.C = L j) ∧ DiffuseDeg (b := b) y.C)
    (l : List (Step (n+b) n)) (h : SweepLog ρ base l)
    (hc : l.countP isStageStep ≤ k+1) :
    ∀ dd ∈ slotsAux (base.map (Term.pull ρ)) l.reverse ∅ ∅, SlotOK (b := b) dd := by
  obtain ⟨U,C,_,_,hr⟩ := slots_acc hg hb hbase l h hc
  intro dd hd
  simpa [slotsAux] using hr [] dd (by simpa using hd)
end Induction


/-- A common code with the degree and membership information needed
both by the sweep and by the four sampling properties. -/
def SweepData (c : MaskCode m n b) (Lb : ι → List (Term (m+b) m))
    (L : ι → Finset (E (m+b) m)) : Prop :=
  ∀ j, ∀ J ∈ Lb j, J.C ∈ c.masks ∧ J.H.card < n ∧
    (∃ a, J.C = L a) ∧ DiffuseDeg (b := b) J.C

theorem MaskCode.slots {α : Type} {Is : Finset α} {Jt Lt : α → Finset (E (m+b) m)}
    {t : ℕ} {hnm : n ≤ m} {L : ι → Finset (E (m+b) m)}
    {Lb : ι → List (Term (m+b) m)} {c : MaskCode m n b}
    (hdata : SweepData c Lb L) (hb : 9*b < 7*n)
    (r ks k D : ℕ)
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (i : ι × Fin (5 * 2^r + 2))
    (x : Σ _ : Restriction (m+b) m (n+b) n, Finset (E (n+b) n))
    (hg : x.1 ∈ goodΩ hnm (SBad (n := n) Is Jt Lt (TheoremP.Light.padU L k) t)) :
    ∀ dd ∈ slotsAux (c.family r Lb i x.1)
        (supWit ks k D (c.family r Lb i) query (c.policy k) x).log.reverse ∅ ∅,
      SlotOK (b := b) dd := by
  have hn : 0 < n := by omega
  have hs := c.supWit_family r ks k D Lb hn (fun j J hj =>
    ⟨(hdata j J hj).1, (hdata j J hj).2.1⟩) query i x
  have hc := stages_supWit ks k D (c.family r Lb i) query (c.policy k) x
  apply slots_of_sweep hg hb _ _ hs hc
  intro y hy
  obtain ⟨hy,_⟩ := List.mem_filter.mp hy
  rcases oddFN_C _ _ _ y hy with h | ⟨z,hz,he⟩
  · refine ⟨.inl h, ?_⟩
    rw [h]
    simp [DiffuseDeg, TheoremP.Light.nbr, TheoremP.Light.nbc]
    constructor <;> intro <;> positivity
  · obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hz
    change y.C = J.C at he
    rw [he]
    exact ⟨.inr (hdata _ _ hJ).2.2.1, (hdata _ _ hJ).2.2.2⟩


section Net
open ModFrege TheoremP.Mobius.NetData
variable {p d a r : ℕ} {σ : Type} [LinearOrder ι]
variable (G : Net p σ ι d) (g : σ → Bool → NetData.Mark (a+b) a)
    (τ : Restriction (a+b) a (m+b) m)

/-- The actual first matching provides the inputs for the code, without
any additional population, class, or list hypotheses. -/
theorem sweepData_exists (hs : Fintype.card ι ≤ 2^r) (hm : 0 < m) (hn : d9k r ≤ n)
    (hJ : ∀ i ∈ unhit G (mkG G g) τ.fixed,
      (JtR G τ.row τ.col (mkG G g) i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*m) :
    let Hb := HbR G (mkG G g) τ.fixed τ.row τ.col
    ∃ c : MaskCode m n b, SweepData c (netBaseD G g τ Hb)
      (fun i => TheoremP.Light.relab τ.row τ.col (lightO G g τ Hb i)) := by
  intro Hb
  let L := CtR G (mkG G g) τ.fixed τ.row τ.col
  have hr : r < n := by unfold d9k at hn; omega
  obtain ⟨c,hc⟩ := maskCode_exists (n := n) (univ.image L)
    (card_image_le.trans (by simpa using hs)) hr
  refine ⟨c, ?_⟩
  intro j J hj
  obtain ⟨i,hi,rfl⟩ := netBaseD_unhit G g τ Hb j J hj
  have he : (botBase G (mkT G g τ) Hb i).C = L i := by rw [mkT_eq]; rfl
  have he' : Hb i = denseV (JtR G τ.row τ.col (mkG G g) i) := by
    simp only [Hb, HbR, ite_eq_left hi]
  refine ⟨?_, ?_, ⟨i,he.trans (CtR_eq_lightO G g τ i)⟩, ?_⟩
  · rw [hc, he]
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
  · change (Hb i).card < n
    rw [he']
    exact (denseV_card hm (by omega : 0 < 6*(r+1)) _ (hJ i hi)).trans_le hn
  · rw [he]
    unfold L CtR
    rw [show HbR G (mkG G g) τ.fixed τ.row τ.col i = _ from he']
    exact diffuseDeg_of_denseV _

/-- The strict margin and size conditions are automatic in the D9 regime. -/
theorem sweep_regime (r p d K : ℕ) (hp : 2 ≤ p) (hd : 2 ≤ d) (hK : 2^162 ≤ K) :
    0 < d9m r p d K ∧ d9k r ≤ d9n r p d ∧ 9*d9b r p d < 7*d9n r p d := by
  have h1 := d9_3k_le_3n64 r p d hp hd
  have h2 := d9b_lt_d9n r p d hp
  have h3 := d9_nm r p d K hK
  omega
end Net


section SatDegree
private lemma prefP_rev_log {a c : ℕ} (l : List (Step a c)) :
    prefP l.reverse = logP l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    unfold prefP at ih ⊢
    simp at ih
    cases s <;> simp [List.filterMap_append, List.filterMap_cons, stepP, logP, ih]

private lemma prefX_rev {a c : ℕ} (fam : List (Term a c)) (l : List (Step a c)) :
    prefX fam l.reverse = prefX fam l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [List.reverse_cons, prefX_append, ih, union_comm]
    rfl

/-- Bound on the chosen witness itself. An existential bound on a
different witness for the same support would be insufficient. -/
theorem supWit_logP_lt {γ : Type} (ks kt D : ℕ)
    (fam : γ → List (Term (n+b) n))
    (query : γ → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : γ → State (n+b) n → List (Vtx (n+b) n)) (hk : ks ≤ 2*kt) (hkt : 1 ≤ kt)
    (hsat : ∀ ρ st, (sat ρ st).length ≤ 2*kt)
    (hq : ∀ ρ st J, (query ρ st J).length ≤ 2*kt)
    (x : Σ _ : γ, Finset (E (n+b) n)) :
    (logP (supWit ks kt D fam query sat x).log).card < 3*kt := by
  rw [supWit]
  split_ifs with h
  · have hc := Classical.choose_spec (exists_cut_of_mem h)
    generalize Classical.choose (exists_cut_of_mem h) = z at hc ⊢
    obtain ⟨hp,hs,_⟩ := hc
    have hE : z.1.1.card ≤ 2*kt := by
      simp only [smallIdx, mem_sigma, mem_filter, mem_univ, true_and] at hp
      omega
    have hcard := P_treeSt _ _ kt (2*kt) _ _ _ (hsat x.1) (hq x.1) hE (by omega)
      (kt+1) _ (by simp; omega) z.2 hs
    have hr := (root_inv _ _ _ _ _ _ _ hs).1.1
    change (logP z.2.log).card < _
    rw [← hr]
    omega
  · simp [logP]; omega


private theorem slot_sat_degree {α : Type} {Is : Finset α} {Jt Lt : α → Finset (E (m+b) m)}
    {t : ℕ} {hnm : n ≤ m} {L : ι → Finset (E (m+b) m)}
    {ρ : Restriction (m+b) m (n+b) n}
    (hg : ρ ∈ goodΩ hnm (SBad (n := n) Is Jt Lt (TheoremP.Light.padU L k) t))
    (hn : 0 < n) (hkn : 64*(3*k) ≤ 3*n)
    {xs : List (Term (m+b) m)} (hbase : ∀ y ∈ xs, y.C = ∅ ∨ ∃ j, y.C = L j)
    {l : List (Step (n+b) n)} (h : SweepLog ρ xs l) (hc : l.countP isStageStep ≤ k+1)
    (hsize : (logP l).card < 3*k)
    (pre : List (Step (n+b) n)) (w : Vtx (n+b) n) (e : E (n+b) n)
    (suf : List (Step (n+b) n)) (hpre : pre ++ .sat w e :: suf = l.reverse) :
    n / 16 ≤ satDeg (xs.map (Term.pull ρ)) pre w := by
  have he : l = suf.reverse ++ .sat w e :: pre.reverse := by
    simpa using congrArg List.reverse hpre.symm
  have hs := h _ _ _ he
  rw [SweepCheck] at hs
  have hf : FreeV (prefP pre) w := by
    have hf' := hs.2.1
    rw [← prefP_rev_log, List.reverse_reverse] at hf'
    exact hf'
  have hu : SatOrig (stageOrig xs pre.reverse) (ρ.vertex w) :=
    (mem_filter.mp hs.2.2.1).2.1
  have hp : (prefP pre).card ≤ 3*k := by
    have hsub : logP pre.reverse ⊆ logP l := by
      rw [he, logP_append, logP]
      exact fun _ hx => mem_union_right _ (mem_insert_of_mem hx)
    have hh := (card_le_card hsub).trans hsize.le
    rwa [← prefP_rev_log, List.reverse_reverse] at hh
  have hW : ∀ {β : Type} [DecidableEq β] (f : E (n+b) n → β),
      (((prefP pre).image f).card : ℝ) ≤ 3*(n:ℝ)/64 := by
    intro β _ f
    have hnat := (Nat.mul_le_mul_left 64 (card_image_le (f:=f) |>.trans hp)).trans hkn
    rw [le_div_iff₀ (by norm_num),mul_comm]
    exact_mod_cast hnat
  have hcnt : pre.reverse.countP isStageStep ≤ k+1 := by
    rw [he, List.countP_append, List.countP_cons] at hc
    omega
  obtain ⟨hcount,hmem⟩ := stageOrig_mem_len xs pre.reverse
  have hG := unionC_padU L k _ (hcount.trans hcnt) (fun z hz => hbase z (hmem z hz))
  have hX := prefX_eq_residual ρ xs pre.reverse
  rw [prefX_rev] at hX
  have hgood := good_not_bad hg
  rw [freeC_eq_map, freeR_eq_map] at hgood
  have hm := hn.trans_le hnm
  have hreal : (n:ℝ) / 16 ≤ satDeg (xs.map (Term.pull ρ)) pre w := by
    cases w with
    | inl i =>
      refine satDeg_ge_n16 ρ _ _ pre i n hgood.1 hG hm ?_ hX hf _
        (fun e he => mem_image_of_mem (fun f => ρ.col f.2) he) (hW _)
      rw [row_deg, div_le_iff₀ (by norm_num), mul_comm]
      have hx : m ≤ 8 * origDeg (stageOrig xs pre.reverse) (.inl (ρ.row i)) := hu
      unfold origDeg at hx
      exact_mod_cast hx
    | inr j =>
      have hs' : ((n+b : ℕ):ℝ)/16 ≤ satDeg (xs.map (Term.pull ρ)) pre (.inr j) := by
        refine satDeg_ge_n16_col ρ _ _ pre j (n+b) hgood.2 hG (by omega) ?_ hX hf _
          (fun e he => mem_image_of_mem (fun f => ρ.row f.1) he) ?_
        · rw [col_deg, div_le_iff₀ (by norm_num), mul_comm]
          have hx : m+b ≤ 8 * origDeg (stageOrig xs pre.reverse) (.inr (ρ.col j)) := hu
          unfold origDeg at hx
          exact_mod_cast hx
        · apply (hW _).trans
          gcongr
          exact Nat.le_add_right _ _
      exact le_trans (by gcongr; exact Nat.le_add_right _ _) hs'
  rw [div_le_iff₀ (by norm_num)] at hreal
  have hnat : n ≤ satDeg (xs.map (Term.pull ρ)) pre w * 16 := by exact_mod_cast hreal
  omega
end SatDegree


/-- The n/16 saturation degree at every chosen witness prefix. -/
theorem MaskCode.sat_degree {α : Type} {Is : Finset α} {Jt Lt : α → Finset (E (m+b) m)}
    {t : ℕ} {hnm : n ≤ m} {L : ι → Finset (E (m+b) m)}
    {Lb : ι → List (Term (m+b) m)} {c : MaskCode m n b}
    (hdata : SweepData c Lb L) 
    (r ks k D : ℕ) (hks : ks ≤ 2*k) (hk : 1 ≤ k) (hkn : 64*(3*k) ≤ 3*n)
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (hq : ∀ ρ st J, (query ρ st J).length ≤ 2*k)
    (i : ι × Fin (5 * 2^r + 2))
    (ρ : Restriction (m+b) m (n+b) n)
    (hg : ρ ∈ goodΩ hnm (SBad (n := n) Is Jt Lt (TheoremP.Light.padU L k) t))
    (T : Finset (E (n+b) n)) :
    ∀ pre w e suf, pre ++ .sat w e :: suf =
        (supWit ks k D (c.family r Lb i) query (c.policy k) ⟨ρ,T⟩).log.reverse →
      n/16 ≤ satDeg (c.family r Lb i ρ) pre w := by
  have hn : 0 < n := by omega
  have hs := c.supWit_family r ks k D Lb hn (fun j J hj =>
    ⟨(hdata j J hj).1, (hdata j J hj).2.1⟩) query i ⟨ρ,T⟩
  have hc := stages_supWit ks k D (c.family r Lb i) query (c.policy k) ⟨ρ,T⟩
  have hP := supWit_logP_lt ks k D (c.family r Lb i) query (c.policy k)
    hks hk (c.policy_length k) hq ⟨ρ,T⟩
  apply slot_sat_degree hg hn hkn _ hs hc hP
  intro y hy
  obtain ⟨hy,_⟩ := List.mem_filter.mp hy
  rcases oddFN_C _ _ _ y hy with h | ⟨z,hz,he⟩
  · exact .inl h
  · obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hz
    change y.C = J.C at he
    rw [he]
    exact .inr (hdata _ _ hJ).2.2.1

end TheoremP.Mobius.Stage
