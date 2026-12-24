module

public import TheoremP.D9TotSplit
public import TheoremP.D9BlockHeight

@[expose] public section

/-!
# H2 in kill form: the seeded, size-capped hypothesis the decoder can deliver

Prior art checked (22 Dec, 22:30 UTC): main's `D9Size.tails_of_supports_le` and
`D9Mid.H2midLe` cap the size of the members; STATUS-LEAN (PR 846, lead's ruling 22:14 UTC)
moves H2 to the seeded form `X_{E∪T} ≡ 0` at level `2|E∪T|`.  No file restates the tree-side
consumers (`root_tot`, `other_zero`, `winner_succ`, `succ_cert`, `root_split_any`) for it.

Every consumer uses H2 only to kill a product `X_E · z · X_T` for a member `T` of the seed's
family that survives at a cut or leaf (`k ≤ |T| ≤` the degree there).  `KillF … E 𝓕 D e` says
exactly that, at level `2|T| + e + deg z`, for the members of size `≤ D`:
* from the old form (`X_T ≡ 0` at `2|T|`), `e = |E|` (`killF_of_old`);
* from the seeded form (`X_{E∪T} ≡ 0` at `2|E∪T|`, matchings only), `e = 2|E|`
  (`killF_of_seeded`, in `D9SignedCut`, which has the Boolean product law).
The consumers are restated with `KillF` in place of their tails: `zeroAt_of_killF`,
`mcut_killF`, `c_half_K`, `root_tot_K`, `other_zero_K`, `root_split_any_K`, `winner_succ_K`,
`winner_succ_k_K`, `succ_cert_K`.  The proofs are those of the originals.

Written by the thread "Check the research companion against the repo" (account 3),
22 Dec 2026.  Trust: F once built.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Leaves
open Finset MvPolynomial Matching Classical ModFrege Graded Module Stage
variable {m n p : ℕ} [Fact p.Prime] {σ : Type}
  {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ} {v : Alg (ZMod p) m n}

/-- **H2 in kill form** for seed `Es`, members `𝓕` of size `≤ D`, seed offset `e`. -/
def KillF (S : System p σ (Alg (ZMod p) m n)) (x : E m n → σ) (v : Alg (ZMod p) m n)
    (Es : Finset (E m n)) (𝓕 : Finset (Finset (E m n))) (D e : ℕ) : Prop :=
  ∀ T ∈ 𝓕, T.card ≤ D → ∀ (z : Poly p σ) (r j : ℕ), z.totalDegree ≤ r →
    2 * T.card + e + r ≤ j →
    ZeroAt S v j (rename x (mon (K := ZMod p) Es) * z * rename x (mon (K := ZMod p) T))

lemma KillF.mono {Es : Finset (E m n)} {𝓕 𝓕' : Finset (Finset (E m n))} {D D' e : ℕ}
    (h : KillF S x v Es 𝓕 D e) (hF : 𝓕' ⊆ 𝓕) (hD : D' ≤ D) : KillF S x v Es 𝓕' D' e :=
  fun T hT hTD => h T (hF hT) (hTD.trans hD)

lemma KillF.up {Es : Finset (E m n)} {𝓕 : Finset (Finset (E m n))} {D e e' : ℕ}
    (h : KillF S x v Es 𝓕 D e) (he : e ≤ e') : KillF S x v Es 𝓕 D e' :=
  fun T hT hTD z r j hz fit => h T hT hTD z r j hz (by omega)

/-- The old (unseeded) form gives the kill form with offset `|E|`. -/
lemma killF_of_old {Es : Finset (E m n)} {𝓕 : Finset (Finset (E m n))} {D : ℕ}
    (hF : ∀ T ∈ 𝓕, T.card ≤ D → ZeroAt S v (2 * T.card) (rename x (mon (K := ZMod p) T))) :
    KillF S x v Es 𝓕 D Es.card := by
  intro T hT hTD z r j hz fit
  have hEs : (rename x (mon (K := ZMod p) Es)).totalDegree ≤ Es.card :=
    (totalDegree_rename_le _ _).trans (mon_degree _)
  exact (hF T hT hTD).left (y := rename x (mon (K := ZMod p) Es) * z)
    ((totalDegree_mul _ _).trans (Nat.add_le_add hEs hz)) (by omega)

/-! ### The tail lemmas in kill form -/

theorem zeroAt_of_killF (hx : EdgeMap S x) {Es P B : Finset (E m n)} {k D e r j : ℕ}
    {f : Poly p (E m n)} {z : Poly p σ} (hd : f.totalDegree ≤ D)
    (hs : ∀ M, IsMatching M → M.card < k → table f M = 0)
    (ha : Above P f) (hw : Within (P ∪ B) f) (hK : KillF S x v Es (allSupports k P B) D e)
    (hz : z.totalDegree ≤ r) (fit : 2 * D + e + r ≤ j) :
    ZeroAt S v j (rename x (mon (K := ZMod p) Es) * z * rename x f) := by
  suffices hr : ZeroAt S v j (rename x (mon (K := ZMod p) Es) * z *
      rename x (rebuild (table f))) by
    rwa [ZeroAt, map_mul, ev_rebuild S x f, ← map_mul]
  rw [rebuild, map_sum, Finset.mul_sum]
  refine ZeroAt.sum fun T _ => ?_
  by_cases hm : IsMatching T
  · by_cases hw' : wt (table f) T = 0
    · simp [hw', ZeroAt]
    have hD : T.card ≤ D := by
      by_contra h; exact hw' (wt_degree (by omega))
    have hk : k ≤ T.card := by
      by_contra h
      obtain ⟨V, hV, hne⟩ := wt_witness hw'
      exact hne (hs V (hm.mono hV) ((card_le_card hV).trans_lt (by omega)))
    have h1 := hK T (mem_allSupports ha hw hm hk hw') hD (z * C (wt (table f) T)) r j
      ((totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)) (by omega)
    rw [map_mul, rename_C]
    convert h1 using 1
    ring
  · simp [ZeroAt, map_mul, hx.ev_nonmatching hm]

theorem mcut_killF (hx : EdgeMap S x) {Es P B : Finset (E m n)} {k D e r j : ℕ}
    {acc : Poly p (E m n)} {z : Poly p σ}
    (ha : Above P acc) (hw : Within (P ∪ B) acc) (hK : KillF S x v Es (allSupports k P B) D e)
    (hacc : acc.totalDegree ≤ D) (hz : z.totalDegree ≤ r) (fit : 2 * D + e + r ≤ j) :
    ZeroAt S v j (rename x (mon (K := ZMod p) Es) * z * rename x (TTree.mcut k acc - acc)) := by
  set Z := rename x (mon (K := ZMod p) Es) * z
  set So := ∑ T : Finset (E m n) with ¬ (IsMatching T ∧ T.card < k),
    C (wt (table acc) T) * mon T
  have hpoly : TTree.mcut k acc - rebuild (table acc) = 0 - So := by
    rw [TTree.mcut, trunc, rebuild, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun T : Finset (E m n) => IsMatching T ∧ T.card < k)]
    ring
  have key : S.ev (Z * rename x (TTree.mcut k acc - acc)) = S.ev (Z * rename x (0 - So)) := by
    rw [← hpoly]; simp only [map_mul, map_sub, ev_rebuild S x acc]
  have hS : ZeroAt S v j (Z * rename x So) := by
    rw [map_sum, mul_sum]
    refine ZeroAt.sum fun T hT => ?_
    have hT' := (Finset.mem_filter.mp hT).2
    by_cases hm : IsMatching T
    · have hk : k ≤ T.card := by by_contra h; exact hT' ⟨hm, by omega⟩
      by_cases hw' : wt (table acc) T = 0
      · simp [hw', ZeroAt]
      have hD : T.card ≤ D := by
        by_contra h; exact hw' (wt_degree (by omega))
      have h1 := hK T (mem_allSupports ha hw hm hk hw') hD (z * C (wt (table acc) T)) r j
        ((totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)) (by omega)
      rw [map_mul, rename_C]
      convert h1 using 1
      ring
    · simp [ZeroAt, map_mul, hx.ev_nonmatching hm]
  have h0 : ZeroAt S v j (Z * rename x (0 - So)) := by
    rw [map_sub, map_zero, mul_sub, mul_zero]
    exact (ZeroAt.cube (by simp) : ZeroAt S v j (0 : Poly p σ)).sub hS
  unfold ZeroAt at h0 ⊢
  rwa [key]

/-- **The C half of H6, in kill form.** -/
theorem c_half_K (hx : EdgeMap S x) {Es P B C : Finset (E m n)} {k D e r j : ℕ}
    {acc : Poly p (E m n)} {z : Poly p σ}
    (ha : Above P acc) (hzw : Within (P ∪ B) acc) (hC : C ⊆ B)
    (hoff : ∀ c ∈ C, SmallOff c k acc)
    (hK : KillF S x v Es (allSupports k P B) D e)
    (hd : (acc * diffY C).totalDegree ≤ D) (hz : z.totalDegree ≤ r) (fit : 2 * D + e + r ≤ j) :
    ZeroAt S v j (rename x (mon (K := ZMod p) Es) * z * rename x (acc * diffY C)) := by
  refine zeroAt_of_killF (k := k) hx hd (fun M hM hk => ?_) (above_mul_right ha _)
    (within_mul_right hzw (within_diffY (hC.trans subset_union_right))) hK hz fit
  rw [table_mul]
  by_cases hmc : ∃ c ∈ C, c ∈ M
  · obtain ⟨c, hc, hcM⟩ := hmc
    rw [hoff c hc M hM hk hcM, zero_mul]
  · simp only [not_exists, not_and] at hmc
    rw [table_diffY, prod_congr rfl fun c hc => by rw [if_neg (hmc c hc), sub_zero],
      prod_const_one, sub_self, mul_zero]

/-! ### The tree consumers in kill form -/

/-- **`tot` in kill form.** -/
theorem root_tot_K (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0)
    (Eset U : Finset (E m n)) (k : ℕ) (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (z : Poly p σ) {r e H j : ℕ} (hz : z.totalDegree ≤ r) (hEe : Eset.card ≤ e)
    (hbh0 : TTree.bh (root Eset U k family query sat) ≤ H)
    (hbh : TTree.AtCuts (TTree.mcut k) (fun _ t' => TTree.bh t' ≤ H) (1 : Poly p (E m n))
      (root Eset U k family query sat))
    (fit : 2 * (k + H) + e + r ≤ j)
    (hK : KillF S x v Eset (globalFamily Eset U k family query sat) (k + H) e) :
    ZeroAt S v j (rename x (mon Eset) * z *
      (1 - rename x (TTree.lsum (TTree.mcut k) 1 (root Eset U k family query sat)))) := by
  have hz0 : (rename x (mon (K := ZMod p) Eset) * z).totalDegree ≤ Eset.card + r :=
    (totalDegree_mul _ _).trans (Nat.add_le_add ((totalDegree_rename_le _ _).trans
      (mon_degree _)) hz)
  have hdeg : TTree.AtCuts (TTree.mcut k) (fun acc _ => acc.totalDegree ≤ k + H)
      (1 : Poly p (E m n)) (root Eset U k family query sat) :=
    TTree.cut_degree (TTree.mcut k) (fun P => (trunc_degree _ k).trans (Nat.sub_le _ _)) _
      (by rw [totalDegree_one]; omega) hbh
  have hall := TTree.AtCuts.and (TTree.mcut k) _
    (TTree.AtCuts.and (TTree.mcut k) _ hdeg hbh) (Leaves.root_cuts_family Eset U k family query sat)
  have hcuts : TTree.AtCuts (TTree.mcut k) (fun acc t' => Eset.card + r + k + TTree.bh t' ≤ j ∧
      ZeroAt S v j (rename x (mon Eset) * z * rename x (TTree.mcut k acc - acc)))
      (1 : Poly p (E m n)) (root Eset U k family query sat) := by
    refine TTree.AtCuts.mono' (TTree.mcut k) ?_ _ hall
    rintro acc t' ⟨⟨hd, hb⟩, P, B, ha, hw, hs⟩
    exact ⟨by omega, mcut_killF hx ha hw (hK.mono hs le_rfl) hd hz (by omega)⟩
  have hz' : (rename x (mon (K := ZMod p) Eset) * z * rename x (1 : Poly p (E m n))).totalDegree ≤
      Eset.card + r := by
    rw [map_one, mul_one]; exact hz0
  have hid := TTree.trunc_identity_at (TTree.mcut k) Bd hv (rename x (mon Eset)) z hz0
    (fun P => TTree.mcut_degree k P) _
    (root_validAt hx Eset U k family query sat) hz' (by omega) hcuts
  have h0 := (ZeroAt.cube (by simp) : ZeroAt S v j (0 : Poly p σ)).sub hid
  convert h0 using 1
  rw [map_one]; ring

/-- **`other_zero` in kill form.** -/
theorem other_zero_K (hx : EdgeMap S x) (Eset U : Finset (E m n)) (k : ℕ)
    (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (z : Poly p σ) {r e a : ℕ} (hz : z.totalDegree ≤ r) (fit : 2 * k + e + r ≤ a)
    (hK : KillF S x v Eset (globalFamily Eset U k family query sat) k e) :
    AtLeaves (TTree.mcut k) (fun (l : Label m n) (P : Poly p (E m n)) =>
      isOther (p := p) family.length l = 0 ∨
        ZeroAt S v a (rename x (mon (K := ZMod p) Eset) * z * rename x P))
      1 (root Eset U k family query sat) := by
  have hL := root_labels (p := p) Eset U k family query sat
  have hI := root_inv2 (p := p) Eset U k family query sat
  have hX : AtLeaves (TTree.mcut k) (fun (l : Label m n) (_ : Poly p (E m n)) =>
      l.1 ≠ .exhausted) (1 : Poly p (E m n)) (root Eset U k family query sat) :=
    AtLeaves.mono _ (fun _ _ h => h.1) _ _
      (atLeaves_of_leaves _ _ (root_leaves Eset U k family query sat))
  have h1 := AtLeaves.imp3 (Q4 := fun (l : Label m n) P => LabelOK Eset U family l ∧
      Inv2 k l P ∧ l.1 ≠ .exhausted) (fun _ _ a b c => ⟨a, b, c⟩) _ _ hL hI hX
  refine AtLeaves.imp3 (fun l P h1 h2 h3 => ?_) _ _ h1
    (root_leaves_family (p := p) Eset U k family query sat) (root_deg k Eset U family query sat)
  obtain ⟨hlab, hinv, hne⟩ := h1
  obtain ⟨o, st⟩ := l
  cases o with
  | success i =>
    left
    by_cases hi : family.length ≤ i
    · obtain ⟨J', hJ', -⟩ := hlab.1 i rfl
      rw [List.getElem?_eq_none hi] at hJ'
      exact absurd hJ' (by simp)
    · simp [isOther, otherW, hi]
  | failure => left; simp [isOther, otherW]
  | cutoff =>
    right
    rw [hinv.2 rfl, map_zero, mul_zero]
    simp [Graded.ZeroAt]
  | exhausted => exact absurd rfl hne
  | discarded =>
    right
    obtain ⟨e', heP, heB⟩ := hlab.2.2 rfl
    exact zeroAt_of_killF (k := k) hx h3 (fun M hM hk => by
      by_cases heM : e' ∈ M
      · exact hinv.1.2.2 e' heB M hM hk heM
      · exact hinv.1.1 M hM fun h => heM (h heP))
      hinv.1.1 hinv.1.2.1 (hK.mono h2 le_rfl) hz fit

/-- **Step 1 of the tree union identity, in kill form.** -/
theorem root_split_any_K (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0)
    (Eset U : Finset (E m n)) (k : ℕ) (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {e H a : ℕ} (hEe : Eset.card ≤ e)
    (hbh0 : TTree.bh (root Eset U k family query sat) ≤ H)
    (hbh : TTree.AtCuts (TTree.mcut k) (fun _ t' => TTree.bh t' ≤ H) (1 : Poly p (E m n))
      (root Eset U k family query sat))
    (fit : 2 * (k + H) + e ≤ a)
    (hK : KillF S x v Eset (globalFamily Eset U k family query sat) (k + H) e) :
    ZeroAt S v a (rename x (mon Eset) *
      (1 - rename x (wlsum (TTree.mcut k) (anySucc (p := p)) 1 (root Eset U k family query sat))
        - rename x (wlsum (TTree.mcut k) (isFailure (p := p)) 1
          (root Eset U k family query sat)))) := by
  have ht := root_tot_K hx Bd hv Eset U k family query sat 1 (r := 0) (by simp) hEe hbh0 hbh
    (by omega) hK
  have ho := wlsum_zeroAt (f := rename x (mon (K := ZMod p) Eset) * 1) (TTree.mcut k) x
    restW (root Eset U k family query sat) 1
    (AtLeaves.mono _ (fun l _ h => h.imp_left fun h0 => by
      obtain ⟨o, st⟩ := l
      cases o with
      | success i => rfl
      | failure => rfl
      | _ => simp [isOther, otherW] at h0) _ _
      (other_zero_K (r := 0) (a := a) hx Eset U k family query sat 1 (by simp) (by omega)
        (hK.mono subset_rfl (by omega))))
  have hp := partition_any (p := p) (TTree.mcut k) (root Eset U k family query sat) 1
  rw [← hp] at ht
  convert ht.add ho using 1
  simp only [map_add, mul_one]
  ring

/-- **The winner's leaf fact, in kill form.** -/
theorem winner_succ_K (hx : EdgeMap S x) (Eset U : Finset (E m n)) (k : ℕ)
    (family : List (Term m n)) (j : ℕ) (J : Term m n) (hJ : family[j]? = some J)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {D e a : ℕ} (fit : 2 * D + e ≤ a)
    (hF : AtLeaves (TTree.mcut k) (fun (l : Label m n) _ => l.1 = .success j →
      KillF S x v Eset (allSupports k l.2.P l.2.B) D e)
      (1 : Poly p (E m n)) (root Eset U k family query sat))
    (hd : AtLeaves (TTree.mcut k) (fun (l : Label m n) (P : Poly p (E m n)) => l.1 = .success j →
      (P * diffY J.C).totalDegree ≤ D) (1 : Poly p (E m n)) (root Eset U k family query sat)) :
    AtLeaves (TTree.mcut k) (fun l P => isSuccess (p := p) j l = 0 ∨
      ZeroAt S v a (rename x (mon Eset) * (1 - C (enU U J) * rename x (unhit J.C)) *
        rename x P)) 1 (root Eset U k family query sat) := by
  have hL := root_labels (p := p) Eset U k family query sat
  have hI := root_inv2 (p := p) Eset U k family query sat
  have h12 := AtLeaves.imp3 (Q4 := fun (l : Label m n) P => LabelOK Eset U family l ∧
      Inv2 k l P ∧ (l.1 = .success j → KillF S x v Eset (allSupports k l.2.P l.2.B) D e))
    (fun _ _ h1 h2 h3 => ⟨h1, h2, h3⟩) _ _ hL hI hF
  refine AtLeaves.imp3 (Q1 := fun (l : Label m n) P => LabelOK Eset U family l ∧
      Inv2 k l P ∧ (l.1 = .success j → KillF S x v Eset (allSupports k l.2.P l.2.B) D e))
      (Q2 := fun (l : Label m n) P =>
      l.1 = .success j → (P * diffY J.C).totalDegree ≤ D) (Q3 := fun _ _ => True)
    (fun l P h1 h2 _ => ?_) _ _ h12 hd (AtLeaves.mono _ (fun _ _ _ => trivial) _ _ hL)
  obtain ⟨o, st⟩ := l
  by_cases hs : o = .success j
  · subst hs
    right
    obtain ⟨hlab, hinv, htail⟩ := h1
    obtain ⟨J', hJ', hdec, hcov, -⟩ := hlab.1 j rfl
    rw [hJ, Option.some.injEq] at hJ'
    subst hJ'
    have hen := enU_of_decided (p := p) hdec
    have hCB : J.C ⊆ st.B := by
      intro c hc
      rcases mem_union.1 (hcov c hc) with h | h
      · exact absurd h (Finset.disjoint_left.1 hdec.1.2.2 hc)
      · exact h
    have key := c_half_K (k := k) (z := (1 : Poly p σ)) (r := 0) hx hinv.1.1 hinv.1.2.1 hCB
      (fun c hc => hinv.1.2.2 c (hCB hc)) (htail rfl) (h2 rfl) (by simp) (by omega)
    rw [hen, map_one, one_mul]
    convert key using 1
    simp only [diffY, unhit, map_mul, map_sub, map_one]
    ring
  · left
    cases o with
    | success i =>
      simp only [isSuccess, succW]
      split_ifs with h
      · exact absurd (by rw [h]) hs
      · rfl
    | _ => simp [isSuccess, succW]

/-- `winner_succ_K` with the degree hypothesis discharged (`D = k + |C|`). -/
theorem winner_succ_k_K (hx : EdgeMap S x) (Eset U : Finset (E m n)) (k : ℕ)
    (family : List (Term m n)) (j : ℕ) (J : Term m n) (hJ : family[j]? = some J)
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    {e a : ℕ} (fit : 2 * (k + J.C.card) + e ≤ a)
    (hF : AtLeaves (TTree.mcut k) (fun (l : Label m n) _ => l.1 = .success j →
      KillF S x v Eset (allSupports k l.2.P l.2.B) (k + J.C.card) e)
      (1 : Poly p (E m n)) (root Eset U k family query sat)) :
    AtLeaves (TTree.mcut k) (fun l P => isSuccess (p := p) j l = 0 ∨
      ZeroAt S v a (rename x (mon Eset) * (1 - C (enU U J) * rename x (unhit J.C)) *
        rename x P)) 1 (root Eset U k family query sat) :=
  winner_succ_K hx Eset U k family j J hJ query sat fit hF
    (AtLeaves.mono _ (fun _ _ h _ => (totalDegree_mul _ _).trans
      (Nat.add_le_add h (diffY_degree _))) _ _ (root_deg k Eset U family query sat))

end TheoremP.Mobius.Leaves
