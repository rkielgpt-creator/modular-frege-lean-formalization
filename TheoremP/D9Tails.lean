module

public import TheoremP.D9Valid

@[expose] public section

/-!
# H2 and H4 of the stage tree, from tails on the support family (port item 2)

Hypotheses H2 (per-cut `Tails`) and H4 (discarded leaves `≡ 0`) of `STATUS-LEAN.md` reduce
to two support facts about a path value `acc`, read as a function on matchings:

* `Above P acc` (`D9Valid`): it vanishes off matchings containing `P`;
* `Within Z acc` (here): it depends only on `M ∩ Z`, where `Z = P ∪ B` holds the edges
  the path has multiplied in (`X_e` for `P`, `1 − X_b` for `B`).

Both survive `X_e ·`, `(1 − X_e) ·` and the cut `mcut k` (`within_*`).  Together they put
every nonzero Möbius weight of size `≥ k` on a matching `P ∪ B′` with `B′` compatible with
`P` (`mem_allSupports`), so `Tails` at the cut follows from `X_T ≡ 0` at level `2|T|` on
`allSupports k P B` (`tails_of_supports`), which is part of `pathFamily`.  This is H2; H4
is the same statement at a discarded leaf's own state.

What stays open: that the tree's `acc` at each cut snapshot satisfies `Above P`/`Within
(P ∪ B)` for that snapshot's `(P, B)` (an induction over `tree`, using the lemmas here),
and the tails on `pathFamily` themselves, which come from the count (`decoder_skeleton`).

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset MvPolynomial Matching Classical ModFrege Graded Module TTree
set_option linter.unusedSectionVars false
variable {m n p : ℕ} [Fact p.Prime] {σ : Type}
  {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ}

/-- `acc` depends only on the edges of `Z`. -/
def Within (Z : Finset (E m n)) (acc : Poly p (E m n)) : Prop :=
  ∀ M i, i ∉ Z → table acc (insert i M) = table acc M

lemma within_one (Z : Finset (E m n)) : Within Z (1 : Poly p (E m n)) := by
  intro M i _; simp [table]

lemma within_mono {Z Z' : Finset (E m n)} {acc : Poly p (E m n)} (h : Within Z acc)
    (hZ : Z ⊆ Z') : Within Z' acc :=
  fun M i hi => h M i fun h' => hi (hZ h')

lemma within_mul_X {Z : Finset (E m n)} {acc : Poly p (E m n)} (h : Within Z acc)
    (e : E m n) : Within (insert e Z) (X e * acc) := by
  intro M i hi
  have hie : i ≠ e := fun h' => hi (h' ▸ mem_insert_self _ _)
  have hiZ : i ∉ Z := fun h' => hi (mem_insert_of_mem h')
  have hm : e ∈ insert i M ↔ e ∈ M := by rw [mem_insert, or_iff_right (Ne.symm hie)]
  rw [table, table, map_mul, map_mul, eval_X, eval_X, ← table, ← table, h M i hiZ, point,
    point]
  simp only [hm]

lemma within_mul_sub {Z : Finset (E m n)} {acc : Poly p (E m n)} (h : Within Z acc)
    (e : E m n) : Within (insert e Z) ((1 - X e) * acc) := by
  intro M i hi
  have hie : i ≠ e := fun h' => hi (h' ▸ mem_insert_self _ _)
  have hiZ : i ∉ Z := fun h' => hi (mem_insert_of_mem h')
  have hm : e ∈ insert i M ↔ e ∈ M := by rw [mem_insert, or_iff_right (Ne.symm hie)]
  rw [table, table, map_mul, map_mul, map_sub, map_sub, eval_X, eval_X, map_one, map_one,
    ← table, ← table, h M i hiZ, point, point]
  simp only [hm]

/-- A nonzero weight lives inside `Z`. -/
lemma subset_of_within {Z : Finset (E m n)} {acc : Poly p (E m n)} (h : Within Z acc)
    {U : Finset (E m n)} (hw : wt (table acc) U ≠ 0) : U ⊆ Z := by
  intro i hiU
  by_contra hiZ
  exact hw (wt_missing hiU fun V => h V i hiZ)

lemma within_mcut {Z : Finset (E m n)} {acc : Poly p (E m n)} (h : Within Z acc) (k : ℕ) :
    Within Z (mcut k acc) := by
  intro M i hi
  rw [mcut, table, table, trunc, map_sum, map_sum]
  refine sum_congr rfl fun T _ => ?_
  simp only [map_mul, eval_C, eval_mon]
  by_cases hw : wt (table acc) T = 0
  · rw [hw, zero_mul, zero_mul]
  have hT := subset_of_within h hw
  have : T ⊆ insert i M ↔ T ⊆ M := by
    constructor
    · intro hs j hj
      rcases mem_insert.mp (hs hj) with rfl | hj'
      · exact absurd (hT hj) hi
      · exact hj'
    · exact fun hs => hs.trans (subset_insert _ _)
  simp only [this]

/-- **Support of a cut's weights**: with `Above P` and `Within (P ∪ B)`, every matching
of size `≥ k` with nonzero weight is in `allSupports k P B`. -/
lemma mem_allSupports {k : ℕ} {P B : Finset (E m n)} {acc : Poly p (E m n)}
    (ha : Above P acc) (hz : Within (P ∪ B) acc) {U : Finset (E m n)} (hU : IsMatching U)
    (hk : k ≤ U.card) (hw : wt (table acc) U ≠ 0) : U ∈ allSupports k P B := by
  have hUZ := subset_of_within hz hw
  obtain ⟨V, hVU, hV⟩ := wt_witness hw
  have hPU : P ⊆ U := by
    by_contra hn
    exact hV (ha V (hU.mono hVU) fun hP => hn (hP.trans hVU))
  rw [allSupports, mem_filter, mem_image]
  refine ⟨⟨U \ P, mem_powerset.mpr fun b hb => ?_, union_sdiff_of_subset hPU⟩, hU, hk⟩
  obtain ⟨hbU, hbP⟩ := mem_sdiff.mp hb
  refine mem_filter.mpr ⟨(mem_union.mp (hUZ hbU)).resolve_left hbP, ?_⟩
  rintro ⟨f, hf, hne, w, hbw, hfw⟩
  exact not_matching_of_at hbU (hPU hf) hbw hfw (Ne.symm hne) hU

/-- **H2 at one cut** (and **H4** at a discarded leaf's state): `Tails` from `X_T ≡ 0` at
level `2|T|` on `allSupports k P B`. -/
theorem tails_of_supports {v : Alg (ZMod p) m n} {k D : ℕ} {P B : Finset (E m n)}
    {acc : Poly p (E m n)} (ha : Above P acc) (hz : Within (P ∪ B) acc)
    (hF : ∀ T ∈ allSupports k P B, ZeroAt S v (2*T.card) (rename x (mon T))) :
    Tails S x v k D (table acc) :=
  fun U hU hk _ hw => hF U (mem_allSupports ha hz hU hk hw)

/-- The same from the whole path family, given the snapshot's family is part of it. -/
theorem tails_of_family {v : Alg (ZMod p) m n} {k D : ℕ} {P B : Finset (E m n)}
    {acc : Poly p (E m n)} {F : Finset (Finset (E m n))} (ha : Above P acc)
    (hz : Within (P ∪ B) acc) (hsub : allSupports k P B ⊆ F)
    (hF : ∀ T ∈ F, ZeroAt S v (2*T.card) (rename x (mon T))) :
    Tails S x v k D (table acc) :=
  tails_of_supports ha hz fun T hT => hF T (hsub hT)

/-- A leaf's own snapshot family is part of `pathFamily`. -/
lemma allSupports_sub_pathFamily (k : ℕ) (st : State m n) :
    allSupports k st.P st.B ⊆ pathFamily k st :=
  subset_union_left

/-! ### The C half of H6 (success leaves)

At a success leaf the diffuse factor `Y = 1 − ∏_{c∈C}(1 − X_c)` is not absorbed exactly,
because the cut does not keep "vanishes on matchings meeting `B`".  It does keep it on
**small** matchings (`|M| < k`): `mcut k` does not change the table there (`table_mcut_small`).
So `SmallOff c k acc` is an exact invariant of the path, and the large matchings are paid
by the tails on `allSupports` (`c_half`). -/

/-- `acc` vanishes on matchings of size `< k` containing `c`. -/
def SmallOff (c : E m n) (k : ℕ) (acc : Poly p (E m n)) : Prop :=
  ∀ M, IsMatching M → M.card < k → c ∈ M → table acc M = 0

lemma table_mul (f g : Poly p (E m n)) (M : Finset (E m n)) :
    table (f * g) M = table f M * table g M := by
  rw [table, table, table, map_mul]

lemma smallOff_sub (c : E m n) (k : ℕ) (acc : Poly p (E m n)) :
    SmallOff c k ((1 - X c) * acc) := by
  intro M _ _ hc
  rw [table_mul, table, map_sub, map_one, eval_X, point, if_pos hc, sub_self, zero_mul]

lemma smallOff_mul {c : E m n} {k : ℕ} {acc : Poly p (E m n)} (h : SmallOff c k acc)
    (g : Poly p (E m n)) : SmallOff c k (g * acc) := by
  intro M hM hk hc
  rw [table_mul, h M hM hk hc, mul_zero]

/-- The cut does not change the table on matchings of size `< k`. -/
lemma table_mcut_small {k : ℕ} (acc : Poly p (E m n)) {M : Finset (E m n)}
    (hM : IsMatching M) (hk : M.card < k) : table (mcut k acc) M = table acc M := by
  rw [mcut, table, trunc, map_sum, ← sum_wt (table acc) M]
  simp only [map_mul, eval_C, eval_mon, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  refine sum_congr (ext fun T => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_univ, true_and, mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨⟨hM.mono h, (card_le_card h).trans_lt hk⟩, h⟩⟩

lemma smallOff_mcut {c : E m n} {k : ℕ} {acc : Poly p (E m n)} (h : SmallOff c k acc) :
    SmallOff c k (mcut k acc) := by
  intro M hM hk hc
  rw [table_mcut_small acc hM hk, h M hM hk hc]

lemma above_mul_right {P : Finset (E m n)} {acc : Poly p (E m n)} (h : Above P acc)
    (g : Poly p (E m n)) : Above P (acc * g) := by
  intro M hM hn
  rw [table_mul, h M hM hn, zero_mul]

/-- The diffuse factor's complement. -/
def diffY (C : Finset (E m n)) : Poly p (E m n) := 1 - ∏ c ∈ C, (1 - X c)

lemma table_diffY (C M : Finset (E m n)) :
    table (diffY (p := p) C) M = 1 - ∏ c ∈ C, (1 - if c ∈ M then 1 else 0) := by
  rw [diffY, table, map_sub, map_one, map_prod]
  simp only [map_sub, map_one, eval_X, point]

lemma within_diffY {Z C : Finset (E m n)} (hC : C ⊆ Z) : Within Z (diffY (p := p) C) := by
  intro M i hi
  rw [table_diffY, table_diffY]
  congr 1
  refine prod_congr rfl fun c hc => ?_
  have : c ≠ i := fun h => hi (h ▸ hC hc)
  have hm : c ∈ insert i M ↔ c ∈ M := by rw [mem_insert, or_iff_right this]
  simp only [hm]

lemma within_mul_right {Z : Finset (E m n)} {f g : Poly p (E m n)} (hf : Within Z f)
    (hg : Within Z g) : Within Z (f * g) := by
  intro M i hi
  rw [table_mul, table_mul, hf M i hi, hg M i hi]

/-- `ZeroAt` from `Tails` for a value that vanishes on every matching of size `< k`. -/
theorem zeroAt_of_tails (hx : EdgeMap S x) {v : Alg (ZMod p) m n} {k D r₀ j : ℕ}
    {f : Poly p (E m n)} {z : Poly p σ} (hd : f.totalDegree ≤ D)
    (hs : ∀ M, IsMatching M → M.card < k → table f M = 0)
    (ht : Tails S x v k D (table f)) (hz : z.totalDegree ≤ r₀) (fit : 2*D + r₀ ≤ j) :
    ZeroAt S v j (z * rename x f) := by
  suffices hr : ZeroAt S v j (z * rename x (rebuild (table f))) by
    rwa [ZeroAt, map_mul, ev_rebuild S x f, ← map_mul]
  rw [rebuild, map_sum, Finset.mul_sum]
  refine ZeroAt.sum fun T _ => ?_
  by_cases hm : IsMatching T
  · by_cases hw : wt (table f) T = 0
    · simp [hw, ZeroAt]
    have hD : T.card ≤ D := by
      by_contra h; exact hw (wt_degree (by omega))
    have hk : k ≤ T.card := by
      by_contra h
      obtain ⟨V, hV, hne⟩ := wt_witness hw
      exact hne (hs V (hm.mono hV) ((card_le_card hV).trans_lt (by omega)))
    have h1 := (ht T hm hk hD hw).left (y := z * C (wt (table f) T))
      ((totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega))
      (show 2 * T.card + r₀ ≤ j by omega)
    rw [map_mul, rename_C]
    convert h1 using 1
    ring
  · simp [ZeroAt, map_mul, hx.ev_nonmatching hm]

/-- **The C half of H6.**  At a leaf whose value `acc` is above `P`, within `P ∪ B`, and
small-off every `c ∈ C ⊆ B`, the diffuse complement `acc · (1 − ∏_{c∈C}(1 − X_c))` is
`≡ 0` at level `2D + r₀`, given `X_T ≡ 0` at level `2|T|` on `allSupports k P B`. -/
theorem c_half (hx : EdgeMap S x) {v : Alg (ZMod p) m n} {k D r₀ j : ℕ}
    {P B C : Finset (E m n)} {acc : Poly p (E m n)} {z : Poly p σ}
    (ha : Above P acc) (hzw : Within (P ∪ B) acc) (hC : C ⊆ B)
    (hoff : ∀ c ∈ C, SmallOff c k acc)
    (hF : ∀ T ∈ allSupports k P B, ZeroAt S v (2*T.card) (rename x (mon T)))
    (hd : (acc * diffY C).totalDegree ≤ D) (hz : z.totalDegree ≤ r₀) (fit : 2*D + r₀ ≤ j) :
    ZeroAt S v j (z * rename x (acc * diffY C)) := by
  refine zeroAt_of_tails (k := k) hx hd (fun M hM hk => ?_) ?_ hz fit
  · rw [table_mul]
    by_cases hmc : ∃ c ∈ C, c ∈ M
    · obtain ⟨c, hc, hcM⟩ := hmc
      rw [hoff c hc M hM hk hcM, zero_mul]
    · simp only [not_exists, not_and] at hmc
      rw [table_diffY, prod_congr rfl fun c hc => by rw [if_neg (hmc c hc), sub_zero],
        prod_const_one, sub_self, mul_zero]
  · exact tails_of_supports (above_mul_right ha _)
      (within_mul_right hzw (within_diffY (hC.trans subset_union_right))) hF

end TheoremP.Mobius.Stage
