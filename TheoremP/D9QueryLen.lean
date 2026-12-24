module

public import TheoremP.D9GoodSample
public import TheoremP.D9Policy
public import TheoremP.D9Stage

@[expose] public section

/-!
# `hqueryL`: the class query has at most `100 t ≤ 2k` vertices on the sampling good event

Prior art checked (23 Dec, 00:10 UTC): `hqueryL : ∀ ρ st J, (query ρ st J).length ≤ 2k` is a
named hypothesis of `D9H2TopLit`, `d9_main` and `D9Net`; no proof on main.
`D9Classes.classQuery` (D9Policy, thread "Finish the formal stronger-exponent theorem") is the
class-query policy: the free vertices of the term in selected classes.  The first sampling
property is the first disjunct of `SampleBad` (rows) and of `ColBad` (columns) in `SBad`
(D9GoodSample).  No other seat's file is edited.

The text: MixedSwitching (MS) at 31605cfd.
* l. 21 (first sampling property): "For each `G`, at most `100t` vertices in all classes
  combined remain free" (threshold `50t` on each side).
* l. 19: the classes go down to `δ_min M > εM/(2t)`, so every class vertex is heavy at
  `θ = εM/(2t)` (`θ = m/(2^51 t)` in `SBad`, `ε = 2^−50`).
* l. 75 (Tree, step 2): the class query queries the selected free vertices; "The block size is
  at most `100t`."  With `k = 2^20 t`, `100t ≤ 2k`.

* `classQuery_length_le`: the class query is no longer than any set containing its class
  vertices.
* `goodΩ_heavy`: on `goodΩ (SBad …)`, each original term has `< 50t` heavy free rows and `< 50t`
  heavy free columns.
* `query_le_good`: on `goodΩ`, if the class vertices of the restricted term `J` lie over heavy
  vertices of one original term `Jt i`, the class query has length `< 100 t`, so `≤ 2k`.
* `queryG`, `hqueryL_gated`: the policy gated to `goodΩ` (empty off it; only `ρ ∈ Ω` is ever
  used) satisfies `hqueryL` for **every** `ρ`, in `d9_main`'s form.

The class link `hcls` (a class vertex of the restricted term lies over a heavy vertex of its
original term, MS l. 19) is data of the term's class map, a hypothesis here.

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
23 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching TheoremP.Light TheoremP.Light.Classes Switch.DNF TheoremP.D9Classes

variable {m n b : ℕ}

/-- The class query is no longer than any set holding its class vertices. -/
theorem classQuery_length_le {V S T : Type} [Fintype V] (free : S → V → Prop)
    (cls : T → V → Option ℕ) (pop : T → ℕ → ℝ) (c C t : ℝ) (st : S) (J : T) (R : Finset V)
    (hR : ∀ w, (∃ i, cls J w = some i) → w ∈ R) :
    (classQuery free cls pop c C t st J).length ≤ R.card := by
  unfold classQuery
  rw [length_toList]
  refine card_le_card fun w hw => hR w ?_
  obtain ⟨i, h1, -⟩ := (mem_filter.1 hw).2.2
  exact ⟨i, h1⟩

/-- **The first sampling property on `goodΩ`** (MS l. 21). -/
theorem goodΩ_heavy {hnm : n ≤ m} {ιs : Type} {Is : Finset ιs}
    {Jt Lt : ιs → Finset (Fin (m+b) × Fin m)} {𝒰 : Finset (Finset (Fin (m+b) × Fin m))} {t : ℕ}
    {ρ : Restriction (m+b) m (n+b) n} (hρ : ρ ∈ goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 t)) :
    ∀ i ∈ Is,
      ((freeR ρ.fixed ∩ heavy (Jt i) univ univ ((m:ℝ)/(2^51*t))).card : ℝ) < 50*t ∧
      ((freeC ρ.fixed ∩ heavyCol (Jt i) univ univ ((m:ℝ)/(2^51*t))).card : ℝ) < 50*t := by
  have hb := (mem_goodΩ hρ).2
  simp only [SBad, SampleBad, ColBad, not_or, not_exists, not_and, not_le, pairOf] at hb
  exact fun i hi => ⟨hb.1.1 i hi, hb.2.1 i hi⟩

/-- **`hqueryL` on `goodΩ`** (MS l. 21, 75). -/
theorem query_le_good {hnm : n ≤ m} {ιs : Type} {Is : Finset ιs}
    {Jt Lt : ιs → Finset (Fin (m+b) × Fin m)} {𝒰 : Finset (Finset (Fin (m+b) × Fin m))} {t k : ℕ}
    (hk : k = 2^20 * t)
    {ρ : Restriction (m+b) m (n+b) n} (hρ : ρ ∈ goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 t))
    {S T : Type} (free : S → Vtx (n+b) n → Prop) (cls : T → Vtx (n+b) n → Option ℕ)
    (pop : T → ℕ → ℝ) (c C tR : ℝ) (st : S) (J : T) (i : ιs) (hi : i ∈ Is)
    (hrow : ∀ x : Fin (n+b), (∃ j, cls J (.inl x) = some j) →
      ρ.row x ∈ heavy (Jt i) univ univ ((m:ℝ)/(2^51*t)))
    (hcol : ∀ y : Fin n, (∃ j, cls J (.inr y) = some j) →
      ρ.col y ∈ heavyCol (Jt i) univ univ ((m:ℝ)/(2^51*t))) :
    (classQuery free cls pop c C tR st J).length < 100 * t ∧
      (classQuery free cls pop c C tR st J).length ≤ 2 * k := by
  obtain ⟨h1, h2⟩ := goodΩ_heavy hρ i hi
  set HR := freeR ρ.fixed ∩ heavy (Jt i) univ univ ((m:ℝ)/(2^51*t))
  set HC := freeC ρ.fixed ∩ heavyCol (Jt i) univ univ ((m:ℝ)/(2^51*t))
  set R : Finset (Vtx (n+b) n) :=
    (HR.preimage ρ.row ρ.row.injective.injOn).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    (HC.preimage ρ.col ρ.col.injective.injOn).map ⟨Sum.inr, Sum.inr_injective⟩ with hRdef
  have hR : ∀ w, (∃ j, cls J w = some j) → w ∈ R := by
    rintro (x | y) hw
    · refine mem_union_left _ (mem_map.2 ⟨x, mem_preimage.2 (mem_inter.2 ⟨?_, hrow x hw⟩), rfl⟩)
      exact mem_freeR.2 (ρ.row_free x)
    · refine mem_union_right _ (mem_map.2 ⟨y, mem_preimage.2 (mem_inter.2 ⟨?_, hcol y hw⟩), rfl⟩)
      exact mem_freeC.2 (ρ.col_free y)
  have hlen := classQuery_length_le free cls pop c C tR st J R hR
  have hRc : R.card ≤ HR.card + HC.card := by
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [card_map, card_preimage]; exact card_filter_le _ _
    · rw [card_map, card_preimage]; exact card_filter_le _ _
  have h1' : HR.card < 50 * t := by exact_mod_cast h1
  have h2' : HC.card < 50 * t := by exact_mod_cast h2
  constructor
  · omega
  · rw [hk]; omega

/-- **The class query gated to the good event** (empty off it). -/
def queryG {hnm : n ≤ m} (Ω' : Finset (Restriction (m+b) m (n+b) n))
    (q : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n)) :
    Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n) :=
  fun ρ st J => if ρ ∈ Ω' then q ρ st J else []

/-- **`hqueryL` for every `ρ`**, in `d9_main`'s form, for the gated class query. -/
theorem hqueryL_gated {hnm : n ≤ m} {ιs : Type} {Is : Finset ιs}
    {Jt Lt : ιs → Finset (Fin (m+b) × Fin m)} {𝒰 : Finset (Finset (Fin (m+b) × Fin m))} {t k : ℕ}
    (hk : k = 2^20 * t)
    (cls : Restriction (m+b) m (n+b) n → Term (n+b) n → Vtx (n+b) n → Option ℕ)
    (pop : Restriction (m+b) m (n+b) n → Term (n+b) n → ℕ → ℝ) (c C tR : ℝ)
    (src : Restriction (m+b) m (n+b) n → Term (n+b) n → ιs) (hsrc : ∀ ρ J, src ρ J ∈ Is)
    (hrow : ∀ ρ ∈ goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 t), ∀ J (x : Fin (n+b)),
      (∃ j, cls ρ J (.inl x) = some j) →
      ρ.row x ∈ heavy (Jt (src ρ J)) univ univ ((m:ℝ)/(2^51*t)))
    (hcol : ∀ ρ ∈ goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 t), ∀ J (y : Fin n),
      (∃ j, cls ρ J (.inr y) = some j) →
      ρ.col y ∈ heavyCol (Jt (src ρ J)) univ univ ((m:ℝ)/(2^51*t))) :
    ∀ ρ st J, (queryG (hnm := hnm) (goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 t))
      (fun ρ => classQuery (fun (st : State (n+b) n) w => FreeV st.P w) (cls ρ) (pop ρ) c C tR)
      ρ st J).length ≤ 2 * k := by
  intro ρ st J
  unfold queryG
  split_ifs with hρ
  · exact (query_le_good hk hρ _ (cls ρ) (pop ρ) c C tR st J (src ρ J) (hsrc ρ J)
      (hrow ρ hρ J) (hcol ρ hρ J)).2
  · simp

end TheoremP.Mobius.Stage
