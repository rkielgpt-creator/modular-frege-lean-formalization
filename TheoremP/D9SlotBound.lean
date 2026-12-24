module

public import TheoremP.D9GoodSample
public import TheoremP.D9TreeSide
public import TheoremP.D9SaturationDegree

@[expose] public section

/-!
# The fictitious bounds `|Fr ∩ D₁|, |Fr ∩ D₂| < n/4` under the original-degree rule

Prior art checked (23 Dec, 02:05 UTC): the bounds are a hypothesis of `DState.Inv`
(`D9DecoderState`, third Lean seat) and of `s₀_inv` (`D9TreeSide`, the slots
`(opp w, nbr U w, nbr C w)` of the path).  `D9SaturationDegree.unsaturated_low` gives
`|V ∩ nbr G x Y| < n/4` from original degree `< |Y|/8` on `¬ rowBad`; nothing on main carries
it to the restricted board.  `FictState.SatRow` (constant seat) asked for the bounds on the
free board; the referee's flag 2 (`audits/lean-agree-read.md`, addendum, PR 969) retires it.
No other seat's file is edited beyond the retirement note on `SatRow` the lead asked for.

The text (MixedSwitching at 31605cfd, l. 48, 89): "A vertex not passing the test has
exclusion degree below `n/4`.  Free degree in the current `G` is also below `n/4` because
original degree is bounded by `M/100` and the same sampling property applies."

The tree lives on `ρ`'s free board: the slot of a center `w` is `(opp w, nbr U w, nbr C w)`
with `U`, `C` restricted edge sets.  When they are residuals of original sets (`ρ.residual`),
the slot counts are the sampled counts of the original board:

* `freeC_eq_map`: `ρ`'s free columns are `ρ.col` of the restricted ones (rows: `freeR_eq_map`).
* `card_nbr_row`, `card_nbr_col`: `|opp w ∩ nbr (ρ.residual G) w| = |q ∩ nbr_G (ρ.vertex w)|`,
  `q` the free columns (rows) of `ρ.fixed`.
* `row_low`, `col_low`: on `¬ rowBad` (`¬ colBad`), original degree `< |Y|/8` gives fewer than
  `9n/64` sampled neighbours (`unsaturated_low`'s argument, kept sharp).
* **`slot_row`**: on `goodΩ (SBad …)`, for a row center `inl x` and original sets `U, C ∈ 𝒰`
  with original degrees of `ρ.row x` below `m/8` (the saturation test failed on `U`; `C` is
  non-dense, `≤ M/100`), the slot's two bounds hold with `n′ = n`:
  `|opp ∩ D₁|, |opp ∩ D₂| < n/4`.
* **`slot_col`**: the same for a column center `inr y` with degrees below `(m+b)/8`, giving
  `< 9(n+b)/64`, which is `< n/4` when `9b < 7n`.
* `residual_union`: the residual of a union is the union of residuals, so the path's prior
  union `U` (a union of restricted `C`s) is the residual of the original prior union.

Open (lead's call): `s₀_inv` takes one `n′` for every slot, while a column center has
`|opp| = n + b`.  `slot_col` gives `< n/4` under `9b < 7n`; with `b ≤ n` only, the column
slots need `n′` per side.

Rank: closes the `n/4` hypotheses at each emitted slot from the original-degree rule and the
good event; the inputs left are the rule itself (degree `< side/8`, `C` non-dense) and
`U, C ∈ 𝒰`.  It does not by itself move P vs NP.

Written by the thread "Check the research companion against the repo" (thread session,
Opus 5.5), P vs NP team (account 3), 23 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching

variable {m n b : ℕ}

/-- `ρ`'s free columns are the image of `ρ.col`. -/
lemma freeC_eq_map (ρ : Restriction (m+b) m (n+b) n) : freeC ρ.fixed = univ.map ρ.col := by
  ext y
  rw [mem_freeC, mem_map]
  constructor
  · intro h; obtain ⟨c, rfl⟩ := ρ.cols y h; exact ⟨c, mem_univ _, rfl⟩
  · rintro ⟨c, -, rfl⟩; exact ρ.col_free c

/-- `ρ`'s free rows are the image of `ρ.row`. -/
lemma freeR_eq_map (ρ : Restriction (m+b) m (n+b) n) : freeR ρ.fixed = univ.map ρ.row := by
  ext x
  rw [mem_freeR, mem_map]
  constructor
  · intro h; obtain ⟨c, rfl⟩ := ρ.rows x h; exact ⟨c, mem_univ _, rfl⟩
  · rintro ⟨c, -, rfl⟩; exact ρ.row_free c

lemma mem_residual (ρ : Restriction (m+b) m (n+b) n) (G : Finset (E (m+b) m)) (e : E (n+b) n) :
    e ∈ ρ.residual G ↔ (ρ.row e.1, ρ.col e.2) ∈ G := by
  simp [Restriction.residual, Restriction.edge]; rfl

/-- The residual of a union is the union of the residuals. -/
lemma residual_union (ρ : Restriction (m+b) m (n+b) n) (G H : Finset (E (m+b) m)) :
    ρ.residual (G ∪ H) = ρ.residual G ∪ ρ.residual H := by
  ext e; simp [mem_residual]

/-- **The row slot count is the sampled count of the original row.** -/
lemma card_nbr_row (ρ : Restriction (m+b) m (n+b) n) (G : Finset (E (m+b) m)) (x : Fin (n+b)) :
    (opp (.inl x) ∩ nbr (ρ.residual G) (.inl x)).card =
      (freeC ρ.fixed ∩ TheoremP.Light.nbr G (ρ.row x) univ).card := by
  rw [opp_inter_nbr, nbr, card_image_of_injective _ Sum.inr_injective, freeC_eq_map,
    ← card_map ρ.col]
  congr 1
  ext y
  simp only [mem_map, mem_filter, mem_univ, true_and, mem_inter, TheoremP.Light.nbr,
    mem_residual]
  constructor
  · rintro ⟨c, hc, rfl⟩; exact ⟨⟨c, rfl⟩, hc⟩
  · rintro ⟨⟨c, rfl⟩, hc⟩; exact ⟨c, hc, rfl⟩

/-- **The column slot count is the sampled count of the original column.** -/
lemma card_nbr_col (ρ : Restriction (m+b) m (n+b) n) (G : Finset (E (m+b) m)) (y : Fin n) :
    (opp (.inr y) ∩ nbr (ρ.residual G) (.inr y)).card =
      (freeR ρ.fixed ∩ TheoremP.Light.nbc G (ρ.col y) univ).card := by
  rw [opp_inter_nbr, nbr, card_image_of_injective _ Sum.inl_injective, freeR_eq_map,
    ← card_map ρ.row]
  congr 1
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, mem_inter, TheoremP.Light.nbc,
    mem_residual]
  constructor
  · rintro ⟨c, hc, rfl⟩; exact ⟨⟨c, rfl⟩, hc⟩
  · rintro ⟨⟨c, rfl⟩, hc⟩; exact ⟨c, hc, rfl⟩

section Low
variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- On `¬ rowBad`, original degree `< |Y|/8` gives fewer than `9n/64` sampled neighbours. -/
theorem row_low {𝒰 : Finset (Finset (α × β))} {X : Finset α} {Y : Finset β} {k : ℕ}
    {V : Finset β} (hgood : ¬ TheoremP.Light.rowBad 𝒰 X Y k V) {x : α} (hx : x ∈ X)
    {G : Finset (α × β)} (hG : G ∈ 𝒰) (hY : 0 < Y.card)
    (hlow : ((TheoremP.Light.nbr G x Y).card : ℝ) < (Y.card:ℝ)/8) :
    ((V ∩ TheoremP.Light.nbr G x Y).card : ℝ) ≤ 9 * (k:ℝ)/64 := by
  have hc := abs_lt.mp (TheoremP.Light.row_close hgood hx hG)
  have YR : (0:ℝ) < Y.card := by exact_mod_cast hY
  have h1 : ((k:ℝ)/Y.card) * (TheoremP.Light.nbr G x Y).card ≤ (k:ℝ)/8 := by
    have := mul_le_mul_of_nonneg_left hlow.le (show (0:ℝ) ≤ (k:ℝ)/Y.card by positivity)
    have e : ((k:ℝ)/Y.card) * ((Y.card:ℝ)/8) = (k:ℝ)/8 := by field_simp
    linarith
  linarith [hc.2]

/-- On `¬ colBad`, original degree `< |X|/8` gives fewer than `9a/64` sampled neighbours. -/
theorem col_low {𝒰 : Finset (Finset (α × β))} {X : Finset α} {Y : Finset β} {a : ℕ}
    {U : Finset α} (hgood : ¬ TheoremP.Light.colBad 𝒰 X Y a U) {y : β} (hy : y ∈ Y)
    {G : Finset (α × β)} (hG : G ∈ 𝒰) (hX : 0 < X.card)
    (hlow : ((TheoremP.Light.nbc G y X).card : ℝ) < (X.card:ℝ)/8) :
    ((U ∩ TheoremP.Light.nbc G y X).card : ℝ) ≤ 9 * (a:ℝ)/64 := by
  have hc : |((U ∩ TheoremP.Light.nbc G y X).card : ℝ) -
      ((a:ℝ)/X.card) * (TheoremP.Light.nbc G y X).card| < (a:ℝ)/64 := by
    by_contra h
    exact hgood ⟨y, hy, G, hG, not_lt.mp h⟩
  have hc := abs_lt.mp hc
  have XR : (0:ℝ) < X.card := by exact_mod_cast hX
  have h1 : ((a:ℝ)/X.card) * (TheoremP.Light.nbc G y X).card ≤ (a:ℝ)/8 := by
    have := mul_le_mul_of_nonneg_left hlow.le (show (0:ℝ) ≤ (a:ℝ)/X.card by positivity)
    have e : ((a:ℝ)/X.card) * ((X.card:ℝ)/8) = (a:ℝ)/8 := by field_simp
    linarith
  linarith [hc.2]

end Low

/-- The good event gives `¬ rowBad` on the free columns and `¬ colBad` on the free rows. -/
lemma good_not_bad {hnm : n ≤ m} {ιs : Type} {Is : Finset ιs}
    {Jt Lt : ιs → Finset (Fin (m+b) × Fin m)} {𝒰 : Finset (Finset (Fin (m+b) × Fin m))} {t : ℕ}
    {ρ : Restriction (m+b) m (n+b) n} (hρ : ρ ∈ goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 t)) :
    ¬ TheoremP.Light.rowBad 𝒰 univ univ n (freeC ρ.fixed) ∧
      ¬ TheoremP.Light.colBad 𝒰 univ univ (n+b) (freeR ρ.fixed) := by
  have hb := (mem_goodΩ hρ).2
  simp only [SBad, TheoremP.Light.Classes.SampleBad, not_or, pairOf] at hb
  exact ⟨hb.1.2.2.2.2, hb.1.2.2.2.1⟩

/-- **The row slot's two bounds** (`n′ = n`), on the good event, from the original-degree
rule: `ρ.row x` has original degree `< m/8` in the prior union `U` (it failed the saturation
test) and in `C` (non-dense). -/
theorem slot_row {hnm : n ≤ m} {ιs : Type} {Is : Finset ιs}
    {Jt Lt : ιs → Finset (Fin (m+b) × Fin m)} {𝒰 : Finset (Finset (Fin (m+b) × Fin m))} {t : ℕ}
    {ρ : Restriction (m+b) m (n+b) n} (hρ : ρ ∈ goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 t))
    (hn : 0 < n) {U C : Finset (E (m+b) m)} (hU : U ∈ 𝒰) (hC : C ∈ 𝒰) (x : Fin (n+b))
    (hlowU : ((TheoremP.Light.nbr U (ρ.row x) univ).card : ℝ) < (m:ℝ)/8)
    (hlowC : ((TheoremP.Light.nbr C (ρ.row x) univ).card : ℝ) < (m:ℝ)/8) :
    (n:ℝ) ≤ ((opp (m := n+b) (n := n) (.inl x)).card : ℝ) ∧
      ((opp (.inl x) ∩ nbr (ρ.residual U) (.inl x)).card : ℝ) < (n:ℝ)/4 ∧
      ((opp (.inl x) ∩ nbr (ρ.residual C) (.inl x)).card : ℝ) < (n:ℝ)/4 := by
  have hg := (good_not_bad hρ).1
  have hm : 0 < (univ : Finset (Fin m)).card := by
    rw [card_univ, Fintype.card_fin]; omega
  have hY : ((univ : Finset (Fin m)).card : ℝ) = m := by simp
  have nR : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨by rw [opp_card_inl], ?_, ?_⟩
  · rw [card_nbr_row]
    have := row_low hg (mem_univ _) hU hm (by rw [hY]; exact hlowU)
    linarith
  · rw [card_nbr_row]
    have := row_low hg (mem_univ _) hC hm (by rw [hY]; exact hlowC)
    linarith

/-- **The column slot's two bounds**, on the good event: original degrees of `ρ.col y` below
`(m+b)/8` give `< 9(n+b)/64`, hence `< n/4` when `9b < 7n`. -/
theorem slot_col {hnm : n ≤ m} {ιs : Type} {Is : Finset ιs}
    {Jt Lt : ιs → Finset (Fin (m+b) × Fin m)} {𝒰 : Finset (Finset (Fin (m+b) × Fin m))} {t : ℕ}
    {ρ : Restriction (m+b) m (n+b) n} (hρ : ρ ∈ goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 t))
    (hb : 9 * b < 7 * n) {U C : Finset (E (m+b) m)} (hU : U ∈ 𝒰) (hC : C ∈ 𝒰) (y : Fin n)
    (hlowU : ((TheoremP.Light.nbc U (ρ.col y) univ).card : ℝ) < ((m+b:ℕ):ℝ)/8)
    (hlowC : ((TheoremP.Light.nbc C (ρ.col y) univ).card : ℝ) < ((m+b:ℕ):ℝ)/8) :
    (n:ℝ) ≤ ((opp (m := n+b) (n := n) (.inr y)).card : ℝ) ∧
      ((opp (.inr y) ∩ nbr (ρ.residual U) (.inr y)).card : ℝ) < (n:ℝ)/4 ∧
      ((opp (.inr y) ∩ nbr (ρ.residual C) (.inr y)).card : ℝ) < (n:ℝ)/4 := by
  have hg := (good_not_bad hρ).2
  have hX : 0 < (univ : Finset (Fin (m+b))).card := by
    rw [card_univ, Fintype.card_fin]; omega
  have hXR : ((univ : Finset (Fin (m+b))).card : ℝ) = ((m+b:ℕ):ℝ) := by simp
  have hbR : 9 * (b:ℝ) < 7 * n := by exact_mod_cast hb
  have key : 9 * ((n+b:ℕ):ℝ)/64 < (n:ℝ)/4 := by push_cast; linarith
  refine ⟨by rw [opp_card_inr]; push_cast; linarith [(Nat.cast_nonneg b : (0:ℝ) ≤ b)], ?_, ?_⟩
  · rw [card_nbr_col]
    have := col_low hg (mem_univ _) hU hX (by rw [hXR]; exact hlowU)
    linarith
  · rw [card_nbr_col]
    have := col_low hg (mem_univ _) hC hX (by rw [hXR]; exact hlowC)
    linarith

end TheoremP.Mobius.Stage
