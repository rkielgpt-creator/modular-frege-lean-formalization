module

public import TheoremP.D9SatPhi
public import TheoremP.D9PairReplay
public import TheoremP.D9SaturationDegree
public import TheoremP.D9SlotBound
public import TheoremP.D9Net
public import TheoremP.D9Assembly

@[expose] public section

/-!
# The text's saturation rule: original degree in the processed original `C(J)`s

Prior art checked (23 Dec, 01:20 UTC): `D9SatPhi` (this seat) has the free-degree `satDeg`;
`D9PairReplay.SatFactor` (second seat) states the factorization for an abstract `sat`; no file
defines the text's original-degree rule.  The lead re-ruled at 01:15 UTC: MS l. 44–46, l. 108.

A full-board vertex `v` is *saturated* by the processed originals `xs` when its degree in
`⋃ J ∈ xs, J.C` is at least `1/8` of the full opposite side.

* `origDeg`, `SatOrig`, `satFullSet Pimg xs`: the saturated full-board vertices free in `Pimg`.
* `satOrigSet ρ xs P`: the free-board vertices `w` that are `P`-free and have `ρ.vertex w`
  saturated.
* **`mem_satOrigSet`**: `w ∈ satOrigSet ρ xs P ↔ ρ.vertex w ∈ satFullSet (P.map ρ.edge) xs`.
  So the saturated centers are determined by `(P.map ρ.edge, xs)` and the range of `ρ.vertex`,
  and by nothing else.  The toy (`toy-checks/satfactor_orig.log`) finds that the range of
  `ρ.vertex` cannot be dropped: for the image of the free-board list, `SatFactor` as stated
  (no `ρ`) fails whenever a saturated vertex is fixed by one `ρ` and free under another.
* `satFullSet_of_range`: the same as a set identity on images.
* `augFree`, **`augFree_sub`**: the lead's form (MS l. 108). An augmented-free saturated vertex,
  with the augmented matching containing `ρ.fixed` and the image of `P`, is a center of `ρ`.
* `sample_le_satDeg`, **`satDeg_ge_n16`**: `n/16 ≤ satDeg` at a saturated row center from
  `saturated_frees` (sampling property 4), given the links listed there.
* `satAug`, `satAug_first`, `satAug_nil`: the tree's center (first augmented-free saturated
  vertex, originals `xs` passed by the family index); first-ness by definition; empty iff no
  augmented-free saturated vertex.
* `saturated_frees_col`, `sample_le_satDeg_col`, **`satDeg_ge_n16_col`**: the column case.
* `d9k_le_3n64`: `64·d9k ≤ 3·d9n` (`p, d ≥ 2`), so the cut's `|P| ≤ k` gives `|W| ≤ 3n/64`.
* `stageOrig`, **`prefX_eq_residual`**, `prefX_alive`: the exclusion union of a prefix is the
  residual of the original union of its stages, with the originals read by family index.
* **`satDeg_ge_n16_alive`**, `satDeg_ge_n16_alive_col`: `δ = n/16` on `aliveFamily ρ Fb` (so on
  `stageFamL`), with `hX` discharged.
* `delta_A_regime`: `256 ⌊n/4096⌋ ≤ ⌊n/16⌋`.
* `vkey`, `IsFirst`, `isFirst_unique`, `SatFirst`: first-ness. `SatFirst` is a definition (the
  hypothesis to discharge), not a theorem.

Note: `st.processed` holds the *pulled* terms, whose `C` is the residual `C`; original degrees
count edges to fixed vertices too, so they are not a function of `st.processed` and `ρ` unless
the originals `xs` are supplied (as `SatFactor` does, `st.processed = xs.map (Term.pull ρ)`).

Written by Claude (Opus 5.5), project thread, account 1, 23 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Deferred

/-- The union of the `C` sets of a list of terms. -/
def unionC {a c : ℕ} (xs : List (Term a c)) : Finset (E a c) :=
  xs.foldr (fun J U => J.C ∪ U) ∅

/-- Original degree of `v` in the union of the processed `C(J)`s. -/
def origDeg {a c : ℕ} (xs : List (Term a c)) (v : Vtx a c) : ℕ :=
  ((unionC xs).filter (At v)).card

/-- The size of the full opposite side of `v`. -/
def oppSide {a c : ℕ} : Vtx a c → ℕ
  | .inl _ => c
  | .inr _ => a

/-- MS l. 44–46: `v` is saturated when its original degree is `≥ |opposite side| / 8`. -/
def SatOrig {a c : ℕ} (xs : List (Term a c)) (v : Vtx a c) : Prop :=
  oppSide v ≤ 8 * origDeg xs v

/-- The saturated full-board vertices that are free in `Pimg`. -/
def satFullSet {a c : ℕ} (Pimg : Finset (E a c)) (xs : List (Term a c)) : Finset (Vtx a c) :=
  univ.filter fun v => SatOrig xs v ∧ FreeV Pimg v

/-- The free-board saturation centers under `ρ`: `P`-free `w` with `ρ.vertex w` saturated. -/
def satOrigSet {m n b : ℕ} (ρ : Restriction (m+b) m (n+b) n) (xs : List (Term (m+b) m))
    (P : Finset (E (n+b) n)) : Finset (Vtx (n+b) n) :=
  univ.filter fun w => SatOrig xs (ρ.vertex w) ∧ FreeV P w

lemma freeV_map {m n b : ℕ} (ρ : Restriction (m+b) m (n+b) n) (P : Finset (E (n+b) n))
    (w : Vtx (n+b) n) : FreeV (P.map ρ.edge) (ρ.vertex w) ↔ FreeV P w := by
  constructor
  · intro h e he hat
    exact h _ (mem_map_of_mem _ he) ((ρ.incident e w).2 hat)
  · intro h f hf hat
    obtain ⟨e, he, rfl⟩ := mem_map.1 hf
    exact h e he ((ρ.incident e w).1 hat)

/-- **The saturated centers factor through `(P.map ρ.edge, xs)` and the range of `ρ.vertex`.** -/
theorem mem_satOrigSet {m n b : ℕ} (ρ : Restriction (m+b) m (n+b) n) (xs : List (Term (m+b) m))
    (P : Finset (E (n+b) n)) (w : Vtx (n+b) n) :
    w ∈ satOrigSet ρ xs P ↔ ρ.vertex w ∈ satFullSet (P.map ρ.edge) xs := by
  simp only [satOrigSet, satFullSet, mem_filter, mem_univ, true_and, freeV_map]

/-- As images: the image of the centers is the full-board set cut to the range of `ρ.vertex`. -/
theorem satFullSet_of_range {m n b : ℕ} (ρ : Restriction (m+b) m (n+b) n)
    (xs : List (Term (m+b) m)) (P : Finset (E (n+b) n)) :
    (satOrigSet ρ xs P).map ρ.vertex =
      (satFullSet (P.map ρ.edge) xs).filter fun v => ∃ w, ρ.vertex w = v := by
  ext v
  simp only [mem_map, mem_filter]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨(mem_satOrigSet ρ xs P w).1 hw, w, rfl⟩
  · rintro ⟨hv, w, rfl⟩
    exact ⟨w, (mem_satOrigSet ρ xs P w).2 hv, rfl⟩

/-! ## The lead's form (01:18 UTC, MS l. 108): first augmented-free saturated vertex -/

/-- The saturated full-board vertices that the augmented matching `Aug` leaves free. -/
def augFree {a c : ℕ} (Aug : Finset (E a c)) (xs : List (Term a c)) : Finset (Vtx a c) :=
  univ.filter fun v => SatOrig xs v ∧ Free Aug v

/-- **The text's reason**: if the augmented matching contains `ρ.fixed` and the image of `P`, an
augmented-free saturated vertex is a free-board saturation center of `ρ`. -/
theorem augFree_sub {m n b : ℕ} (ρ : Restriction (m+b) m (n+b) n) (xs : List (Term (m+b) m))
    (P : Finset (E (n+b) n)) (Aug : Finset (E (m+b) m))
    (hA : ρ.fixed ∪ P.map ρ.edge ⊆ Aug) {v : Vtx (m+b) m} (hv : v ∈ augFree Aug xs) :
    ∃ w, ρ.vertex w = v ∧ w ∈ satOrigSet ρ xs P := by
  rw [augFree, mem_filter] at hv
  obtain ⟨-, hsat, hfree⟩ := hv
  obtain ⟨w, rfl⟩ := ρ.covers (fun e he => hfree e (hA (mem_union_left _ he)))
  refine ⟨w, rfl, (mem_satOrigSet ρ xs P w).2 ?_⟩
  simp only [satFullSet, mem_filter, mem_univ, true_and]
  exact ⟨hsat, fun e he => hfree e (hA (mem_union_right _ he))⟩

/-- The vertex order: rows by index, then columns. -/
def vkey {a c : ℕ} : Vtx a c → ℕ
  | .inl r => r
  | .inr c' => a + c'

lemma vkey_injective {a c : ℕ} : Function.Injective (vkey : Vtx a c → ℕ) := by
  rintro (r | c₁) (r' | c₂) h <;> simp only [vkey] at h
  · exact congrArg _ (Fin.ext h)
  · exact absurd h (by omega)
  · exact absurd h (by omega)
  · exact congrArg _ (Fin.ext (by omega))

/-- `v` is the first element of `S` in the vertex order. -/
def IsFirst {a c : ℕ} (S : Finset (Vtx a c)) (v : Vtx a c) : Prop :=
  v ∈ S ∧ ∀ u ∈ S, vkey v ≤ vkey u

/-- The first element is unique, so the decoder's choice is determined by `(Aug, xs)`. -/
theorem isFirst_unique {a c : ℕ} {S : Finset (Vtx a c)} {v v' : Vtx a c} (h : IsFirst S v)
    (h' : IsFirst S v') : v = v' :=
  vkey_injective (le_antisymm (h.2 v' h'.1) (h'.2 v h.1))

/-- **`SatFactor` in first-ness form**, stated as the lead asked: the encoder's center, read on
the full board, is the first augmented-free saturated vertex. The toy
(`toy-checks/satfirst.log`) finds that this holds when the encoder chooses from the
augmented-free set, and fails, in 20–45% of inputs, when it chooses from the actual free set. -/
def SatFirst {m n b : ℕ} (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (aug : Restriction (m+b) m (n+b) n → State (n+b) n → Finset (E (m+b) m)) : Prop :=
  ∀ ρ st (xs : List (Term (m+b) m)), st.processed = xs.map (Term.pull ρ) →
    ∀ w ∈ (sat ρ st).head?, IsFirst (augFree (aug ρ st) xs) (ρ.vertex w)

/-! ## Towards `hD` with `δ = n/16`: the sample's free neighbours are free exclusion edges -/

/-- **The bridge to `saturated_frees` (rows).** Suppose the exclusion union of the prefix is the
residual of the original union, which is the "processed = the log's stage terms" link, and
`W` contains the image of every column that `P` covers. Then every column of the sample (the
range of `ρ.col`) outside `W` that is an original neighbour of `ρ.row i` gives a free exclusion
edge at `i`. So `saturated_frees`, with `V = range ρ.col`, gives `n/16 ≤ satDeg`. -/
theorem sample_le_satDeg {m n b : ℕ} (ρ : Restriction (m+b) m (n+b) n) (xs : List (Term (m+b) m))
    (fam : List (Term (n+b) n)) (pre : List (Step (n+b) n)) (i : Fin (n+b))
    (hX : prefX fam pre = ρ.residual (unionC xs)) (hw : FreeV (prefP pre) (Sum.inl i))
    (W : Finset (Fin m)) (hW : ∀ f ∈ prefP pre, ρ.col f.2 ∈ W) :
    (((univ.map ρ.col) \ W) ∩ TheoremP.Light.nbr (unionC xs) (ρ.row i) univ).card ≤
      satDeg fam pre (Sum.inl i) := by
  unfold satDeg
  refine (card_le_card ?_).trans (card_image_le (f := fun e : E (n+b) n => ρ.col e.2))
  intro y hy
  simp only [mem_inter, mem_sdiff, mem_map, mem_univ, true_and, TheoremP.Light.nbr,
    mem_filter] at hy
  obtain ⟨⟨j, rfl⟩, hyW⟩ := hy.1
  refine mem_image.2 ⟨(i, j), ?_, rfl⟩
  rw [mem_filter, hX]
  refine ⟨?_, ⟨hw, fun f hf hat => hyW ?_⟩, rfl⟩
  · simp only [Restriction.residual, mem_preimage]
    exact hy.2
  · have : f.2 = j := hat
    rw [← this]; exact hW f hf
/-- **`δ = n/16` at a saturated row center** (MS l. 48, l. 89), from the fourth sampling property:
the sample is `range ρ.col`, it is not `rowBad` for `𝒰`, the original union is in `𝒰`, the row
passes the text's test, and `P` covers at most `3n/64` columns. The remaining links are the
first-link (`unionC xs ∈ 𝒰`, the constant seat), `hX` ("processed = the log's stage terms"),
and the `3n/64` count on the tree's board. -/
theorem satDeg_ge_n16 {m n b : ℕ} (ρ : Restriction (m+b) m (n+b) n) (xs : List (Term (m+b) m))
    (fam : List (Term (n+b) n)) (pre : List (Step (n+b) n)) (i : Fin (n+b)) (ns : ℕ)
    {𝒰 : Finset (Finset (Fin (m+b) × Fin m))}
    (hgood : ¬ TheoremP.Light.rowBad 𝒰 univ univ ns (univ.map ρ.col)) (hG : unionC xs ∈ 𝒰)
    (hm : 0 < m)
    (hsat : (m:ℝ)/8 ≤ (TheoremP.Light.nbr (unionC xs) (ρ.row i) univ).card)
    (hX : prefX fam pre = ρ.residual (unionC xs)) (hw : FreeV (prefP pre) (Sum.inl i))
    (W : Finset (Fin m)) (hW : ∀ f ∈ prefP pre, ρ.col f.2 ∈ W)
    (hWc : (W.card:ℝ) ≤ 3*(ns:ℝ)/64) :
    (ns:ℝ)/16 ≤ satDeg fam pre (Sum.inl i) := by
  have h := TheoremP.Light.saturated_frees hgood (mem_univ (ρ.row i)) hG
    (by simpa using hm) (by simpa using hsat) W hWc
  have h2 := sample_le_satDeg ρ xs fam pre i hX hw W hW
  exact h.trans (by exact_mod_cast h2)
/-- **`256 A ≤ δ` at the regime** (`A = cn = n/4096`, `δ = n/16`, MS l. 48, l. 87, `c = 2^−12`),
in floor arithmetic, for every `n`. -/
theorem delta_A_regime (n : ℕ) : 256 * (n / 4096) ≤ n / 16 := by omega
/-- **The tree's saturation center** (lead's rulings 1 and 2, 01:29 UTC): the first
augmented-free saturated vertex, pulled back to the free board, or none. The originals `xs` are
an argument, and the caller indexes them by the family `(i, through Lb)`; `State` is untouched. -/
def satAug {m n b : ℕ} (ρ : Restriction (m+b) m (n+b) n) (xs : List (Term (m+b) m))
    (Aug : Finset (E (m+b) m)) : List (Vtx (n+b) n) :=
  if h : ∃ w, IsFirst (augFree Aug xs) (ρ.vertex w) then [h.choose] else []

/-- `satAug` meets first-ness by definition. -/
theorem satAug_first {m n b : ℕ} (ρ : Restriction (m+b) m (n+b) n) (xs : List (Term (m+b) m))
    (Aug : Finset (E (m+b) m)) : ∀ w ∈ (satAug ρ xs Aug).head?,
      IsFirst (augFree Aug xs) (ρ.vertex w) := by
  intro w hw
  unfold satAug at hw
  split_ifs at hw with h
  · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw
    subst hw; exact h.choose_spec
  · simp at hw

/-- If the augmented matching contains `ρ.fixed`, `satAug` is empty exactly when no
augmented-free saturated vertex exists: then no `sat` step happens. -/
theorem satAug_nil {m n b : ℕ} (ρ : Restriction (m+b) m (n+b) n) (xs : List (Term (m+b) m))
    (Aug : Finset (E (m+b) m)) (hA : ρ.fixed ⊆ Aug) :
    satAug ρ xs Aug = [] ↔ augFree Aug xs = ∅ := by
  unfold satAug
  constructor
  · intro h
    split_ifs at h with h1
    by_contra hne
    obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.2 hne
    obtain ⟨v₀, hv₀, hmin⟩ := (augFree Aug xs).exists_min_image vkey ⟨v, hv⟩
    have hfree : Free ρ.fixed v₀ := by
      have := (mem_filter.1 hv₀).2.2
      exact fun e he => this e (hA he)
    obtain ⟨w, rfl⟩ := ρ.covers hfree
    exact h1 ⟨w, hv₀, hmin⟩
  · intro h
    rw [dif_neg]
    rintro ⟨w, hw, -⟩
    rw [h] at hw
    simp at hw
/-- **Columns**: `saturated_frees` with `colBad` (the row proof, transposed). -/
theorem saturated_frees_col {α β : Type} [DecidableEq α] [DecidableEq β]
    {𝒰 : Finset (Finset (α × β))} {X : Finset α} {Y : Finset β} {a : ℕ}
    {U : Finset α} (hgood : ¬ TheoremP.Light.colBad 𝒰 X Y a U) {y : β} (hy : y ∈ Y)
    {G : Finset (α × β)} (hG : G ∈ 𝒰) (hX : 0 < X.card)
    (hsat : (X.card:ℝ)/8 ≤ (TheoremP.Light.nbc G y X).card) (W : Finset α)
    (hW : (W.card:ℝ) ≤ 3*(a:ℝ)/64) :
    (a:ℝ)/16 ≤ (((U \ W) ∩ TheoremP.Light.nbc G y X).card : ℝ) := by
  have hc : |((U ∩ TheoremP.Light.nbc G y X).card : ℝ) -
      ((a:ℝ)/X.card) * (TheoremP.Light.nbc G y X).card| < (a:ℝ)/64 := by
    by_contra h
    exact hgood ⟨y, hy, G, hG, not_lt.mp h⟩
  have hc := abs_lt.mp hc
  have XR : (0:ℝ) < X.card := by exact_mod_cast hX
  have h1 : (a:ℝ)/8 ≤ ((a:ℝ)/X.card) * (TheoremP.Light.nbc G y X).card := by
    have := mul_le_mul_of_nonneg_left hsat (show (0:ℝ) ≤ (a:ℝ)/X.card by positivity)
    have e : ((a:ℝ)/X.card) * ((X.card:ℝ)/8) = (a:ℝ)/8 := by field_simp
    linarith
  have h2 : (U ∩ TheoremP.Light.nbc G y X).card ≤
      ((U \ W) ∩ TheoremP.Light.nbc G y X).card + W.card := by
    have hsub : U ∩ TheoremP.Light.nbc G y X ⊆ ((U \ W) ∩ TheoremP.Light.nbc G y X) ∪ W := by
      intro x hx
      rw [mem_inter] at hx
      by_cases hw : x ∈ W
      · exact mem_union_right _ hw
      · exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hx.1, hw⟩, hx.2⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have h2R : ((U ∩ TheoremP.Light.nbc G y X).card : ℝ) ≤
      (((U \ W) ∩ TheoremP.Light.nbc G y X).card : ℝ) + W.card := by exact_mod_cast h2
  linarith [hc.1]

/-- The column bridge: sample rows outside `W` that are original neighbours of `ρ.col j` give
free exclusion edges at `j`. -/
theorem sample_le_satDeg_col {m n b : ℕ} (ρ : Restriction (m+b) m (n+b) n)
    (xs : List (Term (m+b) m)) (fam : List (Term (n+b) n)) (pre : List (Step (n+b) n)) (j : Fin n)
    (hX : prefX fam pre = ρ.residual (unionC xs)) (hw : FreeV (prefP pre) (Sum.inr j))
    (W : Finset (Fin (m+b))) (hW : ∀ f ∈ prefP pre, ρ.row f.1 ∈ W) :
    (((univ.map ρ.row) \ W) ∩ TheoremP.Light.nbc (unionC xs) (ρ.col j) univ).card ≤
      satDeg fam pre (Sum.inr j) := by
  unfold satDeg
  refine (card_le_card ?_).trans (card_image_le (f := fun e : E (n+b) n => ρ.row e.1))
  intro x hx
  simp only [mem_inter, mem_sdiff, mem_map, mem_univ, true_and, TheoremP.Light.nbc,
    mem_filter] at hx
  obtain ⟨⟨i, rfl⟩, hxW⟩ := hx.1
  refine mem_image.2 ⟨(i, j), ?_, rfl⟩
  rw [mem_filter, hX]
  refine ⟨?_, ⟨fun f hf hat => hxW ?_, hw⟩, rfl⟩
  · simp only [Restriction.residual, mem_preimage]
    exact hx.2
  · have : f.1 = i := hat
    rw [← this]; exact hW f hf

/-- **`δ = (n+b)/16` at a saturated column center**, from `colBad` on the sample `range ρ.row`. -/
theorem satDeg_ge_n16_col {m n b : ℕ} (ρ : Restriction (m+b) m (n+b) n)
    (xs : List (Term (m+b) m)) (fam : List (Term (n+b) n)) (pre : List (Step (n+b) n)) (j : Fin n)
    (ns : ℕ) {𝒰 : Finset (Finset (Fin (m+b) × Fin m))}
    (hgood : ¬ TheoremP.Light.colBad 𝒰 univ univ ns (univ.map ρ.row)) (hG : unionC xs ∈ 𝒰)
    (hm : 0 < m + b)
    (hsat : ((m+b : ℕ):ℝ)/8 ≤ (TheoremP.Light.nbc (unionC xs) (ρ.col j) univ).card)
    (hX : prefX fam pre = ρ.residual (unionC xs)) (hw : FreeV (prefP pre) (Sum.inr j))
    (W : Finset (Fin (m+b))) (hW : ∀ f ∈ prefP pre, ρ.row f.1 ∈ W)
    (hWc : (W.card:ℝ) ≤ 3*(ns:ℝ)/64) :
    (ns:ℝ)/16 ≤ satDeg fam pre (Sum.inr j) := by
  have h := saturated_frees_col hgood (mem_univ (ρ.col j)) hG
    (by simpa using hm) (by simpa using hsat) W hWc
  have h2 := sample_le_satDeg_col ρ xs fam pre j hX hw W hW
  exact h.trans (by exact_mod_cast h2)
/-- **`|P| ≤ 3n/64` at the regime**: the cut keeps `|P| ≤ k = d9k r`, and `64·k ≤ 3·n` for
`n = d9n r p d`, whenever `p ≥ 2` and `d ≥ 2`. So `W` (the covered side, `|W| ≤ |P|`) meets
`saturated_frees`' bound. -/
theorem d9k_le_3n64 (r p d : ℕ) (hp : 2 ≤ p) (hd : 2 ≤ d) : 64 * d9k r ≤ 3 * d9n r p d := by
  have hR : 6 * (r+1) ≤ ModFrege.rate p (6*(r+1)) := by
    unfold ModFrege.rate; exact Nat.le_mul_of_pos_right _ (by omega)
  have hLC : 1 ≤ Graded.D9Assembly.LC p := by
    unfold Graded.D9Assembly.LC
    have : 1 ≤ p - 1 := by omega
    exact one_le_mul Nat.one_le_two_pow this
  have hRp : 1 ≤ ModFrege.rate p (6*(r+1)) := le_trans (by omega) hR
  have hΔ : 6 * (r+1) ≤ d9Δ r p d := by
    unfold d9Δ
    calc 6 * (r+1) ≤ ModFrege.rate p (6*(r+1)) := hR
      _ = ModFrege.rate p (6*(r+1)) ^ 1 := (pow_one _).symm
      _ ≤ ModFrege.rate p (6*(r+1)) ^ (d-1) := Nat.pow_le_pow_right hRp (by omega)
      _ ≤ Graded.D9Assembly.LC p * ModFrege.rate p (6*(r+1)) ^ (d-1) := Nat.le_mul_of_pos_left _ hLC
  have hb : 2^30 * 6 * (r+1) ≤ d9b r p d := by
    unfold d9b
    refine le_trans ?_ (Nat.le_pow_clog (by omega) _)
    have : 2^30 * 6 * (r+1) ≤ 2^30 * (d9Δ r p d) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ hΔ
    exact this.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega)))
  have hη : 1 ≤ d9η r p d := by unfold d9η; exact one_le_mul hLC (Nat.one_le_pow _ _ hRp)
  have hb1 : 1 ≤ d9b r p d := le_trans (by omega) hb
  have h1 : d9b r p d ≤ 16384 * d9b r p d * d9η r p d ^ 2 := by
    calc d9b r p d = 1 * d9b r p d * 1 := by ring
      _ ≤ 16384 * d9b r p d * d9η r p d ^ 2 := by
        gcongr
        · omega
        · exact Nat.one_le_pow _ _ hη
  have h2 : d9b r p d ≤ d9n r p d := by
    unfold d9n
    nlinarith [h1]
  have hn : 2^30 * 6 * (r+1) ≤ d9n r p d := hb.trans h2
  have hk : 64 * d9k r = 2^26 * 6 * (r+1) := by unfold d9k; ring
  rw [hk]
  generalize d9n r p d = N at hn ⊢
  have : 2^26 * 6 * (r+1) ≤ 2^30 * 6 * (r+1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by norm_num)))
  omega
/-! ## The link `prefX = ρ.residual (unionC xs)`, with `xs` read through the family index -/

/-- The original terms of the stages of a prefix, read from the base list `base` by index. -/
def stageOrig {a c : ℕ} (base : List (Term a c)) {a' c' : ℕ} :
    List (Step a' c') → List (Term a c)
  | [] => []
  | .stage i :: l => match base[i]? with
    | some x => x :: stageOrig base l
    | none => stageOrig base l
  | _ :: l => stageOrig base l

lemma residual_empty {m n b : ℕ} (ρ : Restriction (m+b) m (n+b) n) :
    ρ.residual (∅ : Finset (E (m+b) m)) = ∅ := by
  ext e; simp [Restriction.residual]

/-- **The exclusion union of a prefix is the residual of its stages' original union**, for the
family `(base.filter Alive).map pull = aliveFamily ρ base'` written as `base.map pull` with
`base` the alive originals. So `satDeg_ge_n16` applies with `xs = stageOrig base pre`, and the
caller indexes the originals by the family, as ruling 2 asks. -/
theorem prefX_eq_residual {m n b : ℕ} (ρ : Restriction (m+b) m (n+b) n)
    (base : List (Term (m+b) m)) :
    ∀ pre : List (Step (n+b) n),
      prefX (base.map (Term.pull ρ)) pre = ρ.residual (unionC (stageOrig base pre))
  | [] => by simp [prefX, stageOrig, unionC, residual_empty]
  | s :: l => by
    have ih := prefX_eq_residual ρ base l
    have hcons : prefX (base.map (Term.pull ρ)) (s :: l) =
        stepX (base.map (Term.pull ρ)) s ∪ prefX (base.map (Term.pull ρ)) l := rfl
    rw [hcons, ih]
    cases s with
    | stage i =>
      rcases h : base[i]? with _ | x
      · simp [stepX, stageOrig, h]
      · simp only [stepX, List.getElem?_map, h, Option.map_some, stageOrig]
        simp only [unionC, List.foldr_cons, residual_union, Term.pull]
    | _ => simp [stepX, stageOrig]

/-- With `aliveFamily`: the same for `aliveFamily ρ Fb`, reading the originals from the alive
sublist of `Fb`. -/
theorem prefX_alive {m n b : ℕ} (ρ : Restriction (m+b) m (n+b) n) (Fb : List (Term (m+b) m))
    (pre : List (Step (n+b) n)) :
    prefX (aliveFamily ρ Fb) pre =
      ρ.residual (unionC (stageOrig (Fb.filter fun x => decide (Alive ρ x)) pre)) :=
  prefX_eq_residual ρ _ pre
/-- **`δ = n/16` on an alive family, rows**: `satDeg_ge_n16` with `hX` discharged by
`prefX_alive`; `xs` is the stages' originals, read by family index. -/
theorem satDeg_ge_n16_alive {m n b : ℕ} (ρ : Restriction (m+b) m (n+b) n)
    (Fb : List (Term (m+b) m)) (pre : List (Step (n+b) n)) (i : Fin (n+b)) (ns : ℕ)
    {𝒰 : Finset (Finset (Fin (m+b) × Fin m))}
    (hgood : ¬ TheoremP.Light.rowBad 𝒰 univ univ ns (univ.map ρ.col))
    (hG : unionC (stageOrig (Fb.filter fun x => decide (Alive ρ x)) pre) ∈ 𝒰) (hm : 0 < m)
    (hsat : (m:ℝ)/8 ≤ (TheoremP.Light.nbr
      (unionC (stageOrig (Fb.filter fun x => decide (Alive ρ x)) pre)) (ρ.row i) univ).card)
    (hw : FreeV (prefP pre) (Sum.inl i))
    (W : Finset (Fin m)) (hW : ∀ f ∈ prefP pre, ρ.col f.2 ∈ W)
    (hWc : (W.card:ℝ) ≤ 3*(ns:ℝ)/64) :
    (ns:ℝ)/16 ≤ satDeg (aliveFamily ρ Fb) pre (Sum.inl i) :=
  satDeg_ge_n16 ρ _ _ pre i ns hgood hG hm hsat (prefX_alive ρ Fb pre) hw W hW hWc

/-- The same for columns. -/
theorem satDeg_ge_n16_alive_col {m n b : ℕ} (ρ : Restriction (m+b) m (n+b) n)
    (Fb : List (Term (m+b) m)) (pre : List (Step (n+b) n)) (j : Fin n) (ns : ℕ)
    {𝒰 : Finset (Finset (Fin (m+b) × Fin m))}
    (hgood : ¬ TheoremP.Light.colBad 𝒰 univ univ ns (univ.map ρ.row))
    (hG : unionC (stageOrig (Fb.filter fun x => decide (Alive ρ x)) pre) ∈ 𝒰) (hm : 0 < m + b)
    (hsat : ((m+b : ℕ):ℝ)/8 ≤ (TheoremP.Light.nbc
      (unionC (stageOrig (Fb.filter fun x => decide (Alive ρ x)) pre)) (ρ.col j) univ).card)
    (hw : FreeV (prefP pre) (Sum.inr j))
    (W : Finset (Fin (m+b))) (hW : ∀ f ∈ prefP pre, ρ.row f.1 ∈ W)
    (hWc : (W.card:ℝ) ≤ 3*(ns:ℝ)/64) :
    (ns:ℝ)/16 ≤ satDeg (aliveFamily ρ Fb) pre (Sum.inr j) :=
  satDeg_ge_n16_col ρ _ _ pre j ns hgood hG hm hsat (prefX_alive ρ Fb pre) hw W hW hWc

end TheoremP.Mobius.Stage
