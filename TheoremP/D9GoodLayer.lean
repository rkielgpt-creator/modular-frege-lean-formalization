module

public import TheoremP.SamplingTransfer
public import TheoremP.MobiusRestriction
public import TheoremP.SwitchMatching

@[expose] public section

/-!
# The good event on the layer: `hLy` from a sampling bound (port item 2)

`hLy` of the decoder (`|layer (m+b) m (m−n)| ≤ 2|Ω|`) for `Ω` = the canonical restrictions of
the fixed matchings whose free sets pass the sampling test.  Since the encoder sees only
`ρ.fixed`, `Ω` holds one restriction per fixed matching (`canon`), so `hLy` is
`Pr_{M ∈ layer}[good] ≥ 1/2`.

* `freeR`, `freeC`, `pairOf`: the free rows and columns of a matching.
* `graph g`: the matching of a bijection `g` between the deleted rows and columns.
* `layer_fiber`: the matchings of the layer with free sets `q` are the `graph g`, `r!` of them.
* `prob_layer`: an event on the free sets has the same probability for a uniform matching of
  the layer and for a uniform pair of free sets (`prob_of_fibers`).
* `canon`: the restriction of `M` with order-preserving enumerations of its free sets.
* `goodΩ Bad`, **`hLy_of_prob`**: if `Pr_{(U,V)}[Bad] ≤ 1/2` then `goodΩ Bad` is nonempty,
  satisfies `hLy`, and every member has `fixed` in the layer and free sets outside `Bad`.

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching TheoremP.Light Switch.DNF

variable {A B : ℕ}

def freeR (M : Finset (E A B)) : Finset (Fin A) := univ \ M.image Prod.fst
def freeC (M : Finset (E A B)) : Finset (Fin B) := univ \ M.image Prod.snd
def pairOf (M : Finset (E A B)) : Finset (Fin A) × Finset (Fin B) := (freeR M, freeC M)

lemma card_image_fst {M : Finset (E A B)} (hM : IsMatching M) : (M.image Prod.fst).card = M.card :=
  card_image_of_injOn fun e he f hf h => Prod.ext h ((hM e he f hf).mp h)

lemma card_image_snd {M : Finset (E A B)} (hM : IsMatching M) : (M.image Prod.snd).card = M.card :=
  card_image_of_injOn fun e he f hf h => Prod.ext ((hM e he f hf).mpr h) h

lemma pairOf_mem {r : ℕ} {M : Finset (E A B)} (h : M ∈ layer A B r) :
    pairOf M ∈ (univ : Finset (Fin A)).powersetCard (A - r) ×ˢ
      (univ : Finset (Fin B)).powersetCard (B - r) := by
  obtain ⟨-, hm, hc⟩ := (by simpa [layer] using h : True ∧ IsMatching M ∧ M.card = r)
  simp only [mem_product, mem_powersetCard, pairOf, freeR, freeC, subset_univ, true_and]
  rw [card_univ_sdiff, card_univ_sdiff, card_image_fst hm, card_image_snd hm, hc]
  simp

/-- The matching of a bijection between the deleted rows and columns. -/
def graph (q : Finset (Fin A) × Finset (Fin B)) (g : ↥(univ \ q.1) ≃ ↥(univ \ q.2)) :
    Finset (E A B) :=
  univ.image fun i : ↥(univ \ q.1) => ((i : Fin A), ((g i : ↥(univ \ q.2)) : Fin B))

lemma mem_graph {q : Finset (Fin A) × Finset (Fin B)} {g : ↥(univ \ q.1) ≃ ↥(univ \ q.2)}
    {e : E A B} : e ∈ graph q g ↔ ∃ i : ↥(univ \ q.1), (i : Fin A) = e.1 ∧ (g i : Fin B) = e.2 := by
  simp only [graph, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i, rfl, rfl⟩
  · rintro ⟨i, h1, h2⟩; exact ⟨i, Prod.ext h1 h2⟩

lemma graph_matching (q : Finset (Fin A) × Finset (Fin B)) (g : ↥(univ \ q.1) ≃ ↥(univ \ q.2)) :
    IsMatching (graph q g) := by
  intro e he f hf
  obtain ⟨i, hi1, hi2⟩ := mem_graph.mp he
  obtain ⟨j, hj1, hj2⟩ := mem_graph.mp hf
  constructor
  · intro h
    have : i = j := Subtype.ext (hi1.trans (h.trans hj1.symm))
    subst this; rw [← hi2, ← hj2]
  · intro h
    have : g i = g j := Subtype.ext (hi2.trans (h.trans hj2.symm))
    have := g.injective this; subst this; rw [← hi1, ← hj1]

lemma graph_card (q : Finset (Fin A) × Finset (Fin B)) (g : ↥(univ \ q.1) ≃ ↥(univ \ q.2)) :
    (graph q g).card = (univ \ q.1).card := by
  rw [graph, card_image_of_injective _ (fun i j h => Subtype.ext (Prod.ext_iff.mp h).1),
    card_univ, Fintype.card_coe]

lemma graph_fst (q : Finset (Fin A) × Finset (Fin B)) (g : ↥(univ \ q.1) ≃ ↥(univ \ q.2))
    (x : Fin A) : x ∈ (graph q g).image Prod.fst ↔ x ∉ q.1 := by
  rw [mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨i, hi, -⟩ := mem_graph.mp he
    have := i.2; rw [hi] at this; simpa using this
  · intro hx
    let i : ↥(univ \ q.1) := ⟨x, by simp [hx]⟩
    exact ⟨((i : Fin A), (g i : Fin B)), mem_graph.mpr ⟨i, rfl, rfl⟩, rfl⟩

lemma graph_snd (q : Finset (Fin A) × Finset (Fin B)) (g : ↥(univ \ q.1) ≃ ↥(univ \ q.2))
    (y : Fin B) : y ∈ (graph q g).image Prod.snd ↔ y ∉ q.2 := by
  rw [mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨i, -, hi⟩ := mem_graph.mp he
    have := (g i).2; rw [hi] at this; simpa using this
  · intro hy
    let j : ↥(univ \ q.2) := ⟨y, by simp [hy]⟩
    refine ⟨(((g.symm j) : Fin A), (g (g.symm j) : Fin B)), mem_graph.mpr ⟨g.symm j, rfl, rfl⟩, ?_⟩
    simp [j]

lemma graph_free (q : Finset (Fin A) × Finset (Fin B)) (g : ↥(univ \ q.1) ≃ ↥(univ \ q.2)) :
    pairOf (graph q g) = q := by
  ext x
  · simp only [pairOf, freeR, mem_sdiff, mem_univ, true_and, graph_fst, not_not]
  · simp only [pairOf, freeC, mem_sdiff, mem_univ, true_and, graph_snd, not_not]

/-- The bijection of a matching with free sets `q`. -/
lemma exists_graph {q : Finset (Fin A) × Finset (Fin B)} {M : Finset (E A B)} (hM : IsMatching M)
    (hq : pairOf M = q) : ∃ g : ↥(univ \ q.1) ≃ ↥(univ \ q.2), graph q g = M := by
  subst hq
  have hrow : ∀ i : ↥(univ \ (pairOf M).1), ∃ e ∈ M, e.1 = (i : Fin A) := by
    intro i
    have := i.2
    simp only [pairOf, freeR, mem_sdiff, mem_univ, true_and, not_not, mem_image] at this
    exact this
  choose ed hed hed1 using hrow
  have hcol : ∀ i, (ed i).2 ∈ univ \ (pairOf M).2 := by
    intro i
    simp only [pairOf, freeC, mem_sdiff, mem_univ, true_and, not_not, mem_image]
    exact ⟨ed i, hed i, rfl⟩
  let f : ↥(univ \ (pairOf M).1) → ↥(univ \ (pairOf M).2) := fun i => ⟨(ed i).2, hcol i⟩
  have huniq : ∀ i : ↥(univ \ (pairOf M).1), ∀ e ∈ M, e.1 = (i : Fin A) → e = ed i := fun i e he h1 =>
    Prod.ext (h1.trans (hed1 i).symm) ((hM e he (ed i) (hed i)).mp (h1.trans (hed1 i).symm))
  have finj : Function.Injective f := by
    intro i j h
    have h2 : (ed i).2 = (ed j).2 := congrArg Subtype.val h
    have := (hM _ (hed i) _ (hed j)).mpr h2
    exact Subtype.ext ((hed1 i).symm.trans (this.trans (hed1 j)))
  have fsurj : Function.Surjective f := by
    intro j
    have := j.2
    simp only [pairOf, freeC, mem_sdiff, mem_univ, true_and, not_not, mem_image] at this
    obtain ⟨e, he, hej⟩ := this
    have hi : e.1 ∈ univ \ (pairOf M).1 := by
      simp only [pairOf, freeR, mem_sdiff, mem_univ, true_and, not_not, mem_image]
      exact ⟨e, he, rfl⟩
    refine ⟨(⟨e.1, hi⟩ : ↥(univ \ (pairOf M).1)), Subtype.ext ?_⟩
    show (ed (⟨e.1, hi⟩ : ↥(univ \ (pairOf M).1))).2 = j
    rw [← huniq (⟨e.1, hi⟩ : ↥(univ \ (pairOf M).1)) e he rfl, hej]
  refine ⟨Equiv.ofBijective f ⟨finj, fsurj⟩, ?_⟩
  ext e
  rw [mem_graph]
  constructor
  · rintro ⟨i, h1, h2⟩
    have : e = ed i := Prod.ext (h1.symm.trans (hed1 i).symm) (h2.symm)
    rw [this]; exact hed i
  · intro he
    have hi : e.1 ∈ univ \ (pairOf M).1 := by
      simp only [pairOf, freeR, mem_sdiff, mem_univ, true_and, not_not, mem_image]
      exact ⟨e, he, rfl⟩
    refine ⟨(⟨e.1, hi⟩ : ↥(univ \ (pairOf M).1)), rfl, ?_⟩
    show (ed (⟨e.1, hi⟩ : ↥(univ \ (pairOf M).1))).2 = e.2
    rw [← huniq (⟨e.1, hi⟩ : ↥(univ \ (pairOf M).1)) e he rfl]

/-- **The fibres of the layer over the free sets have `r!` elements.** -/
lemma layer_fiber {r : ℕ} (hA : r ≤ A) (hB : r ≤ B) (q : Finset (Fin A) × Finset (Fin B))
    (hq : q ∈ (univ : Finset (Fin A)).powersetCard (A - r) ×ˢ
      (univ : Finset (Fin B)).powersetCard (B - r)) :
    ((layer A B r).filter fun M => pairOf M = q).card = r.factorial := by
  rw [mem_product, mem_powersetCard, mem_powersetCard] at hq
  have h1 : (univ \ q.1).card = r := by rw [card_univ_sdiff, hq.1.2]; simp; omega
  have h2 : (univ \ q.2).card = r := by rw [card_univ_sdiff, hq.2.2]; simp; omega
  have hcard : Fintype.card (↥(univ \ q.1) ≃ ↥(univ \ q.2)) = r.factorial := by
    have e : ↥(univ \ q.1) ≃ ↥(univ \ q.2) :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, h1, h2])
    rw [Fintype.card_equiv e, Fintype.card_coe, h1]
  rw [← hcard, ← card_univ]
  symm
  refine card_bij (fun g _ => graph q g) (fun g _ => ?_) (fun g _ g' _ h => ?_) (fun M hM => ?_)
  · simp only [mem_filter, layer, mem_univ, true_and]
    exact ⟨⟨graph_matching q g, by rw [graph_card, h1]⟩, graph_free q g⟩
  · refine Equiv.ext fun i => Subtype.ext ?_
    have : ((i : Fin A), (g i : Fin B)) ∈ graph q g' := h ▸ mem_graph.mpr ⟨i, rfl, rfl⟩
    obtain ⟨j, hj1, hj2⟩ := mem_graph.mp this
    have : j = i := Subtype.ext hj1
    subst this
    exact hj2.symm
  · simp only [mem_filter, layer, mem_univ, true_and] at hM
    obtain ⟨g, hg⟩ := exists_graph hM.1.1 hM.2
    exact ⟨g, mem_univ _, hg⟩

/-- **A uniform matching of the layer and a uniform pair of free sets.** -/
theorem prob_layer {r : ℕ} (hA : r ≤ A) (hB : r ≤ B) (G : Finset (Fin A) × Finset (Fin B) → Prop) :
    prob (layer A B r) (fun M => G (pairOf M)) =
      prob ((univ : Finset (Fin A)).powersetCard (A - r) ×ˢ
        (univ : Finset (Fin B)).powersetCard (B - r)) G :=
  prob_of_fibers _ _ pairOf (fun _ h => pairOf_mem h) (Nat.factorial_pos r)
    (fun q hq => by convert layer_fiber hA hB q hq) G

variable {m n b : ℕ}

lemma freeR_card {M : Finset (E (m+b) m)} (hn : n ≤ m) (h : M ∈ layer (m+b) m (m-n)) :
    (freeR M).card = n + b := by
  have := (mem_powersetCard.mp (mem_product.mp (pairOf_mem h)).1).2
  simp only [pairOf] at this; rw [this]; omega

lemma freeC_card {M : Finset (E (m+b) m)} (hn : n ≤ m) (h : M ∈ layer (m+b) m (m-n)) :
    (freeC M).card = n := by
  have := (mem_powersetCard.mp (mem_product.mp (pairOf_mem h)).2).2
  simp only [pairOf] at this; rw [this]; omega

lemma mem_freeR {M : Finset (E (m+b) m)} {x : Fin (m+b)} :
    x ∈ freeR M ↔ Free M (.inl x) := by
  simp only [freeR, mem_sdiff, mem_univ, true_and, mem_image, not_exists, not_and, Free, At]

lemma mem_freeC {M : Finset (E (m+b) m)} {y : Fin m} :
    y ∈ freeC M ↔ Free M (.inr y) := by
  simp only [freeC, mem_sdiff, mem_univ, true_and, mem_image, not_exists, not_and, Free, At]

/-- **The canonical restriction** of a fixed matching: order-preserving enumerations of its
free rows and columns. -/
def canon (hn : n ≤ m) (M : Finset (E (m+b) m)) (h : M ∈ layer (m+b) m (m-n)) :
    Restriction (m+b) m (n+b) n where
  fixed := M
  valid := (mem_filter.mp h).2.1
  row := ((freeR M).orderEmbOfFin (freeR_card hn h)).toEmbedding
  col := ((freeC M).orderEmbOfFin (freeC_card hn h)).toEmbedding
  row_free i := mem_freeR.mp (orderEmbOfFin_mem _ _ i)
  col_free j := mem_freeC.mp (orderEmbOfFin_mem _ _ j)
  rows i hi := by
    have : i ∈ Set.range ((freeR M).orderEmbOfFin (freeR_card hn h)) := by
      rw [range_orderEmbOfFin]; exact mem_freeR.mpr hi
    obtain ⟨i', hi'⟩ := this
    exact ⟨i', hi'⟩
  cols j hj := by
    have : j ∈ Set.range ((freeC M).orderEmbOfFin (freeC_card hn h)) := by
      rw [range_orderEmbOfFin]; exact mem_freeC.mpr hj
    obtain ⟨j', hj'⟩ := this
    exact ⟨j', hj'⟩

/-- The good event `Ω`: the canonical restrictions of the matchings whose free sets avoid
`Bad`. -/
def goodΩ (hn : n ≤ m) (Bad : Finset (Fin (m+b)) × Finset (Fin m) → Prop) :
    Finset (Restriction (m+b) m (n+b) n) :=
  ((layer (m+b) m (m-n)).filter fun M => ¬ Bad (pairOf M)).attach.image
    fun M => canon hn M.1 (mem_filter.mp M.2).1

lemma mem_goodΩ {hn : n ≤ m} {Bad : Finset (Fin (m+b)) × Finset (Fin m) → Prop}
    {ρ : Restriction (m+b) m (n+b) n} (hρ : ρ ∈ goodΩ hn Bad) :
    ρ.fixed ∈ layer (m+b) m (m-n) ∧ ¬ Bad (pairOf ρ.fixed) := by
  obtain ⟨M, -, rfl⟩ := mem_image.mp hρ
  exact mem_filter.mp M.2

lemma card_goodΩ (hn : n ≤ m) (Bad : Finset (Fin (m+b)) × Finset (Fin m) → Prop) :
    (goodΩ hn Bad).card =
      ((layer (m+b) m (m-n)).filter fun M => ¬ Bad (pairOf M)).card := by
  rw [goodΩ, card_image_of_injective, card_attach]
  intro M M' h
  exact Subtype.ext (congrArg Restriction.fixed h)

/-- **`ρ = canon ρ.fixed` on `goodΩ`** (the decoder reads `ρ` off `ρ.fixed`; lead's ruling,
option 1, on `EdgeBase`'s decoding order). -/
theorem rho_of_fixed {hn : n ≤ m} {Bad : Finset (Fin (m+b)) × Finset (Fin m) → Prop}
    {ρ : Restriction (m+b) m (n+b) n} (hρ : ρ ∈ goodΩ hn Bad) :
    ρ = canon hn ρ.fixed (mem_goodΩ hρ).1 := by
  obtain ⟨M, -, rfl⟩ := mem_image.mp hρ
  rfl

/-- On `goodΩ`, `ρ` is determined by `ρ.fixed`. -/
theorem rho_eq_of_fixed {hn : n ≤ m} {Bad : Finset (Fin (m+b)) × Finset (Fin m) → Prop}
    {ρ ρ' : Restriction (m+b) m (n+b) n} (hρ : ρ ∈ goodΩ hn Bad) (hρ' : ρ' ∈ goodΩ hn Bad)
    (h : ρ.fixed = ρ'.fixed) : ρ = ρ' := by
  rw [rho_of_fixed hρ, rho_of_fixed hρ']
  congr 1

/-- **`hLy` from the sampling bound**: if a uniform pair of free sets is bad with probability
at most `1/2`, then `goodΩ` is nonempty and `|layer| ≤ 2|goodΩ|`. -/
theorem hLy_of_prob (hn : n ≤ m) (Bad : Finset (Fin (m+b)) × Finset (Fin m) → Prop)
    (hne : (layer (m+b) m (m-n)).Nonempty)
    (hp : prob ((univ : Finset (Fin (m+b))).powersetCard (m+b - (m-n)) ×ˢ
        (univ : Finset (Fin m)).powersetCard (m - (m-n))) Bad ≤ 1/2) :
    (goodΩ hn Bad).Nonempty ∧
      ((layer (m+b) m (m-n)).card : ℝ) ≤ 2 * (goodΩ hn Bad).card := by
  have hpl := prob_layer (A := m+b) (B := m) (r := m-n) (by omega) (by omega) Bad
  rw [← hpl] at hp
  unfold prob at hp
  have hL : (0:ℝ) < (layer (m+b) m (m-n)).card := by exact_mod_cast hne.card_pos
  rw [div_le_iff₀ hL] at hp
  have hsum := card_filter_add_card_filter_not (s := layer (m+b) m (m-n))
    (p := fun M => Bad (pairOf M))
  have hsumR : (((layer (m+b) m (m-n)).filter fun M => Bad (pairOf M)).card : ℝ) +
      (((layer (m+b) m (m-n)).filter fun M => ¬ Bad (pairOf M)).card : ℝ) =
      (layer (m+b) m (m-n)).card := by exact_mod_cast hsum
  have hc := card_goodΩ hn Bad
  have hcR : ((goodΩ hn Bad).card : ℝ) =
      (((layer (m+b) m (m-n)).filter fun M => ¬ Bad (pairOf M)).card : ℝ) := by exact_mod_cast hc
  have hle : ((layer (m+b) m (m-n)).card : ℝ) ≤ 2 * (goodΩ hn Bad).card := by
    rw [hcR]
    have : (((layer (m+b) m (m-n)).filter fun M => Bad (pairOf M)).card : ℝ) ≤
        1/2 * (layer (m+b) m (m-n)).card := by convert hp using 2
    linarith
  refine ⟨?_, hle⟩
  rw [← card_pos]
  have : (0:ℝ) < (goodΩ hn Bad).card := by linarith
  exact_mod_cast this

end TheoremP.Mobius.Stage
