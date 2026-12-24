module

public import TheoremP.D9Decoder

@[expose] public section

/-!
# H-words: the word alphabet of the decoder and its weight (port item 2)

The decoder writes one symbol per edge of the support `T` (`|T| = j`), as in the "Count" of
`MixedSwitching.md`:

* a **tag** `τ i ∈ Fin 4`: `0` fictitious edge (goes into `ρ′`, `a` of them), `1` new
  commitment (goes into `ρ′`, `b₀` of them), `2` exceptional query (`e` of them), `3` residual
  edge (`u` of them);
* **metadata** `Fin 32 × Bool` per edge: 5 bits and the **seed bit** (the edge is a seed edge
  of `E′` or a tree edge; the support is `E′ ∪ T′`, `D9Union`); with the tag, the `2^8` per
  edge of the hand count;
* for an exceptional edge an index in `Fin N₂` (`N₂ = 2n`: the edge at a named vertex), for a
  residual edge an index in `Fin L` (the stage's list, `L ≤ cn`, `c = 2^−12`).

Only patterns with `256·e ≤ j + 1` are words (`e ≤ 16c(j+1)`).  `α = a + b₀` (the layer
shift of `ρ′`) and `wa = a` (the fictitious edges) are read off the tag.

`words_weight` is **H-words** of `DecoderCode` with `Q = 1`, under
`3A/n ≤ 3/4096` (`A = 4n²/m`, so `m ≥ 2^14 n`), `F ≥ 1`, `N₂·3/n ≤ 6`, `L·3/n ≤ 3/4096`.
The decoder (H-inj, H-layer) must write into this alphabet.

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Deferred
open Finset Classical

/-- Number of positions with tag `c`. -/
def tagCount {j : ℕ} (τ : Fin j → Fin 4) (c : Fin 4) : ℕ := (univ.filter fun i => τ i = c).card

lemma tagCount_sum {j : ℕ} (τ : Fin j → Fin 4) :
    tagCount τ 0 + tagCount τ 1 + tagCount τ 2 + tagCount τ 3 = j := by
  have h := (card_eq_sum_card_fiberwise (s := (univ : Finset (Fin j))) (t := univ)
    (f := τ) (fun _ _ => mem_univ _))
  rw [card_univ, Fintype.card_fin, Fin.sum_univ_four] at h
  simp only [tagCount]
  omega

/-- The data of a word with tag pattern `τ`. -/
abbrev WordData (j N₂ L : ℕ) (τ : Fin j → Fin 4) :=
  (Fin j → Fin 32 × Bool) × ({i // τ i = 2} → Fin N₂) × ({i // τ i = 3} → Fin L)

/-- A word: a tag pattern and its data. -/
abbrev Word (j N₂ L : ℕ) := Σ τ : Fin j → Fin 4, WordData j N₂ L τ

/-- The words: patterns with few exceptional edges. -/
def words (j N₂ L : ℕ) : Finset (Word j N₂ L) :=
  (univ.filter fun τ : Fin j → Fin 4 => 256 * tagCount τ 2 ≤ j + 1).sigma fun _ => univ

/-- Layer shift of `ρ′`: fictitious plus new edges. -/
def wordα {j N₂ L : ℕ} (w : Word j N₂ L) : ℕ := tagCount w.1 0 + tagCount w.1 1

/-- Fictitious edges. -/
def wordA {j N₂ L : ℕ} (w : Word j N₂ L) : ℕ := tagCount w.1 0

lemma card_wordData (j N₂ L : ℕ) (τ : Fin j → Fin 4) :
    Fintype.card (WordData j N₂ L τ) = 64^j * N₂^(tagCount τ 2) * L^(tagCount τ 3) := by
  simp only [WordData, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_subtype, tagCount, Fintype.card_bool]
  norm_num
  ring

/-- **H-words.**  The weight of the words, after `(3/n)^j`, is at most `2·(1/5)^j`. -/
theorem words_weight {j N₂ L : ℕ} {n A F : ℝ} (hn : 0 < n) (hA : 0 ≤ A)
    (hAx : 3 * A / n ≤ 3/4096) (hF : 1 ≤ F) (hN : (N₂ : ℝ) * (3 / n) ≤ 6)
    (hL : (L : ℝ) * (3 / n) ≤ 3/4096) :
    (∑ w ∈ words j N₂ L, A^(wordα w) * (1/F)^(wordA w)) * (3/n)^j ≤ 2 * (1/5)^j := by
  rw [words, sum_sigma, sum_mul]
  simp only [sum_const, card_univ, card_wordData, nsmul_eq_mul, wordα, wordA]
  have h3 : (0:ℝ) ≤ 3 / n := by positivity
  have hterm : ∀ τ ∈ univ.filter (fun τ : Fin j → Fin 4 => 256 * tagCount τ 2 ≤ j + 1),
      ((64^j * N₂^(tagCount τ 2) * L^(tagCount τ 3) : ℕ) : ℝ) *
        (A^(tagCount τ 0 + tagCount τ 1) * (1/F)^(tagCount τ 0)) * (3/n)^j ≤
      (1/4)^j * (2 * (1/5)^j) := by
    intro τ hτ
    have he := (mem_filter.mp hτ).2
    set a := tagCount τ 0
    set b := tagCount τ 1
    set e := tagCount τ 2
    set u := tagCount τ 3
    have hj : j = a + b + e + u := (tagCount_sum τ).symm
    have hww := word_weight (a := a) (b := b) (e := e) (u := u) hj he
      (x := 3 * A / n) (by positivity) hAx
    have hF1 : (1/F)^a ≤ 1 := pow_le_one₀ (by positivity) (by rw [div_le_one (by linarith)]; exact hF)
    have key : ((64^j * N₂^e * L^u : ℕ) : ℝ) * (A^(a+b) * (1/F)^a) * (3/n)^j ≤
        64^j * ((3 * A / n)^(a+b) * ((N₂:ℝ) * (3/n))^e * ((L:ℝ) * (3/n))^u) := by
      have hsplit : (3/n : ℝ)^j = (3/n)^(a+b) * (3/n)^e * (3/n)^u := by
        rw [hj, ← pow_add, ← pow_add]
      rw [hsplit]
      push_cast
      have e1 : (3 * A / n)^(a+b) = A^(a+b) * (3/n)^(a+b) := by rw [← mul_pow]; ring_nf
      rw [e1, mul_pow, mul_pow]
      have hpos : 0 ≤ (64:ℝ)^j * (N₂:ℝ)^e * (L:ℝ)^u * A^(a+b) * (3/n)^(a+b) * (3/n)^e * (3/n)^u :=
        by positivity
      calc (64:ℝ)^j * (N₂:ℝ)^e * (L:ℝ)^u * (A^(a+b) * (1/F)^a) *
            ((3/n)^(a+b) * (3/n)^e * (3/n)^u)
          = ((64:ℝ)^j * (N₂:ℝ)^e * (L:ℝ)^u * A^(a+b) * (3/n)^(a+b) * (3/n)^e * (3/n)^u) *
            (1/F)^a := by ring
        _ ≤ ((64:ℝ)^j * (N₂:ℝ)^e * (L:ℝ)^u * A^(a+b) * (3/n)^(a+b) * (3/n)^e * (3/n)^u) * 1 :=
            mul_le_mul_of_nonneg_left hF1 hpos
        _ = _ := by ring
    refine key.trans ?_
    have hm : (3 * A / n)^(a+b) * ((N₂:ℝ) * (3/n))^e * ((L:ℝ) * (3/n))^u ≤
        (3 * A / n)^(a+b) * 6^e * (3/4096)^u := by
      gcongr
    have h256 : (2:ℝ)^(8*j) = 4^j * 64^j := by
      rw [pow_mul, ← mul_pow]; norm_num
    calc (64:ℝ)^j * ((3 * A / n)^(a+b) * ((N₂:ℝ) * (3/n))^e * ((L:ℝ) * (3/n))^u)
        ≤ 64^j * ((3 * A / n)^(a+b) * 6^e * (3/4096)^u) := by gcongr
      _ = (1/4)^j * ((2:ℝ)^(8*j) * (3 * A / n)^(a+b) * (3/4096)^u * 6^e) := by
          rw [h256, show ((1:ℝ)/4)^j = ((4:ℝ)^j)⁻¹ by rw [one_div, inv_pow]]
          have h4 : (4:ℝ)^j ≠ 0 := by positivity
          field_simp
      _ ≤ (1/4)^j * (2 * (1/5)^j) := by gcongr
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hcard : ((univ.filter fun τ : Fin j → Fin 4 => 256 * tagCount τ 2 ≤ j + 1).card : ℝ) ≤
      4^j := by
    have := card_filter_le (univ : Finset (Fin j → Fin 4))
      (fun τ => 256 * tagCount τ 2 ≤ j + 1)
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
    exact_mod_cast this
  calc _ ≤ (4:ℝ)^j * ((1/4)^j * (2 * (1/5)^j)) := by gcongr
    _ = 2 * (1/5)^j := by rw [← mul_assoc, ← mul_pow]; norm_num

/-- **H-words in the form of `DecoderCode.hweight`** (any `Q ≥ 1`). -/
theorem words_hweight {j N₂ L : ℕ} {n A F Q : ℝ} (hn : 0 < n) (hA : 0 ≤ A)
    (hAx : 3 * A / n ≤ 3/4096) (hF : 1 ≤ F) (hN : (N₂ : ℝ) * (3 / n) ≤ 6)
    (hL : (L : ℝ) * (3 / n) ≤ 3/4096) (hQ : 1 ≤ Q) :
    (∑ w ∈ words j N₂ L, A^(wordα w) * (1/F)^(wordA w)) * (3/n)^j ≤
      Q * (((j:ℝ)+1)^3 * (2 * (1/5)^j)) := by
  refine (words_weight hn hA hAx hF hN hL).trans ?_
  have h1 : (1:ℝ) ≤ ((j:ℝ)+1)^3 := one_le_pow₀ (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
  have h2 : (0:ℝ) ≤ 2 * (1/5)^j := by positivity
  calc 2 * (1/5 : ℝ)^j = 1 * (1 * (2 * (1/5)^j)) := by ring
    _ ≤ Q * (((j:ℝ)+1)^3 * (2 * (1/5)^j)) := by gcongr

end TheoremP.Mobius.Deferred
