module

public import TheoremP.D9Enc

@[expose] public section

/-!
# H-words for the extended words `wordsX` (port item 2, after PR 894)

The extended word (`D9Enc.WordX`) adds a `Fin N₂` star-partner index on each tag-0 position and
a `Fin Q` center/commit index on each tag-0 and tag-1 position (MixedSwitching l. 106, 120).
The fibre of `toWord` over a word with `a` tag-0 and `b₀` tag-1 positions has
`N₂^a · Q^(a+b₀)` elements (`card_fiber_toWord`), so

  `Σ_{wordsX} A^α (1/F)^a = Σ_{words} (A Q)^α (N₂/F)^a`   (`sum_wordsX`).

With `N₂ ≤ 6F` (the partner's `2n` choices against the `n/3` fictitious ones, MS l. 120)
this is at most the `words` weight at `A' = 6 A Q`, `F' = 1`; so `wordsX_weight` holds under
`18 A Q / n ≤ 3/4096`.  At `A = 4n²/m`, `m = K t n` this is `72 Q/(K t) ≤ 3/4096`: the `C₄/K`
of `D9Count.word_weight` (the O(t) index paid by `K`).

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Deferred
open Finset Classical

/-- The fibre of `toWord` over a word. -/
lemma card_fiber_toWord {j N₂ L Q : ℕ} (v : Word j N₂ L) :
    ((univ : Finset (WordX j N₂ L Q)).filter fun w => w.toWord = v).card =
      N₂^(wordA v) * Q^(wordα v) := by
  obtain ⟨τ, d⟩ := v
  have hc : Fintype.card (({i // τ i = 0} → Fin N₂) × ({i // τ i = 0 ∨ τ i = 1} → Fin Q)) =
      N₂^(wordA (⟨τ, d⟩ : Word j N₂ L)) * Q^(wordα (⟨τ, d⟩ : Word j N₂ L)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype,
      wordA, wordα, tagCount]
    congr 2
    rw [filter_or, card_union_of_disjoint]
    exact disjoint_filter.mpr fun i _ h0 h1 => by rw [h0] at h1; exact absurd h1 (by decide)
  rw [← hc, ← card_univ]
  symm
  refine card_bij (fun f _ => (⟨τ, d, f.1, f.2⟩ : WordX j N₂ L Q)) (fun f _ => ?_)
    (fun f _ f' _ h => ?_) (fun w hw => ?_)
  · simp [WordX.toWord]
  · have := (Sigma.mk.inj h).2
    have h2 := eq_of_heq this
    simp only [Prod.mk.injEq] at h2
    exact Prod.ext h2.2.1 h2.2.2
  · obtain ⟨τ', d', f1, f2⟩ := w
    simp only [mem_filter, mem_univ, true_and, WordX.toWord, Sigma.mk.inj_iff] at hw
    obtain ⟨rfl, hd⟩ := hw
    cases eq_of_heq hd
    exact ⟨(f1, f2), mem_univ _, rfl⟩

/-- **The extended weight is the `words` weight with the extra factors.** -/
lemma sum_wordsX {j N₂ L Q : ℕ} (A F : ℝ) :
    ∑ w ∈ wordsX j N₂ L Q, A^(wordα w.toWord) * (1/F)^(wordA w.toWord) =
      ∑ v ∈ words j N₂ L, (A * Q)^(wordα v) * ((N₂:ℝ)/F)^(wordA v) := by
  rw [wordsX, ← sum_fiberwise_of_maps_to (s := univ.filter fun w : WordX j N₂ L Q =>
    w.toWord ∈ words j N₂ L) (t := words j N₂ L) (g := WordX.toWord)
    (fun w hw => (mem_filter.mp hw).2)]
  refine sum_congr rfl fun v hv => ?_
  have hfil : ((univ.filter fun w : WordX j N₂ L Q => w.toWord ∈ words j N₂ L).filter
      fun w => w.toWord = v) = (univ : Finset (WordX j N₂ L Q)).filter fun w => w.toWord = v := by
    ext w; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hv, h⟩⟩
  rw [hfil, sum_congr rfl (fun w hw => by rw [(mem_filter.mp hw).2]), sum_const,
    card_fiber_toWord, nsmul_eq_mul]
  push_cast
  rw [mul_pow, div_eq_mul_one_div (N₂:ℝ) F, mul_pow]
  ring

/-- **H-words for `wordsX`.** -/
theorem wordsX_weight {j N₂ L Q : ℕ} {n A F : ℝ} (hn : 0 < n) (hA : 0 ≤ A) (hF : 0 < F)
    (hNF : (N₂:ℝ) ≤ 6 * F) (hAQ : 3 * (6 * A * Q) / n ≤ 3/4096)
    (hN : (N₂ : ℝ) * (3 / n) ≤ 6) (hL : (L : ℝ) * (3 / n) ≤ 3/4096) :
    (∑ w ∈ wordsX j N₂ L Q, A^(wordα w.toWord) * (1/F)^(wordA w.toWord)) * (3/n)^j ≤
      2 * (1/5)^j := by
  rw [sum_wordsX]
  refine le_trans ?_ (words_weight (A := 6 * A * Q) (F := 1) hn (by positivity) hAQ le_rfl hN hL)
  refine mul_le_mul_of_nonneg_right (sum_le_sum fun v _ => ?_) (by positivity)
  have hle : wordA v ≤ wordα v := Nat.le_add_right _ _
  have h6 : (N₂:ℝ)/F ≤ 6 := by rw [div_le_iff₀ hF]; linarith
  calc (A * Q)^(wordα v) * ((N₂:ℝ)/F)^(wordA v) ≤ (A * Q)^(wordα v) * 6^(wordα v) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hF.le) h6 _).trans
          (pow_le_pow_right₀ (by norm_num) hle)
    _ = (6 * A * Q)^(wordα v) * (1/1)^(wordA v) := by rw [div_one, one_pow, mul_one]; ring

/-- **H-words for `wordsX` in the form of `DecoderCode.hweight`** (any `Qd ≥ 1`). -/
theorem wordsX_hweight {j N₂ L Q : ℕ} {n A F Qd : ℝ} (hn : 0 < n) (hA : 0 ≤ A) (hF : 0 < F)
    (hNF : (N₂:ℝ) ≤ 6 * F) (hAQ : 3 * (6 * A * Q) / n ≤ 3/4096)
    (hN : (N₂ : ℝ) * (3 / n) ≤ 6) (hL : (L : ℝ) * (3 / n) ≤ 3/4096) (hQd : 1 ≤ Qd) :
    (∑ w ∈ wordsX j N₂ L Q, A^(wordα w.toWord) * (1/F)^(wordA w.toWord)) * (3/n)^j ≤
      Qd * (((j:ℝ)+1)^3 * (2 * (1/5)^j)) := by
  refine (wordsX_weight hn hA hF hNF hAQ hN hL).trans ?_
  have h1 : (1:ℝ) ≤ ((j:ℝ)+1)^3 := one_le_pow₀ (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
  have h2 : (0:ℝ) ≤ 2 * (1/5)^j := by positivity
  calc 2 * (1/5 : ℝ)^j = 1 * (1 * (2 * (1/5)^j)) := by ring
    _ ≤ Qd * (((j:ℝ)+1)^3 * (2 * (1/5)^j)) := by gcongr

end TheoremP.Mobius.Deferred
