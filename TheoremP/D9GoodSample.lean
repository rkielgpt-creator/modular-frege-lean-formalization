module

public import TheoremP.D9GoodLayer
public import TheoremP.D9SampleSharp

@[expose] public section

/-!
# `hLy` at the sampling good event (port item 2)

`Ω = goodΩ Bad` with `Bad = SampleBad ∨ ColBad` (the four sampling properties of
MixedSwitching, both sides, MS l. 21–24) on the free sets of the fixed matching, rows
`Fin (m+b)` sampled `n+b`, columns `Fin m` sampled `n`.

* `layer_nonempty`: the layer `(m+b, m, m−n)` is nonempty.
* **`hLy_sampling`**: at the text's parameters (`t = 6(r+1)`, `n ≥ 2^269 t²`, `m = K t n`,
  `2^64 ≤ K ≤ 2^300`, `2^40 K t ≤ n`, `b ≤ n`, `k = 2^20 t`), with the term data of the
  circuit (`I` with `|I| ≤ 2^r` terms, edge sets `J i`, low parts `L i`, unions `𝒰`), `goodΩ`
  is nonempty and `|layer| ≤ 2|goodΩ|`, from `sample_bad_both64` (`Pr[Bad] ≤ 9/64`) and
  `prob_layer`.

The term-side inputs are hypotheses, each a statement of the text: `hJ`, `hL` (each term and
low part has `≤ 4096 t M` edges, MS l. 7), `hrow`, `hcol` (low degrees `≤ M/(2^50 t)`, MS l. 19
"low", l. 23), `hU` (at most `(2^r+1)^(k+1)` unions, MS l. 24).

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching TheoremP.Light TheoremP.Light.Classes Switch.DNF

variable {m n b : ℕ}

lemma layer_nonempty (hn : n ≤ m) : (layer (m+b) m (m-n)).Nonempty := by
  refine ⟨univ.image fun i : Fin (m-n) => (Fin.castLE (show m-n ≤ m+b by omega) i,
    Fin.castLE (show m-n ≤ m by omega) i), ?_⟩
  simp only [layer, mem_filter, mem_univ, true_and]
  have hinj : Function.Injective fun i : Fin (m-n) => (Fin.castLE (show m-n ≤ m+b by omega) i,
      Fin.castLE (show m-n ≤ m by omega) i) := fun i j h =>
    Fin.castLE_injective (show m-n ≤ m+b by omega) (Prod.ext_iff.mp h).1
  refine ⟨?_, by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]⟩
  intro e he f hf
  obtain ⟨i, -, rfl⟩ := mem_image.mp he
  obtain ⟨j, -, rfl⟩ := mem_image.mp hf
  simp only [Fin.castLE_inj]

/-- The bad event on the free sets. -/
def SBad {ι : Type} (I : Finset ι) (J L : ι → Finset (Fin (m+b) × Fin m))
    (𝒰 : Finset (Finset (Fin (m+b) × Fin m))) (t : ℕ) (q : Finset (Fin (m+b)) × Finset (Fin m)) :
    Prop :=
  SampleBad I J L 𝒰 univ univ ((m:ℝ)/(2^51*t)) (50*t) ((n:ℝ)/2^14) (n+b) n q ∨
    ColBad I J univ univ ((m:ℝ)/(2^51*t)) (50*t) (n+b) q

/-- **`hLy` at the sampling good event.** -/
theorem hLy_sampling {ι : Type} (I : Finset ι) (J L : ι → Finset (Fin (m+b) × Fin m))
    (𝒰 : Finset (Finset (Fin (m+b) × Fin m))) {r t K k : ℕ}
    (ht : t = 6*(r+1)) (hI : I.card ≤ 2^r) (hn : 2^269*t^2 ≤ n) (hm : m = K*t*n)
    (hK : 2^64 ≤ K) (hK' : K ≤ 2^300) (hKn : 2^40*K*t ≤ n) (hb : b ≤ n)
    (hJ : ∀ i ∈ I, (J i ∩ univ ×ˢ univ).card ≤ 4096*t*m)
    (hL : ∀ i ∈ I, (L i ∩ univ ×ˢ univ).card ≤ 4096*t*m)
    (hrow : ∀ i ∈ I, ∀ x ∈ (univ : Finset (Fin (m+b))),
      ((TheoremP.Light.nbr (L i) x univ).card : ℝ) ≤ (m:ℝ)/(2^50*t))
    (hcol : ∀ i ∈ I, ∀ y ∈ (univ : Finset (Fin m)),
      ((nbc (L i) y univ).card : ℝ) ≤ (m:ℝ)/(2^50*t))
    (hk : k = 2^20*t) (hU : 𝒰.card ≤ (2^r+1)^(k+1)) :
    let hnm : n ≤ m := by
      rw [hm]; calc n = 1*1*n := by ring
        _ ≤ K*t*n := Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_trans Nat.one_le_two_pow hK)
          (by omega))
    (goodΩ hnm (SBad (n := n) I J L 𝒰 t)).Nonempty ∧
      ((layer (m+b) m (m-n)).card : ℝ) ≤ 2 * (goodΩ hnm (SBad (n := n) I J L 𝒰 t)).card := by
  intro hnm
  refine hLy_of_prob hnm _ (layer_nonempty hnm) ?_
  have e1 : m+b-(m-n) = n+b := by omega
  have e2 : m-(m-n) = n := by omega
  rw [e1, e2]
  have hX : (univ : Finset (Fin (m+b))).card = m+b := by simp
  have hY : (univ : Finset (Fin m)).card = m := by simp
  have h := sample_bad_both64 I J L 𝒰 univ univ (a := n+b) ht hI hn hm hK hK' hKn hY
    (by rw [hX]; omega) (by rw [hX, hm]; nlinarith [hnm]) (by omega) (by omega)
    (by rw [hX]; nlinarith) hJ hL hrow hcol hk hU (by rw [hX]; omega) (by rw [hY, hm]; nlinarith [hnm])
  exact h.trans (by norm_num)

end TheoremP.Mobius.Stage
