module

public import TheoremP.D9H2Top
public import TheoremP.D9ChildLit

@[expose] public section

/-!
# H2 at the text's regime (port item 2)

`h2_top_regime`: `h2_top` with the numeric side conditions discharged at the text's regime
(MixedSwitching.md at fc40ea4, l. 7: `S = 2^r`, `t = 6(r+1)`, `k = 2^20 t`, `M = K t n`) and
the D9 parameter table (`H = 2k`, `D = 10k = 6k + 2H`, seeds of size `< 2k`, `n′ = n`):

* the families: `ι = Fin (5·2^r + 2)` (`OddFamL` of `D9ChildLit`: `OddFam` of a list of
  fan-in `≤ S` plus the `[diffTerm J_i]` families), `hI` by `hsmall_regime`;
* the board: `b = p^a` with `a = clog_p (2^42 (r+1))` (so `2^42 (r+1) ≤ b < p·2^42 (r+1)`),
  `η = 1`, `n = 2(16384 b)^2`, `m = K t n`; `Sz = S = 2^r`;
* the word alphabet: `N₂ = 2n`, `L = ⌊n/4096⌋`, `A = n/4096`.

Left as hypotheses: `hsat`, `hwords`, `hinj`, `hlink`, `hrest` (as in `h2_top`), and two
inputs that are not numeric constants:

* `hLy` — the good event `Ω` has at least half the layer (`|layer| ≤ 2|Ω|`; sampling seat);
* `hK` — `2^14 ≤ K` (the text's "sufficiently large absolute integer K"; `hA` needs
  `16384 n ≤ m`).

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF

/-- `65536·log(2x) ≤ x` once `2^35 ≤ x`. -/
lemma log_tail_bound {x : ℝ} (hx : 2^35 ≤ x) : 65536 * Real.log (2 * x) ≤ x := by
  have hx0 : 0 < x := by linarith [show (0:ℝ) < 2^35 by norm_num]
  set y := Real.sqrt (2 * x) with hy
  have hy0 : 0 < y := Real.sqrt_pos.mpr (by linarith)
  have hyy : y * y = 2 * x := Real.mul_self_sqrt (by linarith)
  have hlog : Real.log (2 * x) = 2 * Real.log y := by
    rw [← hyy, Real.log_mul hy0.ne' hy0.ne']; ring
  have hl := Real.log_le_sub_one_of_pos hy0
  have hy18 : (2:ℝ)^18 ≤ y := by
    rw [hy, Real.le_sqrt (by norm_num) (by linarith)]
    nlinarith
  rw [hlog]
  nlinarith

/-- `log(2(2^r + 1)) ≤ r + 2`. -/
lemma log_size_bound (r : ℕ) : Real.log (2 * (((2^r : ℕ) : ℝ) + 1)) ≤ r + 2 := by
  have h1 : 2 * (((2^r : ℕ) : ℝ) + 1) ≤ 2^(r+2) := by
    push_cast
    have : (1:ℝ) ≤ 2^r := one_le_pow₀ (by norm_num)
    rw [pow_add]; nlinarith
  have hpos : 0 < 2 * (((2^r : ℕ) : ℝ) + 1) := by positivity
  calc Real.log (2 * (((2^r : ℕ) : ℝ) + 1)) ≤ Real.log (2^(r+2)) := Real.log_le_log hpos h1
    _ = (r+2) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
    _ ≤ (r+2) * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := Real.log_two_lt_d9; linarith
    _ = r + 2 := by ring

set_option maxHeartbeats 4000000 in
/-- **H2 at the text's regime.** -/
theorem h2_top_regime (r p K : ℕ) [Fact p.Prime] {m n b k : ℕ}
    (hk : k = 2^20 * (6*(r+1)))
    (hb : b = p ^ Nat.clog p (2^42 * (r+1))) (hn : n = 2*(16384*b)^2)
    (hm : m = K * (6*(r+1)) * n) (hK : 2^14 ≤ K)
    (Ω : Finset (Restriction (m+b) m (n+b) n)) (hΩ : Ω.Nonempty)
    (hLy : ((layer (m+b) m (m-n)).card : ℝ) ≤ 2 * Ω.card)
    (F : Fin (5 * 2^r + 2) → Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (bit : Fin (5 * 2^r + 2) → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)
    (tagRest : Fin (5 * 2^r + 2) → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) →
      E (n+b) n → Fin 4 × Bool)
    (hrest : ∀ i ρ T e, (tagRest i ρ T e).1 ≠ 0)
    (Wp : Fin (5 * 2^r + 2) → ∀ j, WordParams (Restriction (m+b) m (n+b) n) (n+b) n j (2*n)
      (n/4096))
    (hsat : ∀ i, ∀ x : Σ _ : Restriction (m+b) m (n+b) n, Finset (E (n+b) n),
      x.2 ∈ supportFamily n b (2*k) k (10*k) (F i x.1) (query x.1) (sat x.1) →
      ∀ d ∈ slotsAux (F i x.1) (supWit (2*k) k (10*k) (F i) query sat x).log.reverse ∅ ∅,
      (n:ℝ) ≤ (d.1.card : ℝ) ∧ ((d.1 ∩ d.2.1).card : ℝ) < (n:ℝ)/4 ∧ ((d.1 ∩ d.2.2).card : ℝ) < (n:ℝ)/4)
    (hwords : ∀ i ∈ (univ : Finset (Fin (5 * 2^r + 2))), ∀ j, ∀ y ∈
      (Ω.sigma fun ρ => (supportFamily n b (2*k) k (10*k) (F i ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        (fun x => transcripts CState.opts CState.next
          (s₀U (F i) (supWit (2*k) k (10*k) (F i) query sat) x).slots.length
          (s₀U (F i) (supWit (2*k) k (10*k) (F i) query sat) x)),
      mkWord (TreeSide.ofLog (fun ρ _ => F i ρ)
          (fun ρ T => (supWit (2*k) k (10*k) (F i) query sat ⟨ρ, T⟩).log)
          (fun ρ T => (supWit (2*k) k (10*k) (F i) query sat ⟨ρ, T⟩).used₀) (bit i) (tagRest i))
        (Wp i j) y ∈ Deferred.words j (2*n) (n/4096))
    (hinj : ∀ i ∈ (univ : Finset (Fin (5 * 2^r + 2))), ∀ j, Set.InjOn
      (fun y => enc (EncData.ofRestriction
          (fun ρ T => centersAux (supWit (2*k) k (10*k) (F i) query sat ⟨ρ, T⟩).log.reverse)
          (mkWord (TreeSide.ofLog (fun ρ _ => F i ρ)
            (fun ρ T => (supWit (2*k) k (10*k) (F i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*k) k (10*k) (F i) query sat ⟨ρ, T⟩).used₀) (bit i) (tagRest i))
            (Wp i j)))
        (TreeSide.ofLog (fun ρ _ => F i ρ)
            (fun ρ T => (supWit (2*k) k (10*k) (F i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*k) k (10*k) (F i) query sat ⟨ρ, T⟩).used₀) (bit i) (tagRest i)) y)
      ↑((Ω.sigma fun ρ => (supportFamily n b (2*k) k (10*k) (F i ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        fun x => transcripts CState.opts CState.next
          (s₀U (F i) (supWit (2*k) k (10*k) (F i) query sat) x).slots.length
          (s₀U (F i) (supWit (2*k) k (10*k) (F i) query sat) x)))
    (Js : Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (hlink : ∀ ρ ∈ Ω, ∀ fam, Leaves.OddFamL (Js ρ) fam → ∃ i, F i ρ = fam) :
    ∃ ρ ∈ Ω, ∃ K h κ : ℕ, K+10*k ≤ n ∧ 100000*(2^r+1)^6*κ ≤ h ∧
      ∀ {σ : Type} (S : System p σ (Alg (ZMod p) (n+b) n)) (x : E (n+b) n → σ),
        EdgeMap S x → (∀ s, S.A s = A (ZMod p) (K+s)) → (∀ s, S.R s = R (ZMod p) (K+s)) →
        Control S (10*k) 1 h κ ∧ ∃ W Y T, GoodWindow S (10*k) 1 h W Y ∧ T ≤ W ∧ T ≤ S.A 0 ∧
          100*gap W T ≤ h ∧
          ∀ v ∈ T, ∀ fam, Leaves.OddFamL (Js ρ) fam →
            Leaves.H2mid S x v k (query ρ) (sat ρ) fam (2*k) := by
  -- the numbers
  have hI : 128000 * (univ : Finset (Fin (5 * 2^r + 2))).card ≤ 4^k := by
    rw [card_univ, Fintype.card_fin, hk]; exact hsmall_regime le_rfl
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hbX : 4398046511104 * (r+1) ≤ b := by
    have := Nat.le_pow_clog hp1 (2^42 * (r+1))
    rw [← hb] at this; norm_num at this; exact this
  have hk' : k = 6291456 * (r+1) := by rw [hk]; ring
  clear hk
  have hb1 : 1 ≤ b := by omega
  have hbn : b ≤ n := by
    rw [hn, mul_pow]
    calc b ≤ b^2 := Nat.le_self_pow two_ne_zero b
      _ ≤ 16384^2 * b^2 := Nat.le_mul_of_pos_left _ (by norm_num)
      _ ≤ 2 * (16384^2 * b^2) := Nat.le_mul_of_pos_left _ (by norm_num)
  have hn0 : 0 < n := by omega
  have hk9 : 9 ≤ k := by rw [hk']; omega
  have hmn : 16384 * n ≤ m := by
    rw [hm]
    calc 16384 * n ≤ K * n := Nat.mul_le_mul_right _ (by simpa using hK)
      _ ≤ K * (6*(r+1)) * n := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
  have hnR : (0:ℝ) < n := by exact_mod_cast hn0
  refine h2_top_fam (univ : Finset (Fin (5 * 2^r + 2))) Ω hΩ k (2*k) (2*k) (10*k) hk9
    hI
    F query sat (n:ℝ) (by exact_mod_cast (show 3 ≤ n by omega))
    (by exact_mod_cast (show 12 * (10*k) ≤ n by omega))
    (2*n) (n/4096) (Aw := (n:ℝ)/4096) hn0 (by positivity)
    (by rw [show 3 * ((n:ℝ)/4096) / n = 3/4096 by field_simp])
    (by push_cast; rw [show 2 * (n:ℝ) * (3 / n) = 6 by field_simp; ring])
    (by
      have h1 : ((n/4096 : ℕ) : ℝ) ≤ (n:ℝ)/4096 := by
        rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self n 4096
      calc ((n/4096 : ℕ) : ℝ) * (3/n) ≤ (n:ℝ)/4096 * (3/n) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 3/4096 := by field_simp)
    hbn (by omega)
    (by
      have : (16384 * n : ℝ) ≤ m := by exact_mod_cast hmn
      rw [show 4 * (n:ℝ)^2 = 16384 * n * (n/4096) by ring]
      exact mul_le_mul_of_nonneg_right this (by positivity))
    hLy bit tagRest hrest Wp hsat hwords hinj p (Nat.clog p (2^42 * (r+1))) 1 (2^r)
    le_rfl (by omega) (by rw [← hb]; omega)
    (by
      rw [← hb]
      have : (2:ℝ)^35 ≤ ((b:ℕ):ℝ) := by
        have : 2^35 ≤ b := by norm_num; omega
        exact_mod_cast this
      simpa using log_tail_bound this)
    (by
      rw [← hb]
      have h1 := log_size_bound r
      have h2 : 65536 * ((r:ℝ) + 2) ≤ b := by
        have : 65536 * (r + 2) ≤ b := by omega
        exact_mod_cast this
      push_cast at h1 ⊢
      nlinarith)
    hb (by rw [hn]; ring) rfl (by omega) (fun ρ => Leaves.OddFamL (Js ρ))
    (fun ρ hρ fam hf => by
      obtain ⟨i, hi⟩ := hlink ρ hρ fam hf
      exact ⟨i, mem_univ _, hi⟩)

end TheoremP.Mobius.Stage
