module

public import TheoremP.D9H2TopX
public import TheoremP.D9H2Regime
public import TheoremP.D9GoodSample

@[expose] public section

/-!
# H2 at the text's regime with the extended words and the sampling good event

`h2_top_regimeX`: `h2_top_famX` at MixedSwitching l. 7 (`S = 2^r`, `t = 6(r+1)`, `k = 2^20 t`,
`M = K t n`) and the D9 table (`H = 2k`, `D = 10k`, seeds `< 2k`, `n′ = n`), with

* the board: `b = p^a`, `a = clog_p(2^123 (r+1))` (so `n = 2(16384 b)^2 ≥ 2^269 t²`),
  `2^162 ≤ K ≤ 2^230`, `η = 1`, `Sz = 2^r`;
* the words: `wordsX` with `N₂ = 2n`, `L = ⌊n/4096⌋`, `Qw = 21·2^141·t ≥ Q₀ ≈ 2^145.33 t` (the text's per-answer cost with the unary class code, MS l.40, l.102, l.114; was 819200 t; the
  referee's value), `A = 4n/(K t)` (`hA` with equality), so `18 A Qw/n = 1512·2^141/K ≤ 3/4096` (needs `K ≥ 63·2^156`)
  (needs `K ≥ 2^36.3`);
* `Ω = goodΩ (SBad …)` (`D9GoodSample`): `hLy` and `Ω ≠ ∅` from `hLy_sampling`.

Left: `hsat`, `hwords`, `hinj`, `hlink`, `hrest`, and the circuit data of `hLy_sampling`
(`hIs`, `hJ`, `hL`, `hrow`, `hcol`, `hU`: the companion reader's `d9_main`).

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF

set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 600 in
/-- **H2 at the text's regime, extended words, `Ω` = the sampling good event.** -/
theorem h2_top_regimeX (r p K : ℕ) [Fact p.Prime] {m n b k : ℕ}
    (hk : k = 2^20 * (6*(r+1)))
    (hb : b = p ^ Nat.clog p (2^123 * (r+1))) (hn : n = 2*(16384*b)^2)
    (hm : m = K * (6*(r+1)) * n) (hK : 2^162 ≤ K) (hK' : K ≤ 2^230) (hnm : n ≤ m)
    -- the circuit data (companion reader's `d9_main`): terms, low parts, unions
    {ιs : Type} (Is : Finset ιs) (Jt Lt : ιs → Finset (Fin (m+b) × Fin m))
    (𝒰 : Finset (Finset (Fin (m+b) × Fin m))) (hIs : Is.card ≤ 2^r)
    (hJ : ∀ i ∈ Is, (Jt i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*m)
    (hL : ∀ i ∈ Is, (Lt i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*m)
    (hrow : ∀ i ∈ Is, ∀ x ∈ (univ : Finset (Fin (m+b))),
      ((TheoremP.Light.nbr (Lt i) x univ).card : ℝ) ≤ (m:ℝ)/(2^50*(6*(r+1) : ℕ)))
    (hcol : ∀ i ∈ Is, ∀ y ∈ (univ : Finset (Fin m)),
      ((TheoremP.Light.nbc (Lt i) y univ).card : ℝ) ≤ (m:ℝ)/(2^50*(6*(r+1) : ℕ)))
    (hU : 𝒰.card ≤ (2^r+1)^(k+1))
    (Ω : Finset (Restriction (m+b) m (n+b) n))
    (hΩ : Ω = goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1))))
    (F : Fin (5 * 2^r + 2) → Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (bit : Fin (5 * 2^r + 2) → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)
    (tagRest : Fin (5 * 2^r + 2) → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) →
      E (n+b) n → Fin 4 × Bool)
    (hrest : ∀ i ρ T e, (tagRest i ρ T e).1 ≠ 0)
    (Wp : Fin (5 * 2^r + 2) → ∀ j, WordParamsX (Restriction (m+b) m (n+b) n) (n+b) n j (2*n)
      (n/4096) (21 * 2^141 * (6*(r+1))))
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
      mkWordX (TreeSide.ofLog (fun ρ _ => F i ρ)
          (fun ρ T => (supWit (2*k) k (10*k) (F i) query sat ⟨ρ, T⟩).log)
          (fun ρ T => (supWit (2*k) k (10*k) (F i) query sat ⟨ρ, T⟩).used₀) (bit i) (tagRest i))
        (Wp i j) y ∈ wordsX j (2*n) (n/4096) (21 * 2^141 * (6*(r+1))))
    (hinj : ∀ i ∈ (univ : Finset (Fin (5 * 2^r + 2))), ∀ j, Set.InjOn
      (fun y => enc (EncData.ofRestriction
          (fun ρ T => centersAux (supWit (2*k) k (10*k) (F i) query sat ⟨ρ, T⟩).log.reverse)
          (mkWordX (TreeSide.ofLog (fun ρ _ => F i ρ)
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
  have hbX0 : 2^123 * (r+1) ≤ b := by
    have := Nat.le_pow_clog hp1 (2^123 * (r+1)); rw [← hb] at this; exact this
  have hn275 : 2^275 * (r+1)^2 ≤ n := by
    rw [hn]
    calc 2^275 * (r+1)^2 = 2 * (16384 * (2^123 * (r+1)))^2 := by ring
      _ ≤ 2 * (16384 * b)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (Nat.mul_le_mul_left _ hbX0) 2)
  have hr1 : 1 ≤ r + 1 := by omega
  have hrr : r + 1 ≤ (r+1)^2 := Nat.le_self_pow two_ne_zero _
  have hn269 : 2^269 * (6*(r+1))^2 ≤ n := by
    calc 2^269 * (6*(r+1))^2 = 36 * 2^269 * (r+1)^2 := by ring
      _ ≤ 2^275 * (r+1)^2 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ n := hn275
  have hKn : 2^40 * K * (6*(r+1)) ≤ n := by
    calc 2^40 * K * (6*(r+1)) ≤ 2^40 * 2^230 * (6*(r+1)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK')
      _ = 6 * 2^270 * (r+1) := by ring
      _ ≤ 2^275 * (r+1)^2 := Nat.mul_le_mul (by norm_num) hrr
      _ ≤ n := hn275
  have hbX : 4398046511104 * (r+1) ≤ b := le_trans (Nat.mul_le_mul_right _ (by norm_num)) hbX0
  have hk' : k = 6291456 * (r+1) := by rw [hk]; ring
  have hb1 : 1 ≤ b := by omega
  have hbn : b ≤ n := by
    rw [hn, mul_pow]
    calc b ≤ b^2 := Nat.le_self_pow two_ne_zero b
      _ ≤ 16384^2 * b^2 := Nat.le_mul_of_pos_left _ (by norm_num)
      _ ≤ 2 * (16384^2 * b^2) := Nat.le_mul_of_pos_left _ (by norm_num)
  have hn0 : 0 < n := by omega
  have hk9 : 9 ≤ k := by rw [hk']; omega
  have hnR : (0:ℝ) < n := by exact_mod_cast hn0
  have hK0 : (0:ℝ) < K := by
    have : 0 < K := lt_of_lt_of_le (by positivity) hK
    exact_mod_cast this
  have ht0 : (0:ℝ) < ((6*(r+1) : ℕ) : ℝ) := by positivity
  -- the good event
  obtain ⟨hΩne, hLy⟩ := hLy_sampling (n := n) (b := b) Is Jt Lt 𝒰 (r := r) (K := K) (k := k) rfl hIs
    hn269 hm (le_trans (by norm_num) hK) (le_trans hK' (by norm_num)) hKn hbn hJ hL hrow hcol (by rw [hk]) hU
  subst hΩ
  refine h2_top_famX (univ : Finset (Fin (5 * 2^r + 2))) _ hΩne k (2*k) (2*k) (10*k) hk9
    hI
    F query sat (n:ℝ) (by exact_mod_cast (show 3 ≤ n by omega))
    (by exact_mod_cast (show 12 * (10*k) ≤ n by omega))
    (2*n) (n/4096) (21 * 2^141 * (6*(r+1))) (Aw := 4 * (n:ℝ) * (1 + (b:ℝ)/m) / (K * ((6*(r+1) : ℕ) : ℝ)))
    hn0 (by positivity)
    (by push_cast; linarith)
    (by
      -- the column factor `1 + b/m` (columns use `(m+b)/deg`) and the unary class code
      have h63 : 63 * b ≤ m := by
        rw [hm]
        calc 63 * b ≤ 63 * n := by omega
          _ ≤ K * n := Nat.mul_le_mul_right _ (le_trans (by norm_num) hK)
          _ ≤ K * (6*(r+1)) * n := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
      have hm0 : (0:ℝ) < m := by
        have : 0 < m := by omega
        exact_mod_cast this
      have hbm : (b:ℝ)/m ≤ 1/63 := by
        rw [div_le_iff₀ hm0]
        have : ((63 * b : ℕ) : ℝ) ≤ m := by exact_mod_cast h63
        push_cast at this; linarith
      have hb0 : (0:ℝ) ≤ (b:ℝ)/m := by positivity
      have hK2 : (2^162:ℝ) ≤ K := by exact_mod_cast hK
      have hQ : (((21 * 2^141 * (6*(r+1)) : ℕ)) : ℝ) = 21 * 2^141 * ((6*(r+1) : ℕ) : ℝ) := by
        push_cast; ring
      rw [hQ, div_le_iff₀ hnR]
      rw [show 3 * (6 * (4 * (n:ℝ) * (1 + (b:ℝ)/m) / (K * ((6*(r+1) : ℕ) : ℝ))) *
          (21 * 2^141 * ((6*(r+1) : ℕ) : ℝ))) = 1512 * 2^141 * ((1 + (b:ℝ)/m) * n) / K by
        field_simp; ring]
      rw [div_le_iff₀ hK0]
      have h1 : (1 + (b:ℝ)/m) * n ≤ 64/63 * n := by nlinarith
      have h2 : (2:ℝ)^162 * n ≤ K * n := by nlinarith
      nlinarith)
    (by push_cast; rw [show 2 * (n:ℝ) * (3 / n) = 6 by field_simp; ring])
    (by
      have h1 : ((n/4096 : ℕ) : ℝ) ≤ (n:ℝ)/4096 := by
        rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self n 4096
      calc ((n/4096 : ℕ) : ℝ) * (3/n) ≤ (n:ℝ)/4096 * (3/n) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 3/4096 := by field_simp)
    hbn (by
      rw [hm]
      calc 2*n ≤ K * n := Nat.mul_le_mul_right _ (le_trans (by norm_num) hK)
        _ ≤ K * (6*(r+1)) * n := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega)))
    (by
      have hmR : (m:ℝ) = K * ((6*(r+1) : ℕ) : ℝ) * n := by rw [hm]; push_cast; ring
      have hm0 : (0:ℝ) < m := by rw [hmR]; positivity
      have hx : (m:ℝ) * (4 * (n:ℝ) * (1 + (b:ℝ)/m) / (K * ((6*(r+1) : ℕ) : ℝ))) =
          4 * (n:ℝ)^2 + 4 * n * b / (K * ((6*(r+1) : ℕ) : ℝ)) := by
        field_simp
        rw [hmR]; ring
      rw [hx]
      have : (0:ℝ) ≤ 4 * n * b / (K * ((6*(r+1) : ℕ) : ℝ)) := by positivity
      linarith)
    hLy bit tagRest hrest Wp hsat hwords hinj p (Nat.clog p (2^123 * (r+1))) 1 (2^r)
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
