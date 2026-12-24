module

public import TheoremP.D9H2RegimeX
public import TheoremP.D9Assembly

@[expose] public section

/-!
# H2 at the assembly's window (`D = 16Δ`, `η = LC·R^(d−2)`)

Prior art checked (22 Dec, 23:40 UTC): `h2_top_regimeX` (D9H2RegimeX) runs `h2_top_famX` at
`D = 10k`, `η = 1`, `b = p^clog(2^123(r+1))`; `GoodWindow` and `Control` are not monotone in
`(D, η)`, so that statement cannot feed `D9Assembly.assembly_values`, which needs them at
`D = 16Δ`, `η = LC·R^(d−2)`.  `NetConstants.functional_parameters` discharges Bridge's numeric
hypotheses at `L = 2^30(p−1)`, not at `LC = 2^40(p−1)`.  No window-level restatement exists on
main.  `h2_top_regimeX` is kept unchanged.

The text: MixedTransfer (MT) at f91ee2dc l. 12: "Set `η = LR^{d−2}`, `Δ = Rη`, `D = 16Δ`, `b`
the least power of `p` at least `2^30(d+1)Δ`, and `n = 2^29 b² η⁴`" (with `L = 2^40(p−1)`).
MixedSwitching (MS) l. 7 asks only `n ≥ 2^269 t²`, `log n = O_{p,d}(log t)`, `b = o(n)`: a
lower bound, so `n` growing with `Δ` is the text's own choice, and the numbers close
(`n ≥ 2^329 t²`; `2M = O(t^{6d−9})`, MT l. 97–99).

* `window_numbers`: the numbers at the window.
* `count_window`: `128000·2^r·(5·2^r+2) ≤ 4^k`.
* `h2_top_window`: `h2_top_famX` with families `γ × Fin (5·2^r+2)` (`|γ| ≤ 2^r`), `k = 2^20 t`,
  `H = ks = 2k`, `D = 16Δ`, `η = LC·R^(d−2)`, `Sz = 2^r`, the words of `h2_top_regimeX`, and
  `Ω = goodΩ (SBad …)`; its `Control`/`GoodWindow` are exactly `assembly_values`'s.

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
22 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF
  TheoremP.Graded.D9Assembly

/-- `log x ≤ C` for `x ≤ 2^C`. -/
theorem log_le_of_pow {x C : ℕ} (hx : 0 < x) (h : x ≤ 2^C) :
    Real.log (x : ℝ) ≤ (C : ℝ) := by
  have hx' : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have h' : (x : ℝ) ≤ (2:ℝ)^C := by exact_mod_cast h
  calc
    _ ≤ Real.log ((2:ℝ)^C) := Real.log_le_log hx' h'
    _ = (C:ℝ)*Real.log 2 := Real.log_pow _ _
    _ ≤ (C:ℝ)*1 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)).trans (by norm_num)
    _ = _ := mul_one _

/-- The count over `γ × Fin (5·2^r+2)` with `|γ| ≤ 2^r`. -/
theorem count_window (r : ℕ) {k : ℕ} (hk : k = 2^20 * (6*(r+1))) :
    128000 * (2^r * (5 * 2^r + 2)) ≤ 4^k := by
  have h4 : (4:ℕ)^r = 2^r * 2^r := by rw [← mul_pow]; norm_num
  have h1 : 1 ≤ 2^r := Nat.one_le_two_pow
  have hkr : r + 10 ≤ k := by rw [hk]; omega
  calc 128000 * (2^r * (5 * 2^r + 2)) ≤ 4^10 * 4^r := by rw [h4]; nlinarith
    _ = 4^(r+10) := by rw [← pow_add, add_comm]
    _ ≤ 4^k := Nat.pow_le_pow_right (by norm_num) hkr

set_option maxHeartbeats 1600000 in
set_option exponentiation.threshold 600 in
/-- **The numbers at the assembly's window** (MT l. 12): `b` the least power of `p` at least
`2^30 (d+1) Δ`, `n = 2^29 b² η⁴`. Bridge's tail conditions (`hB`, `hlog`, `hS`) hold, and
`n ≥ 2^329 t²` (MS l. 7 needs `2^269 t²`). -/
theorem window_numbers (p : ℕ) [Fact p.Prime] {d r t η Δ b n : ℕ} (hd : 2 ≤ d)
    (ht : t = 6*(r+1)) (hη : η = LC p * (rate p t)^(d-2)) (hΔ : Δ = LC p * (rate p t)^(d-1))
    (hb : b = p ^ Nat.clog p (2^30*(d+1)*Δ)) (hn : n = 2*(16384*b*η^2)^2) :
    2^30*(d+1)*Δ ≤ b ∧ 1 ≤ η ∧ η ≤ Δ ∧ 2^40 * t ≤ Δ ∧ 65536*(16*Δ) ≤ b ∧
    65536*(η:ℝ)*Real.log (2*((b : ℕ) : ℝ)) ≤ ((b : ℕ) : ℝ) ∧
    65536*(η:ℝ)*Real.log (2*(((2^r:ℕ):ℝ)+1)) ≤ ((b : ℕ) : ℝ) ∧
    2^329 * t^2 ≤ n ∧ b ≤ n := by
  set R := rate p t with hRdef
  set C := (d+1)*R with hCdef
  have hp := (Fact.out : p.Prime).two_le
  have hp1 : 0 < p - 1 := by omega
  have ht1 : 1 ≤ t := by omega
  have hR : 0 < R := positive ht1 p
  have hRt : t ≤ R := Nat.le_mul_of_pos_right _ hp1
  have hRp : p-1 ≤ R := Nat.le_mul_of_pos_left _ ht1
  have hCR : R ≤ C := Nat.le_mul_of_pos_left _ (by omega : 0<d+1)
  have hCd : d+1 ≤ C := Nat.le_mul_of_pos_right _ hR
  have hL1 : 2^40 ≤ LC p := by unfold LC; exact Nat.le_mul_of_pos_right _ hp1
  have hη1 : 2^40 ≤ η := by
    rw [hη]; exact le_trans hL1 (Nat.le_mul_of_pos_right _ (pow_pos hR _))
  have hΔ' : Δ = η*R := by
    rw [hΔ, hη, mul_assoc, ← pow_succ, show d-2+1=d-1 by omega]
  have hΔ1 : 2^40*t ≤ Δ := by rw [hΔ']; exact Nat.mul_le_mul hη1 hRt
  have hηΔ : η ≤ Δ := by rw [hΔ']; exact Nat.le_mul_of_pos_right _ hR
  set X := 2^30*(d+1)*Δ with hX
  have hX1 : 1 < X := by
    have : 1 ≤ Δ := by omega
    have : 2^30 ≤ 2^30*(d+1) := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith
  have hlo : X ≤ b := by rw [hb]; exact Nat.le_pow_clog (by omega) X
  have hhi : b < p * X := by
    have h1 := Nat.pow_pred_clog_lt_self (by omega : 1 < p) hX1
    have h0 : Nat.clog p X ≠ 0 := by
      intro h0; have := Nat.le_pow_clog (by omega : 1 < p) X; rw [h0, pow_zero] at this; omega
    rw [hb, ← Nat.succ_pred_eq_of_ne_zero h0, pow_succ, mul_comm]
    exact Nat.mul_lt_mul_of_pos_left h1 (by omega)
  have hM2 : 2^30*((d+1)*Δ) ≤ X := by rw [hX, mul_assoc]
  have hB : 65536*(16*Δ) ≤ b := by
    have : 2^30*Δ ≤ X := by rw [hX, mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
    omega
  have hbn : b ≤ n := by
    rw [hn]
    have hη0 : 1 ≤ η^2 := Nat.one_le_pow _ _ (by omega)
    calc b ≤ 16384*b*η^2 := by nlinarith
      _ ≤ (16384*b*η^2)^2 := Nat.le_self_pow two_ne_zero _
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by norm_num)
  refine ⟨hlo, by omega, hηΔ, hΔ1, hB, ?_, ?_, ?_, hbn⟩
  · have hC2 : C < 2^C := Nat.lt_two_pow_self
    have hpow : Δ ≤ 2^(40+C+C) := by
      rw [hΔ, pow_add, pow_add]
      refine Nat.mul_le_mul ?_ ?_
      · unfold LC; exact Nat.mul_le_mul_left _ (by omega)
      calc
        (rate p t)^(d-1) ≤ (2^R)^(d-1) :=
          Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=R)).le _
        _ = 2^((d-1)*R) := by rw [Nat.mul_comm (d-1) R, pow_mul]
        _ ≤ 2^C := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega : d-1 ≤ d+1))
    have harg : 2*b ≤ 2^(35*C) := by
      calc
        _ ≤ 2*(p*X) := Nat.mul_le_mul_left _ hhi.le
        _ ≤ 2^1*(2^C*(2^30*2^C*2^(40+C+C))) :=
          Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul (by omega)
            (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) hpow))
        _ ≤ 2^(35*C) := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
          exact Nat.pow_le_pow_right (by decide) (by omega)
    have hlog := log_le_of_pow (by omega : 0 < 2*b) harg
    push_cast at hlog ⊢
    have hroom : 65536*η*(35*C) ≤ b := by
      apply le_trans _ hlo
      apply le_trans _ hM2
      rw [hΔ', hCdef]
      ring_nf
      omega
    exact le_trans (mul_le_mul_of_nonneg_left hlog (by positivity)) (by exact_mod_cast hroom)
  · have harg : 2*(2^r+1) ≤ 2^(r+2) := by
      have h1 : 0 < (2:ℕ)^r := by positivity
      rw [pow_add]
      omega
    have hlog := log_le_of_pow (by positivity) harg
    push_cast at hlog ⊢
    have hroom : 65536*η*(r+2) ≤ b := by
      calc
        _ ≤ 65536*η*R := Nat.mul_le_mul_left _ (by omega)
        _ ≤ b := by
          rw [mul_assoc, ← hΔ']
          have : Δ ≤ X := by rw [hX]; exact Nat.le_mul_of_pos_left _ (by positivity)
          omega
    exact le_trans (mul_le_mul_of_nonneg_left hlog (by positivity)) (by exact_mod_cast hroom)
  · have hb70 : 2^70*t ≤ b := by
      have : 2^30*Δ ≤ X := by rw [hX, mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
      omega
    have hbase : 2^164*t ≤ 16384*b*η^2 := by
      calc
        _ = 16384*(2^70*t)*(2^40)^2 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hb70) (Nat.pow_le_pow_left hη1 _)
    rw [hn]
    calc
      _ ≤ 2 * (2^164*t)^2 := by ring_nf; omega
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase 2)


set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 600 in
/-- **H2 at the assembly's window** (`D = 16Δ`, `η = LC·R^(d−2)`; MT l. 12), extended words,
`Ω` = the sampling good event, families `γ × Fin (5·2^r+2)`. -/
theorem h2_top_window (r p K d : ℕ) [Fact p.Prime] {m n b k η Δ : ℕ}
    (hk : k = 2^20 * (6*(r+1))) (hd : 2 ≤ d)
    (hη : η = LC p * (rate p (6*(r+1)))^(d-2)) (hΔ : Δ = LC p * (rate p (6*(r+1)))^(d-1))
    (hb : b = p ^ Nat.clog p (2^30*(d+1)*Δ)) (hn : n = 2*(16384*b*η^2)^2)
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
    {γ : Type} [Fintype γ] (hγ : Fintype.card γ ≤ 2^r)
    (Ω : Finset (Restriction (m+b) m (n+b) n))
    (hΩ : Ω = goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1))))
    (F : γ × Fin (5 * 2^r + 2) → Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (bit : γ × Fin (5 * 2^r + 2) → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)
    (tagRest : γ × Fin (5 * 2^r + 2) → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) →
      E (n+b) n → Fin 4 × Bool)
    (hrest : ∀ i ρ T e, (tagRest i ρ T e).1 ≠ 0)
    (Wp : γ × Fin (5 * 2^r + 2) → ∀ j, WordParamsX (Restriction (m+b) m (n+b) n) (n+b) n j (2*n)
      (n/4096) (21 * 2^141 * (6*(r+1))))
    (hsat : ∀ i, ∀ x : Σ _ : Restriction (m+b) m (n+b) n, Finset (E (n+b) n),
      x.2 ∈ supportFamily n b (2*k) k (16*Δ) (F i x.1) (query x.1) (sat x.1) →
      ∀ d ∈ slotsAux (F i x.1) (supWit (2*k) k (16*Δ) (F i) query sat x).log.reverse ∅ ∅,
      (n:ℝ) ≤ (d.1.card : ℝ) ∧ ((d.1 ∩ d.2.1).card : ℝ) < (n:ℝ)/4 ∧ ((d.1 ∩ d.2.2).card : ℝ) < (n:ℝ)/4)
    (hwords : ∀ i ∈ (univ : Finset (γ × Fin (5 * 2^r + 2))), ∀ j, ∀ y ∈
      (Ω.sigma fun ρ => (supportFamily n b (2*k) k (16*Δ) (F i ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        (fun x => transcripts CState.opts CState.next
          (s₀U (F i) (supWit (2*k) k (16*Δ) (F i) query sat) x).slots.length
          (s₀U (F i) (supWit (2*k) k (16*Δ) (F i) query sat) x)),
      mkWordX (TreeSide.ofLog (fun ρ _ => F i ρ)
          (fun ρ T => (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).log)
          (fun ρ T => (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).used₀) (bit i) (tagRest i))
        (Wp i j) y ∈ wordsX j (2*n) (n/4096) (21 * 2^141 * (6*(r+1))))
    (hinj : ∀ i ∈ (univ : Finset (γ × Fin (5 * 2^r + 2))), ∀ j, Set.InjOn
      (fun y => enc (EncData.ofRestriction
          (fun ρ T => centersAux (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).log.reverse)
          (mkWordX (TreeSide.ofLog (fun ρ _ => F i ρ)
            (fun ρ T => (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).used₀) (bit i) (tagRest i))
            (Wp i j)))
        (TreeSide.ofLog (fun ρ _ => F i ρ)
            (fun ρ T => (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).used₀) (bit i) (tagRest i)) y)
      ↑((Ω.sigma fun ρ => (supportFamily n b (2*k) k (16*Δ) (F i ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        fun x => transcripts CState.opts CState.next
          (s₀U (F i) (supWit (2*k) k (16*Δ) (F i) query sat) x).slots.length
          (s₀U (F i) (supWit (2*k) k (16*Δ) (F i) query sat) x)))
    (Js : γ → Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (hlink : ∀ g, ∀ ρ ∈ Ω, ∀ fam, Leaves.OddFamL (Js g ρ) fam → ∃ i, F (g, i) ρ = fam) :
    ∃ ρ ∈ Ω, ∃ K h κ : ℕ, K+16*Δ ≤ n ∧ 100000*(2^r+1)^6*κ ≤ h ∧
      ∀ {σ : Type} (S : System p σ (Alg (ZMod p) (n+b) n)) (x : E (n+b) n → σ),
        EdgeMap S x → (∀ s, S.A s = A (ZMod p) (K+s)) → (∀ s, S.R s = R (ZMod p) (K+s)) →
        Control S (16*Δ) η h κ ∧ ∃ W Y T, GoodWindow S (16*Δ) η h W Y ∧ T ≤ W ∧ T ≤ S.A 0 ∧
          100*gap W T ≤ h ∧
          ∀ v ∈ T, ∀ g fam, Leaves.OddFamL (Js g ρ) fam →
            Leaves.H2mid S x v k (query ρ) (sat ρ) fam (2*k) := by
  -- the numbers
  have hI : 128000 * (univ : Finset (γ × Fin (5 * 2^r + 2))).card ≤ 4^k := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fin]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hγ)) (count_window r hk)
  obtain ⟨hX, hη1, hηΔ, hΔt, hB, hlog, hS, hn329, hbn⟩ :=
    window_numbers p (r := r) hd rfl hη hΔ hb hn
  have hr1 : 1 ≤ r + 1 := by omega
  have ht2 : 6*(r+1) ≤ (6*(r+1))^2 := Nat.le_self_pow two_ne_zero _
  have hn269 : 2^269 * (6*(r+1))^2 ≤ n :=
    le_trans (Nat.mul_le_mul_right _ (by norm_num)) hn329
  have hKn : 2^40 * K * (6*(r+1)) ≤ n := by
    calc 2^40 * K * (6*(r+1)) ≤ 2^40 * 2^230 * (6*(r+1)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK')
      _ ≤ 2^329 * (6*(r+1))^2 := Nat.mul_le_mul (by norm_num) ht2
      _ ≤ n := hn329
  have hk9 : 9 ≤ k := by rw [hk]; omega
  have hkΔ : k ≤ Δ := by rw [hk]; omega
  have hn0 : 0 < n := by omega
  have hnR : (0:ℝ) < n := by exact_mod_cast hn0
  have hK0 : (0:ℝ) < K := by
    have : 0 < K := lt_of_lt_of_le (by positivity) hK
    exact_mod_cast this
  have ht0 : (0:ℝ) < ((6*(r+1) : ℕ) : ℝ) := by positivity
  -- the good event
  obtain ⟨hΩne, hLy⟩ := hLy_sampling (n := n) (b := b) Is Jt Lt 𝒰 (r := r) (K := K) (k := k) rfl hIs
    hn269 hm (le_trans (by norm_num) hK) (le_trans hK' (by norm_num)) hKn hbn hJ hL hrow hcol (by rw [hk]) hU
  subst hΩ
  refine h2_top_famX (univ : Finset (γ × Fin (5 * 2^r + 2))) _ hΩne k (2*k) (2*k) (16*Δ) hk9
    hI
    F query sat (n:ℝ) (by exact_mod_cast (show 3 ≤ n by omega))
    (by exact_mod_cast (show 12 * (16*Δ) ≤ n by omega))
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
    hLy bit tagRest hrest Wp hsat hwords hinj p (Nat.clog p (2^30*(d+1)*Δ)) η (2^r)
    hη1 (by omega) (by rw [← hb]; omega) (by rw [← hb]; exact hlog) (by rw [← hb]; exact hS)
    hb hn rfl (by omega) (fun ρ fam => ∃ g, Leaves.OddFamL (Js g ρ) fam)
    (fun ρ hρ fam ⟨g, hf⟩ => by
      obtain ⟨i, hi⟩ := hlink g ρ hρ fam hf
      exact ⟨(g, i), mem_univ _, hi⟩) |>.imp fun ρ ⟨hρ, K, h, κ, h1, h2, rest⟩ =>
      ⟨hρ, K, h, κ, h1, h2, fun S x hx ha hr => by
        obtain ⟨hc, W, Y, T, win, a1, a2, a3, hT⟩ := rest S x hx ha hr
        exact ⟨hc, W, Y, T, win, a1, a2, a3, fun v hv g fam hf => hT v hv fam ⟨g, hf⟩⟩⟩

end TheoremP.Mobius.Stage
