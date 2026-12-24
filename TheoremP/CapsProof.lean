module

public import TheoremP.Layers
public import TheoremP.Section
public import TheoremP.EvalNumbers
public import TheoremP.EvalAlgebra

@[expose] public section

/-!
# Izgarshev §6 (caps, paper Proposition 5.3) proved from Theorem 4.1 and Proposition 5.1

* `qDim_eq_sum`: `dim I_{s,t} = ∑_{j ≤ s} layerDim j t` (the layers telescope).
* `caps_finite` (paper Prop. 5.3, parametric form): for `B = p^a`, `τ > 0`, `D + L ≤ B − 1`,
  `D + L < s₀ = 2(B − 1)`, and a board size `n` whose tilted bad mass is at most `ε` times
  the tilted mass with `(n+1)ε + e^{−τL} < 1`: with `K` maximising `e^{−τk}H(k)` and
  `t* = K + D`, we get `t* ≤ n`, `dim I_{s,t*} ≥ H(s) − δH*`, `dim ker ι_s ≤ δH*`
  (`K ≤ s ≤ t*`) and `dim Q_{t*} ≤ e^{τD}H*`, with `δ = e^{−τL} + (n+1)e^{τD}ε`.
  From `layer_upper` (Theorem 4.1(a)) and `layer_lower` (Theorem 4.1(b)) only.
* `caps_of_cited`: the asymptotic statement `Caps` from `CitedInputs`
  (Plancherel with our parameters, then `caps_finite` and `eventually_caps`).

Written by the Lean thread "Formalize Theorem P's evaluation in Lean" (account 3), 21 Dec 2026.
-/

noncomputable section
namespace TheoremP
open Matching Module Classical Finset

lemma qDim_add_finrank_R (p m n s t : ℕ) [Fact p.Prime] :
    qDim p m n s t + finrank (ZMod p) ↥(R (ZMod p) (m := m) (n := n) t) =
      finrank (ZMod p) ↥(A (ZMod p) (m := m) (n := n) s ⊔ R (ZMod p) t) := by
  have h1 := finrank_map_mkQ_add (A (ZMod p) (m := m) (n := n) s) (R (ZMod p) t)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq
    (A (ZMod p) (m := m) (n := n) s) (R (ZMod p) t)
  unfold qDim; omega

lemma qDim_eq_sum (p m n t : ℕ) [Fact p.Prime] :
    ∀ s, qDim p m n s t = ∑ j ∈ range (s + 1), layerDim p m n j t
  | 0 => by
    have := qDim_add_finrank_R p m n 0 t
    simp only [zero_add, range_one, sum_singleton, layerDim, if_true]; omega
  | s + 1 => by
    rw [sum_range_succ, ← qDim_eq_sum p m n t s]
    have h1 := qDim_add_finrank_R p m n s t
    have h2 := qDim_add_finrank_R p m n (s + 1) t
    have hm : finrank (ZMod p) ↥(A (ZMod p) (m := m) (n := n) s ⊔ R (ZMod p) t) ≤
        finrank (ZMod p) ↥(A (ZMod p) (m := m) (n := n) (s + 1) ⊔ R (ZMod p) t) :=
      Submodule.finrank_mono (sup_le_sup_right (A_mono (Nat.le_succ s)) _)
    simp only [layerDim, Nat.add_one_ne_zero, if_false, Nat.add_one_sub_one]; omega

lemma hGood_le_h (n B s₀ j : ℕ) : hGood n B s₀ j ≤ h n B j := by
  unfold hGood h
  refine sum_le_sum fun q _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (by omega) h2
  · exact Nat.zero_le _
  · exact le_rfl

lemma le_of_hGood_pos {n B s₀ j : ℕ} (hpos : 0 < hGood n B s₀ j) : s₀ + j ≤ n := by
  by_contra hc
  have : hGood n B s₀ j = 0 := by
    unfold hGood
    refine sum_eq_zero fun q _ => ?_
    rw [if_neg]; omega
  omega

lemma sytAux_single (m : ℕ) : sytAux m [m] = 1 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [sytAux]
    simp only [List.sum_cons, List.sum_nil, add_zero, Nat.add_one_ne_zero, if_false]
    rw [Fintype.sum_eq_single (⟨0, by simp⟩ : Fin [k + 1].length)]
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · rfl
      · simp [Nat.pos_iff_ne_zero.mp hk, ih]
    · intro i hi; exfalso; apply hi; ext; have := i.2; simp at this; simp

lemma numSYT_single (m : ℕ) : numSYT [m] = 1 := by
  simp [numSYT, sytAux_single]

lemma one_le_h_zero (n B : ℕ) : 1 ≤ h n B 0 := by
  unfold h
  rw [Fintype.sum_eq_single (Nat.Partition.indiscrete 0)]
  · have hp : prows (Nat.Partition.indiscrete 0) = [] := by simp [prows]
    have hf : pfirst (Nat.Partition.indiscrete 0) = 0 := by simp [pfirst, hp]
    simp [hp, hf, numSYT_single]
  · intro q hq; exact absurd (Subsingleton.elim q _) hq

lemma one_le_HH (n B K : ℕ) : 1 ≤ HH n B K :=
  (one_le_h_zero n B).trans (Finset.single_le_sum (f := fun j => h n B j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos K)))

lemma h_le_HH (n B j : ℕ) : h n B j ≤ HH n B j :=
  single_le_sum (f := fun i => h n B i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))

/-- **Paper Proposition 5.3 (caps), parametric form**, from Theorem 4.1. -/
theorem caps_finite (H : CitedInputs) (p : ℕ) [Fact p.Prime] (n a D L : ℕ) (ha : 1 ≤ a)
    (τ ε : ℝ) (hτ : 0 < τ) (hε : 0 ≤ ε) (hDL : D + L ≤ p ^ a - 1)
    (hs₀ : D + L < 2 * (p ^ a - 1))
    (hpl : ∑ j ∈ range (n + 1), Real.exp (-τ * j) *
        ((h n (p ^ a) j : ℝ) - hGood n (p ^ a) (2 * (p ^ a - 1)) j) ≤
      ε * ∑ j ∈ range (n + 1), Real.exp (-τ * j) * (h n (p ^ a) j : ℝ))
    (hsmall : (n + 1) * ε + Real.exp (-τ * L) < 1) :
    let B := p ^ a
    let δ := Real.exp (-τ * L) + (n + 1) * Real.exp (τ * D) * ε
    ∃ K : ℕ, K + D ≤ n ∧
      (∀ k ≤ n, Real.exp (-τ * k) * HH n B k ≤ Real.exp (-τ * K) * HH n B K) ∧
      (∀ s, K ≤ s → s ≤ K + D →
        (HH n B s : ℝ) - δ * HH n B K ≤ qDim p (n + B) n s (K + D) ∧
        (kerDim p (n + B) n s (K + D) : ℝ) ≤ δ * HH n B K) ∧
      (qDim p (n + B) n (K + D) (K + D) : ℝ) ≤ Real.exp (τ * D) * HH n B K := by
  intro B δ
  set s₀ := 2 * (p ^ a - 1) with hs₀def
  -- notation
  set f : ℕ → ℝ := fun j => (h n B j : ℝ) with hf
  set g : ℕ → ℝ := fun j => (hGood n B s₀ j : ℝ) with hg
  have hHH : ∀ k, (HH n B k : ℝ) = ∑ j ∈ range (k + 1), f j := by
    intro k; simp [HH, hf]
  have hgf : ∀ j, g j ≤ f j := fun j => by simp only [hg, hf]; exact_mod_cast hGood_le_h n B s₀ j
  have hg0 : ∀ j, 0 ≤ g j := fun j => by simp [hg]
  -- the maximiser
  obtain ⟨K, hKmem, hKmax⟩ := exists_max_image (range (n + 1))
    (fun k => Real.exp (-τ * k) * (HH n B k : ℝ)) ⟨0, by simp⟩
  have hKn : K ≤ n := by simpa [Nat.lt_succ_iff] using hKmem
  set Hs : ℝ := ((HH n B K : ℕ) : ℝ) with hHs
  have hHs1 : 1 ≤ Hs := by
    have : 1 ≤ HH n B K := (one_le_h_zero n B).trans (single_le_sum (f := fun i => h n B i)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.succ_pos K)))
    rw [hHs]; exact_mod_cast this
  -- (F1)
  have F1 : ∀ k ≤ n, (HH n B k : ℝ) ≤ Real.exp (τ * k - τ * K) * Hs := by
    intro k hk
    have := hKmax k (mem_range.mpr (by omega))
    have e1 : Real.exp (τ * k - τ * K) = Real.exp (τ * k) * Real.exp (-τ * K) := by
      rw [← Real.exp_add]; ring_nf
    rw [e1, mul_assoc]
    have hk' : (HH n B k : ℝ) = Real.exp (τ * k) * (Real.exp (-τ * k) * HH n B k) := by
      rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    rw [hk']
    exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
  -- (F2)
  set S := ∑ j ∈ range (n + 1), Real.exp (-τ * j) * f j with hS
  have F2 : S ≤ (n + 1) * (Real.exp (-τ * K) * Hs) := by
    have : ∀ j ∈ range (n + 1), Real.exp (-τ * j) * f j ≤ Real.exp (-τ * K) * Hs := by
      intro j hj
      refine le_trans ?_ (hKmax j hj)
      exact mul_le_mul_of_nonneg_left (by simp only [hf]; exact_mod_cast h_le_HH n B j)
        (Real.exp_pos _).le
    have := sum_le_card_nsmul _ _ _ this
    rw [card_range, nsmul_eq_mul] at this; push_cast at this; rw [hS]; exact this
  -- (F3)
  have hbad : ∑ j ∈ range (n + 1), Real.exp (-τ * j) * (f j - g j) ≤ ε * S := hpl
  have F3 : ∀ s ≤ n, ∑ j ∈ range (s + 1), (f j - g j) ≤
      (n + 1) * ε * Real.exp (τ * s - τ * K) * Hs := by
    intro s hs
    calc ∑ j ∈ range (s + 1), (f j - g j)
        ≤ ∑ j ∈ range (s + 1), Real.exp (τ * s) * (Real.exp (-τ * j) * (f j - g j)) := by
          refine sum_le_sum fun j hj => ?_
          have hjs : (j : ℝ) ≤ s := by exact_mod_cast (Nat.lt_succ_iff.mp (mem_range.mp hj))
          have e : Real.exp (τ * s) * Real.exp (-τ * j) ≥ 1 := by
            rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
          have := sub_nonneg.mpr (hgf j)
          nlinarith
      _ ≤ ∑ j ∈ range (n + 1), Real.exp (τ * s) * (Real.exp (-τ * j) * (f j - g j)) := by
          refine sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) ?_
          intro j _ _
          exact mul_nonneg (Real.exp_pos _).le
            (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hgf j)))
      _ = Real.exp (τ * s) * ∑ j ∈ range (n + 1), Real.exp (-τ * j) * (f j - g j) := by
          rw [mul_sum]
      _ ≤ Real.exp (τ * s) * (ε * ((n + 1) * (Real.exp (-τ * K) * Hs))) := by
          refine mul_le_mul_of_nonneg_left (hbad.trans ?_) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left F2 hε
      _ = (n + 1) * ε * Real.exp (τ * s - τ * K) * Hs := by
          rw [show τ * s - τ * K = τ * s + -τ * K by ring, Real.exp_add]; ring
  -- (F4) the layers below `K − L`
  have F4 : ∑ j ∈ range (K - L), f j ≤ Real.exp (-τ * L) * Hs := by
    rcases Nat.eq_zero_or_pos (K - L) with h0 | hpos
    · rw [h0]; simp; positivity
    · have hk := F1 (K - L - 1) (by omega)
      rw [hHH, show K - L - 1 + 1 = K - L by omega] at hk
      refine hk.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by linarith))
      have : ((K - L - 1 : ℕ) : ℝ) + L + 1 = K := by
        have : K - L - 1 + L + 1 = K := by omega
        exact_mod_cast this
      nlinarith
  -- (F5) good mass between `K − L` and `s`
  have F5 : ∀ s, K ≤ s → s ≤ n → (HH n B s : ℝ) - Real.exp (-τ * L) * Hs -
      (n + 1) * ε * Real.exp (τ * s - τ * K) * Hs ≤ ∑ j ∈ Ico (K - L) (s + 1), g j := by
    intro s hKs hsn
    have hsplit := sum_range_add_sum_Ico f (show K - L ≤ s + 1 by omega)
    have hIco : ∑ j ∈ Ico (K - L) (s + 1), f j ≤ ∑ j ∈ Ico (K - L) (s + 1), g j +
        ∑ j ∈ range (s + 1), (f j - g j) := by
      have : ∑ j ∈ Ico (K - L) (s + 1), (f j - g j) ≤ ∑ j ∈ range (s + 1), (f j - g j) :=
        sum_le_sum_of_subset_of_nonneg (fun j hj => by
          simp only [mem_Ico, mem_range] at hj ⊢; omega) (fun j _ _ => sub_nonneg.mpr (hgf j))
      rw [sum_sub_distrib] at this; linarith
    have := F3 s hsn
    rw [hHH s, ← hsplit]
    linarith
  -- `t* ≤ n`: a good layer in `[K − L, K]`
  have hKD : K + D ≤ n := by
    have h5 := F5 K le_rfl hKn
    have hpos : 0 < ∑ j ∈ Ico (K - L) (K + 1), g j := by
      have e0 : Real.exp (τ * K - τ * K) = 1 := by simp
      rw [e0, ← hHs] at h5
      nlinarith
    obtain ⟨j, hj, hgj⟩ : ∃ j ∈ Ico (K - L) (K + 1), 0 < g j := by
      by_contra hall
      have : ∑ j ∈ Ico (K - L) (K + 1), g j ≤ 0 :=
        sum_nonpos fun j hj => not_lt.mp fun h => hall ⟨j, hj, h⟩
      linarith
    simp only [mem_Ico] at hj
    have : 0 < hGood n B s₀ j := by simp only [hg] at hgj; exact_mod_cast hgj
    have := le_of_hGood_pos this
    omega
  refine ⟨K, hKD, fun k hk => hKmax k (mem_range.mpr (by omega)), fun s hKs hsKD => ?_, ?_⟩
  · have hsn : s ≤ n := by omega
    have hτs : Real.exp (τ * s - τ * K) ≤ Real.exp (τ * D) := Real.exp_le_exp.mpr (by
      have : (s : ℝ) ≤ K + D := by exact_mod_cast hsKD
      nlinarith)
    -- lower bound on `dim I_{s,t*}`
    have hlow : ∑ j ∈ Ico (K - L) (s + 1), g j ≤ qDim p (n + B) n s (K + D) := by
      rw [qDim_eq_sum]
      push_cast
      refine (sum_le_sum fun j hj => ?_).trans (sum_le_sum_of_subset_of_nonneg
        (fun j hj => by simp only [mem_Ico, mem_range] at hj ⊢; omega)
        (fun j _ _ => Nat.cast_nonneg _))
      simp only [mem_Ico] at hj
      simp only [hg]
      exact_mod_cast layer_lower H p ha (by omega) hKD (by omega)
    have hup : (qDim p (n + B) n s s : ℝ) ≤ HH n B s := by
      rw [qDim_eq_sum, HH]; push_cast
      exact_mod_cast sum_le_sum fun j hj =>
        layer_upper p ha (Nat.lt_succ_iff.mp (mem_range.mp hj)) hsn
    have h5 := F5 s hKs hsn
    have hδ : Real.exp (-τ * L) * Hs + (n + 1) * ε * Real.exp (τ * s - τ * K) * Hs ≤ δ * Hs := by
      have : (n + 1) * ε * Real.exp (τ * s - τ * K) ≤ (n + 1) * Real.exp (τ * D) * ε := by
        have : 0 ≤ ((n : ℝ) + 1) * ε := by positivity
        nlinarith
      simp only [δ]; nlinarith
    refine ⟨by linarith, ?_⟩
    unfold kerDim
    rcases le_or_gt (qDim p (n + B) n s s) (qDim p (n + B) n s (K + D)) with hle | hlt
    · rw [Nat.sub_eq_zero_of_le hle]; simp only [Nat.cast_zero]
      have : 0 ≤ δ := by simp only [δ]; positivity
      positivity
    · rw [Nat.cast_sub hlt.le]; linarith
  · have hup : (qDim p (n + B) n (K + D) (K + D) : ℝ) ≤ HH n B (K + D) := by
      rw [qDim_eq_sum, HH]; push_cast
      exact_mod_cast sum_le_sum fun j hj =>
        layer_upper p ha (Nat.lt_succ_iff.mp (mem_range.mp hj)) hKD
    refine hup.trans ((F1 _ hKD).trans (le_of_eq ?_))
    rw [hHs]; congr 2; push_cast; ring


open Filter in
/-- The asymptotics for the caps: eventually `N^{β−α} ≥ 2` and
`log(2(N+1)) + N^{β−α} ≤ c N^κ` (`κ > β − α > 0`). -/
lemma eventually_caps {κ' κ c : ℝ} (h0 : 0 < κ') (hκ : κ' < κ) (hc : 0 < c) :
    ∃ N₁ : ℕ, ∀ N ≥ N₁, 2 ≤ (N : ℝ) ^ κ' ∧
      2 * ((N : ℝ) + 1) ≤ Real.exp (c * (N : ℝ) ^ κ - (N : ℝ) ^ κ') := by
  set ε' := min κ' 1 with hε'
  have hε'0 : 0 < ε' := lt_min h0 one_pos
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  have hε'κ : ε' ≤ κ' := min_le_left _ _
  have t1 : Tendsto (fun N : ℕ => (N : ℝ) ^ κ') atTop atTop :=
    (tendsto_rpow_atTop h0).comp tendsto_natCast_atTop_atTop
  have t2 : Tendsto (fun N : ℕ => (N : ℝ) ^ (κ - κ')) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (t1.eventually_ge_atTop 2)
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp (t2.eventually_ge_atTop ((3 + 2 / ε') / c))
  refine ⟨max 1 (max N₂ N₃), fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_left hN
  have hX := hN₂ N (le_of_max_le_left (le_of_max_le_right hN))
  have hY := hN₃ N (le_of_max_le_right (le_of_max_le_right hN))
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  refine ⟨hX, ?_⟩
  have hlog0 : 0 < 2 * ((N : ℝ) + 1) := by linarith
  rw [← Real.exp_log hlog0]
  apply Real.exp_le_exp.mpr
  -- `log(2(N+1)) ≤ 1 + 2N^{ε'}/ε' ≤ (3 + 2/ε') N^{κ'}`
  have hl1 : Real.log ((N : ℝ) + 1) ≤ ((N : ℝ) + 1) ^ ε' / ε' :=
    Real.log_le_rpow_div (by linarith) hε'0
  have hl2 : ((N : ℝ) + 1) ^ ε' ≤ 2 * (N : ℝ) ^ ε' := by
    calc ((N : ℝ) + 1) ^ ε' ≤ (2 * (N : ℝ)) ^ ε' :=
          Real.rpow_le_rpow (by linarith) (by linarith) hε'0.le
      _ = (2 : ℝ) ^ ε' * (N : ℝ) ^ ε' := Real.mul_rpow (by norm_num) hN0.le
      _ ≤ 2 * (N : ℝ) ^ ε' := by
        gcongr
        calc (2 : ℝ) ^ ε' ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hε'1
          _ = 2 := Real.rpow_one 2
  have hl3 : (N : ℝ) ^ ε' ≤ (N : ℝ) ^ κ' := Real.rpow_le_rpow_of_exponent_le hNr hε'κ
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hsplit : Real.log (2 * ((N : ℝ) + 1)) = Real.log 2 + Real.log ((N : ℝ) + 1) :=
    Real.log_mul (by norm_num) (by linarith)
  have hXpos : (1 : ℝ) ≤ (N : ℝ) ^ κ' := by linarith
  have hlogb : Real.log (2 * ((N : ℝ) + 1)) ≤ (1 + 2 / ε') * (N : ℝ) ^ κ' := by
    rw [hsplit]
    have : ((N : ℝ) + 1) ^ ε' / ε' ≤ 2 / ε' * (N : ℝ) ^ κ' := by
      rw [div_le_iff₀ hε'0]
      have : 2 / ε' * (N : ℝ) ^ κ' * ε' = 2 * (N : ℝ) ^ κ' := by field_simp
      rw [this]; linarith
    nlinarith
  have hcN : c * (N : ℝ) ^ κ = c * (N : ℝ) ^ (κ - κ') * (N : ℝ) ^ κ' := by
    rw [mul_assoc, ← Real.rpow_add hN0]; ring_nf
  have hcY : 3 + 2 / ε' ≤ c * (N : ℝ) ^ (κ - κ') := by
    rw [div_le_iff₀ hc] at hY; linarith
  have : (3 + 2 / ε') * (N : ℝ) ^ κ' ≤ c * (N : ℝ) ^ κ := by
    rw [hcN]; exact mul_le_mul_of_nonneg_right hcY (by positivity)
  nlinarith

/-- **Izgarshev §6 (caps) holds**: `Caps` follows from Theorem 4.1 (`layer_upper`,
`layer_lower`) and the cited Plancherel estimate, with `c' = 1/2`. -/
theorem caps_of_cited (H : CitedInputs) : Caps := by
  intro p _ γ α β hγ h1 h2 h3
  obtain ⟨c, hc, N₀, hN₀⟩ := H.plancherel p γ α β hγ h1 h2 h3
  obtain ⟨N₁, hN₁⟩ := eventually_numbers hγ (by linarith) h1 h2 hc
  obtain ⟨N₂, hN₂⟩ := eventually_caps (κ' := β - α) (κ := 1/2 - 3 * α) (by linarith)
    (by linarith) hc
  refine ⟨1/2, by norm_num, max N₀ (max N₁ N₂), fun N hN => ?_⟩
  have hNN₀ : N₀ ≤ N := le_of_max_le_left hN
  obtain ⟨hD1, hτD, -⟩ := hN₁ N (le_of_max_le_left (le_of_max_le_right hN))
  obtain ⟨hX2, hbig⟩ := hN₂ N (le_of_max_le_right (le_of_max_le_right hN))
  have hpl := hN₀ N hNN₀
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      rw [Nat.cast_zero, Real.zero_rpow hγ.ne'] at hD1
      simp at hD1
    · exact h
  dsimp only at hpl ⊢
  unfold capB
  set D := ⌊(N : ℝ) ^ γ⌋₊ with hD
  set L := ⌈(N : ℝ) ^ β⌉₊ with hL
  set τ := (N : ℝ) ^ (-α) with hτ
  have hex : ∃ k, L + D < p ^ k := ⟨L + D, Nat.lt_pow_self (Fact.out : p.Prime).one_lt⟩
  set a := Nat.find hex with ha_def
  have haspec : L + D < p ^ a := Nat.find_spec hex
  have ha : 1 ≤ a := by
    by_contra h0; push Not at h0
    have : a = 0 := by omega
    rw [this, pow_zero] at haspec; omega
  obtain ⟨n, hn1, hn2, hpl⟩ := hpl
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  set ε := Real.exp (-c * (N : ℝ) ^ (1/2 - 3 * α)) with hε
  set X := (N : ℝ) ^ (β - α) with hXdef
  -- `τL ≥ N^{β−α}`
  have hτL : X ≤ τ * L := by
    have hLge : (N : ℝ) ^ β ≤ L := Nat.le_ceil _
    calc X = (N : ℝ) ^ (-α) * (N : ℝ) ^ β := by rw [hXdef, ← Real.rpow_add hN0]; ring_nf
      _ ≤ τ * L := mul_le_mul_of_nonneg_left hLge (by positivity)
  have heL : Real.exp (-τ * L) ≤ Real.exp (-X) := Real.exp_le_exp.mpr (by linarith)
  -- `(n+1) e^{τD} ε ≤ e^{−X}`
  have hn : (n : ℝ) + 1 ≤ N + 1 := by
    have : n ≤ N := by omega
    exact_mod_cast Nat.add_le_add_right this 1
  have heD : Real.exp (τ * D) ≤ 2 := by
    have := Real.exp_le_exp.mpr hτD
    have := exp_half_lt
    rw [hτ]; linarith
  have hbig' : 2 * ((N : ℝ) + 1) * ε ≤ Real.exp (-X) := by
    have : Real.exp (c * (N : ℝ) ^ (1/2 - 3 * α) - X) * ε = Real.exp (-X) := by
      rw [hε, ← Real.exp_add]; ring_nf
    rw [← this]
    exact mul_le_mul_of_nonneg_right hbig (Real.exp_pos _).le
  have hmid : ((n : ℝ) + 1) * Real.exp (τ * D) * ε ≤ Real.exp (-X) := by
    have hε0 : 0 ≤ ε := (Real.exp_pos _).le
    have : ((n : ℝ) + 1) * Real.exp (τ * D) * ε ≤ ((N : ℝ) + 1) * 2 * ε := by
      apply mul_le_mul_of_nonneg_right _ hε0
      exact mul_le_mul hn heD (Real.exp_pos _).le (by positivity)
    linarith
  -- `δ_fin ≤ 2e^{−X} ≤ e^{−X/2}`
  have hδ : Real.exp (-τ * L) + ((n : ℝ) + 1) * Real.exp (τ * D) * ε ≤
      Real.exp (-(1/2) * X) := by
    have e2 : 2 * Real.exp (-X) ≤ Real.exp (-(1/2) * X) := by
      have : Real.exp (-(1/2) * X) = Real.exp (X / 2) * Real.exp (-X) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      have := Real.add_one_le_exp (X / 2); linarith
    linarith
  have hsmall : ((n : ℝ) + 1) * ε + Real.exp (-τ * L) < 1 := by
    have h1' : ((n : ℝ) + 1) * ε ≤ ((n : ℝ) + 1) * Real.exp (τ * D) * ε := by
      have : 1 ≤ Real.exp (τ * D) := Real.one_le_exp (by positivity)
      have : 0 ≤ ((n : ℝ) + 1) * ε := by positivity
      nlinarith
    have : Real.exp (-(1/2) * X) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  obtain ⟨K, hKD, harg, hs, hQ⟩ := caps_finite H p n a D L ha τ ε hτ0 (Real.exp_pos _).le
    (by omega) (by omega) hpl hsmall
  refine ⟨n, hn1, hn2, K, hKD, harg, fun s h1 h2 => ?_, hQ⟩
  obtain ⟨hs1, hs2⟩ := hs s h1 h2
  have hHH : (0 : ℝ) ≤ HH n (p ^ a) K := Nat.cast_nonneg _
  have hm : (Real.exp (-τ * L) + ((n : ℝ) + 1) * Real.exp (τ * D) * ε) * HH n (p ^ a) K ≤
      Real.exp (-(1/2) * X) * HH n (p ^ a) K := mul_le_mul_of_nonneg_right hδ hHH
  constructor <;> linarith

end TheoremP
