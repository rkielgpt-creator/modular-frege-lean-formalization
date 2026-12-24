module

public import TheoremP.D9Link
public import TheoremP.D9BlockCode

@[expose] public section

/-!
# The per-block encoder data: classes, populations, selection (MS l. 19, l. 30–40)

Prior art checked (23 Dec, 01:15 UTC): `D9Link.clsO` (second seat, PR 930) is the class map on
the original board (the threshold variant `θ`, lead's ruling); `D9BlockCode` (constant seat,
PR 958) counts the block codes for any populations `Pop : Fin B → Finset α`.  No file defines
the populations or the selection rule.  No other seat's file is edited.

* `popO Jt θ s i`: the original population of class `i` of term `s` (all vertices, both sides,
  with `clsO = some i`).  Distinct classes are disjoint (`popO_disjoint`).
* `freeCnt F i = |popO i ∩ F|` (`h_i`: class vertices free in the current board `F`).
* `Selected t P h i` (MS l. 30, `c = 2^−12`, `C = 2^24`): `h_i > c P_i/(C t)` and
  `h_i 2^{−i} > c/(C (i+1)²)`.
* `sel_pop`: a selected class has `P_i ≤ 2^36 t · h_i` (`R = Ct/c`).
* `sel_index`: a selected class has `i + 1 ≤ 48 h_i` (`C′ = 48`, `pow_cube` for `i ≥ 48`).
* `selFin`: the selected classes as `Finset (Fin B)` when every selected class is `< B`;
  with `Σ_{Sel} h_i ≤ 2a` (the text's "`a′` is at least half the selected free population",
  an input `hhalf`), every selected class is `< 96a` (`sel_lt`).
* `centerField` (the star block's center data, the name `D9PairReplay` uses), `centerField_mem`: for unmarked centers `Uc` inside the selected free populations,
  `(selFin, i ↦ Uc ∩ popO i)` is in `centerData (popO ·) (2·2^36 t·a) |Uc|`, so
  `exists_blockCode_regime` codes it.

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
23 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching TheoremP.Mobius.BlockCode

variable {m b : ℕ}

/-- The original population of class `i` of term `s`. -/
def popO {ιs : Type} (Jt : ιs → Finset (Fin (m+b) × Fin m)) (θ : ℝ) (s : ιs) (i : ℕ) :
    Finset (Vtx (m+b) m) :=
  univ.filter fun w => clsO Jt θ s w = some i

lemma popO_disjoint {ιs : Type} (Jt : ιs → Finset (Fin (m+b) × Fin m)) (θ : ℝ) (s : ιs)
    {i j : ℕ} (hij : i ≠ j) : Disjoint (popO Jt θ s i) (popO Jt θ s j) := by
  refine disjoint_left.2 fun w hi hj => hij ?_
  have h1 := (mem_filter.1 hi).2
  have h2 := (mem_filter.1 hj).2
  rw [h1] at h2; exact Option.some.inj h2

/-- Class vertices free in the current board `F`. -/
def freeCnt {ιs : Type} (Jt : ιs → Finset (Fin (m+b) × Fin m)) (θ : ℝ) (s : ιs)
    (F : Finset (Vtx (m+b) m)) (i : ℕ) : ℕ :=
  (popO Jt θ s i ∩ F).card

/-- **The selection rule** (MS l. 30): `h > c P/(C t)` and `h 2^{−i} > c/(C (i+1)²)`. -/
def Selected (t P h i : ℕ) : Prop :=
  (2:ℝ)^(-12:ℤ) * P / (2^24 * t) < h ∧ (2:ℝ)^(-12:ℤ) / (2^24 * ((i:ℝ) + 1)^2) < h * (2:ℝ)^(-(i:ℤ))

/-- **A selected class is small against its free part**: `P ≤ 2^36 t h`. -/
lemma sel_pop {t P h i : ℕ} (ht : 0 < t) (hs : Selected t P h i) : P ≤ 2^36 * t * h := by
  have h1 := hs.1
  have ht' : (0:ℝ) < 2^24 * t := by positivity
  rw [div_lt_iff₀ ht'] at h1
  have : (P:ℝ) < 2^36 * t * h := by
    have e : (2:ℝ)^(-12:ℤ) = 1 / 4096 := by norm_num
    rw [e] at h1
    nlinarith
  exact_mod_cast this.le

/-- `(i+1)³ ≤ 48·2^(i−36)` from `i = 48` on. -/
lemma pow_cube : ∀ i, 48 ≤ i → (i + 1)^3 ≤ 48 * 2^(i - 36) := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => norm_num
  | succ i hi ih =>
    have h2 : (i + 2)^3 ≤ 2 * (i + 1)^3 := by
      have hx : 49 ≤ i + 1 := by omega
      have h3 : 49 * ((i + 1) * (i + 1)) ≤ (i + 1) * ((i + 1) * (i + 1)) :=
        Nat.mul_le_mul_right _ hx
      nlinarith
    calc (i + 1 + 1)^3 = (i + 2)^3 := by ring
      _ ≤ 2 * (i + 1)^3 := h2
      _ ≤ 2 * (48 * 2^(i - 36)) := by omega
      _ = 48 * 2^(i + 1 - 36) := by
        rw [show i + 1 - 36 = (i - 36) + 1 by omega, pow_succ]; ring

/-- **A selected class index is at most `48 h − 1`** (`C′ = 48`). -/
lemma sel_index {t P h i : ℕ} (hs : Selected t P h i) : i + 1 ≤ 48 * h := by
  have h2 := hs.2
  have hpos : (0:ℝ) < h := by
    by_contra hh
    push Not at hh
    have : (h:ℝ) * (2:ℝ)^(-(i:ℤ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hh (by positivity)
    have : (0:ℝ) < (2:ℝ)^(-12:ℤ) / (2^24 * ((i:ℝ) + 1)^2) := by positivity
    linarith
  have h1 : 1 ≤ h := by exact_mod_cast hpos
  by_cases hi : i ≤ 47
  · omega
  · push Not at hi
    -- h > 2^(i−36)/(i+1)² ≥ (i+1)/48
    have hc := pow_cube i (by omega)
    have e : (2:ℝ)^(-(i:ℤ)) = 1 / 2^i := by rw [zpow_neg, zpow_natCast]; ring
    rw [e] at h2
    have e2 : (2:ℝ)^(-12:ℤ) = 1 / 2^12 := by norm_num
    rw [e2] at h2
    have hi2 : (2:ℝ)^i = 2^(i - 36) * 2^36 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have key : (2:ℝ)^(i - 36) < h * ((i:ℝ) + 1)^2 := by
      have hpi : (0:ℝ) < 2^i := by positivity
      have hq : (0:ℝ) < ((i:ℝ) + 1)^2 := by positivity
      rw [div_lt_iff₀ (by positivity), mul_one_div, div_mul_eq_mul_div, lt_div_iff₀ hpi] at h2
      rw [hi2] at h2
      nlinarith
    have hcR : (((i:ℝ) + 1))^3 ≤ 48 * 2^(i - 36) := by exact_mod_cast hc
    have : ((i:ℝ) + 1)^3 < 48 * (h * ((i:ℝ) + 1)^2) := by linarith
    have : (i:ℝ) + 1 < 48 * h := by
      have hq : (0:ℝ) < ((i:ℝ) + 1)^2 := by positivity
      nlinarith
    have : ((i + 1 : ℕ) : ℝ) < ((48 * h : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this.le

/-- The selected classes of term `s` on the free board `F`, as indices `< B`. -/
def selFin {ιs : Type} (Jt : ιs → Finset (Fin (m+b) × Fin m)) (θ : ℝ) (s : ιs)
    (F : Finset (Vtx (m+b) m)) (t B : ℕ) : Finset (Fin B) :=
  univ.filter fun i => Selected t (popO Jt θ s i).card (freeCnt Jt θ s F i) i

/-- **Every selected class is below `96a`** when the selected free population is at most `2a`. -/
lemma sel_lt {ιs : Type} (Jt : ιs → Finset (Fin (m+b) × Fin m)) (θ : ℝ) (s : ιs)
    (F : Finset (Vtx (m+b) m)) (t a : ℕ) (S : Finset ℕ)
    (hS : ∀ i, Selected t (popO Jt θ s i).card (freeCnt Jt θ s F i) i → i ∈ S)
    (hhalf : ∑ i ∈ S, freeCnt Jt θ s F i ≤ 2 * a) {i : ℕ}
    (hi : Selected t (popO Jt θ s i).card (freeCnt Jt θ s F i) i) : i < 96 * a := by
  have h1 := sel_index hi
  have h2 : freeCnt Jt θ s F i ≤ ∑ j ∈ S, freeCnt Jt θ s F j :=
    single_le_sum (f := fun j => freeCnt Jt θ s F j) (fun _ _ => Nat.zero_le _) (hS i hi)
  omega

/-- The center data of a block: selected classes and the unmarked centers in each. -/
def centerField {ιs : Type} (Jt : ιs → Finset (Fin (m+b) × Fin m)) (θ : ℝ) (s : ιs)
    (F : Finset (Vtx (m+b) m)) (t B : ℕ) (Uc : Finset (Vtx (m+b) m)) :
    Finset (Fin B) × (Fin B → Finset (Vtx (m+b) m)) :=
  (selFin Jt θ s F t B, fun i => if i ∈ selFin Jt θ s F t B then Uc ∩ popO Jt θ s i else ∅)

/-- **The block's center data are counted by `D9BlockCode`.** Inputs: every selected class is
`< B`; the unmarked centers lie in the selected populations; the selected populations total at
most `2·2^36 t·a` (from `sel_pop` and `Σ_{Sel} h ≤ 2a`, see `sel_total`). -/
theorem centerField_mem {ιs : Type} (Jt : ιs → Finset (Fin (m+b) × Fin m)) (θ : ℝ) (s : ιs)
    (F : Finset (Vtx (m+b) m)) (t a B : ℕ) (Uc : Finset (Vtx (m+b) m))
    (hU : ∀ w ∈ Uc, ∃ i : Fin B, i ∈ selFin Jt θ s F t B ∧ w ∈ popO Jt θ s i)
    (htot : ∑ i ∈ selFin Jt θ s F t B, (popO Jt θ s i).card ≤ 2 * (2^36 * t) * a) :
    centerField Jt θ s F t B Uc ∈ centerData (fun i : Fin B => popO Jt θ s i) (2 * (2^36 * t) * a)
      Uc.card := by
  refine mem_filter.2 ⟨mem_univ _, htot, fun i => ?_, ?_⟩
  · simp only [centerField]
    split_ifs
    · intro w hw; simp_all
    · exact empty_subset _
  · simp only [centerField]
    rw [← sum_filter_add_sum_filter_not univ (· ∈ selFin Jt θ s F t B)]
    have h0 : ∑ i ∈ univ.filter (· ∉ selFin Jt θ s F t B),
        ((if i ∈ selFin Jt θ s F t B then Uc ∩ popO Jt θ s i else ∅) : Finset _).card = 0 :=
      sum_eq_zero fun i hi => by simp [(mem_filter.1 hi).2]
    rw [h0, add_zero, show univ.filter (· ∈ selFin Jt θ s F t B) = selFin Jt θ s F t B by
      ext; simp]
    rw [sum_congr rfl fun i hi => by rw [ite_eq_left_iff.2 (fun h => absurd hi h)]]
    rw [← card_biUnion]
    · congr 1
      ext w
      simp only [mem_biUnion, mem_inter]
      constructor
      · rintro ⟨i, -, hw, -⟩; exact hw
      · intro hw
        obtain ⟨i, hi, hp⟩ := hU w hw
        exact ⟨i, hi, hw, hp⟩
    · intro i _ j _ hij
      exact disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right
        (popO_disjoint Jt θ s (fun h => hij (Fin.ext h))))

/-- The selected populations total at most `2·2^36 t·a` when the selected free population is at
most `2a`. -/
lemma sel_total {ιs : Type} (Jt : ιs → Finset (Fin (m+b) × Fin m)) (θ : ℝ) (s : ιs)
    (F : Finset (Vtx (m+b) m)) (t a B : ℕ) (ht : 0 < t)
    (hhalf : ∑ i ∈ selFin Jt θ s F t B, freeCnt Jt θ s F i ≤ 2 * a) :
    ∑ i ∈ selFin Jt θ s F t B, (popO Jt θ s i).card ≤ 2 * (2^36 * t) * a := by
  calc ∑ i ∈ selFin Jt θ s F t B, (popO Jt θ s i).card
      ≤ ∑ i ∈ selFin Jt θ s F t B, 2^36 * t * freeCnt Jt θ s F i :=
        sum_le_sum fun i hi => sel_pop ht (mem_filter.1 hi).2
    _ = 2^36 * t * ∑ i ∈ selFin Jt θ s F t B, freeCnt Jt θ s F i := by rw [mul_sum]
    _ ≤ 2^36 * t * (2 * a) := Nat.mul_le_mul_left _ hhalf
    _ = 2 * (2^36 * t) * a := by ring

end TheoremP.Mobius.Stage
