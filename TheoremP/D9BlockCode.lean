module

public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# The block code fits the word index (MS l. 36–40, l. 100–102, l. 114)

Prior art checked (23 Dec, 01:05 UTC): no file of the repository counts the simultaneous
block's center data; `D9WordsX` (constant seat) takes the per-position index `Fin Q` as given;
the pricing (constant seat, 00:13 UTC) used the text's AM–GM bound.  Mathlib: `Nat.add_choose_eq`
(Vandermonde), `Nat.choose_le_pow_div`, `Real.pow_div_factorial_le_exp`.

For a simultaneous block with `a′` answers, `v` of them unmarked:
* the selected classes `Sel ⊆ Fin B` (`B = 2C′a′`: a selected class `i` has `i + 1 ≤ C′h_i`);
* the unmarked centers, a subset `S i` of the original population `Pop i` of each selected
  class (the counts are read off `|S i|`), with `Σ_{Sel} |Pop i| ≤ N₀ = 2Ra′` (`R = Ct/c`,
  `P_i ≤ R h_i`, `Σ h_i ≤ 2a′`);

number at most `2^B · choose(N₀, v) ≤ 2^B · R^v · e^{2a′}` (`card_centerData_le`,
`centerData_bound`), without the AM–GM step.  With the marks (index `< Qm` and orientation),
the marked positions and two answer bits per answer, the whole block has at most `Q₁^{a′}`
codes, `Q₁ = 2^{B/a′+3}·e²·max(R, 2Qm)` (`blockCode_bound`), so it injects into
`Fin a′ → Fin Qw` once `Q₁ ≤ Qw` (`exists_blockCode`).  At the regime: `C′ = 48`, `R = 2^36 t`,
`Qm = 819200 t`, `Q₁ ≤ 2^99·e²·2^36 t < 2^138 t ≤ 21·2^141 t = Qw`.

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
23 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.BlockCode
open Finset Classical

/-! ## Subsets of a disjoint union -/

lemma choose_mul_le (a b i j : ℕ) : a.choose i * b.choose j ≤ (a + b).choose (i + j) := by
  rw [Nat.add_choose_eq]
  exact single_le_sum (f := fun ij : ℕ × ℕ => a.choose ij.1 * b.choose ij.2)
    (fun _ _ => Nat.zero_le _) (a := (i, j)) (mem_antidiagonal.2 rfl)

variable {α : Type} [Fintype α] [DecidableEq α] {B : ℕ}

/-- The center data of a block: selected classes and, for each, a subset of its population;
`v` unmarked centers in all and selected populations of total size at most `N₀`. -/
def centerData (Pop : Fin B → Finset α) (N₀ v : ℕ) : Finset (Finset (Fin B) × (Fin B → Finset α)) :=
  univ.filter fun d => (∑ i ∈ d.1, (Pop i).card ≤ N₀) ∧ (∀ i, d.2 i ⊆ if i ∈ d.1 then Pop i else ∅) ∧
    ∑ i, (d.2 i).card = v

/-- For a fixed selection, the subsets inject into `v`-subsets of the disjoint union. -/
lemma card_fiber_le (Pop : Fin B → Finset α) (N₀ v : ℕ) (Sel : Finset (Fin B))
    (hSel : ∑ i ∈ Sel, (Pop i).card ≤ N₀) :
    ((centerData Pop N₀ v).filter fun d => d.1 = Sel).card ≤ N₀.choose v := by
  set Q : Fin B → Finset α := fun i => if i ∈ Sel then Pop i else ∅
  have hQ : (univ.sigma Q).card ≤ N₀ := by
    rw [card_sigma]
    calc ∑ i, (Q i).card = ∑ i ∈ Sel, (Pop i).card := by
          rw [← sum_filter_add_sum_filter_not univ (· ∈ Sel)]
          have h1 : ∑ i ∈ univ.filter (· ∈ Sel), (Q i).card = ∑ i ∈ Sel, (Pop i).card := by
            rw [show univ.filter (· ∈ Sel) = Sel by ext; simp]
            exact sum_congr rfl fun i hi => by simp [Q, hi]
          have h2 : ∑ i ∈ univ.filter (· ∉ Sel), (Q i).card = 0 :=
            sum_eq_zero fun i hi => by simp [Q, (mem_filter.1 hi).2]
          omega
      _ ≤ N₀ := hSel
  calc ((centerData Pop N₀ v).filter fun d => d.1 = Sel).card
      ≤ ((univ.sigma Q).powersetCard v).card := by
        refine card_le_card_of_injOn (fun d => univ.sigma d.2) (fun d hd => ?_) (fun d hd d' hd' h => ?_)
        · obtain ⟨hd1, rfl⟩ := mem_filter.1 hd
          obtain ⟨-, -, hsub, hcard⟩ := mem_filter.1 hd1
          refine mem_powersetCard.2 ⟨fun x hx => ?_, by rw [card_sigma]; exact hcard⟩
          obtain ⟨-, hx2⟩ := mem_sigma.1 hx
          exact mem_sigma.2 ⟨mem_univ _, hsub x.1 hx2⟩
        · obtain ⟨-, h1⟩ := mem_filter.1 hd
          obtain ⟨-, h1'⟩ := mem_filter.1 hd'
          refine Prod.ext (h1.trans h1'.symm) (funext fun i => ?_)
          ext a
          have := congrArg (fun s : Finset (Σ _ : Fin B, α) => (⟨i, a⟩ : Σ _ : Fin B, α) ∈ s) h
          simpa using this
    _ = (univ.sigma Q).card.choose v := card_powersetCard _ _
    _ ≤ N₀.choose v := Nat.choose_le_choose v hQ

/-- **The center data number at most `2^B · choose(N₀, v)`.** -/
theorem card_centerData_le (Pop : Fin B → Finset α) (N₀ v : ℕ) :
    (centerData Pop N₀ v).card ≤ 2^B * N₀.choose v := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  calc ∑ Sel : Finset (Fin B), ((centerData Pop N₀ v).filter fun d => d.1 = Sel).card
      ≤ ∑ _Sel : Finset (Fin B), N₀.choose v := by
        refine sum_le_sum fun Sel _ => ?_
        by_cases hSel : ∑ i ∈ Sel, (Pop i).card ≤ N₀
        · exact card_fiber_le Pop N₀ v Sel hSel
        · have : (centerData Pop N₀ v).filter (fun d => d.1 = Sel) = ∅ := by
            refine filter_eq_empty_iff.2 fun d hd hd1 => ?_
            subst hd1
            exact hSel (mem_filter.1 hd).2.1
          rw [this, card_empty]; exact Nat.zero_le _
    _ = 2^B * N₀.choose v := by
        rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, smul_eq_mul]

/-- **Without AM–GM:** `choose(2Ra′, v) ≤ R^v · e^{2a′}`. -/
theorem choose_bound (R a v : ℕ) :
    ((2 * R * a).choose v : ℝ) ≤ (R:ℝ)^v * Real.exp (2 * a) := by
  calc ((2 * R * a).choose v : ℝ) ≤ ((2 * R * a : ℕ) : ℝ)^v / v.factorial :=
        Nat.choose_le_pow_div v _
    _ = (R:ℝ)^v * ((2 * a : ℝ)^v / v.factorial) := by push_cast; ring
    _ ≤ (R:ℝ)^v * Real.exp (2 * a) := by
        gcongr
        exact Real.pow_div_factorial_le_exp (x := 2 * (a:ℝ)) (by positivity) v

/-- **The center data of a block**, at `N₀ = 2Ra′`. -/
theorem centerData_bound (Pop : Fin B → Finset α) (R a v : ℕ) :
    ((centerData Pop (2 * R * a) v).card : ℝ) ≤ 2^B * ((R:ℝ)^v * Real.exp (2 * a)) := by
  have h := card_centerData_le Pop (2 * R * a) v
  calc ((centerData Pop (2 * R * a) v).card : ℝ) ≤ ((2^B * (2 * R * a).choose v : ℕ) : ℝ) := by
        exact_mod_cast h
    _ = 2^B * ((2 * R * a).choose v : ℝ) := by push_cast; ring
    _ ≤ 2^B * ((R:ℝ)^v * Real.exp (2 * a)) := by gcongr; exact choose_bound R a v

/-- The selection rule's consequence (MS l. 36): `P_i ≤ R h_i` on the selected classes and
`Σ h_i ≤ 2a` give the domain condition of `centerData`. -/
lemma sel_pop_le (Pop : Fin B → Finset α) (Sel : Finset (Fin B)) (h : Fin B → ℕ) (R a : ℕ)
    (hP : ∀ i ∈ Sel, (Pop i).card ≤ R * h i) (hh : ∑ i ∈ Sel, h i ≤ 2 * a) :
    ∑ i ∈ Sel, (Pop i).card ≤ 2 * R * a := by
  calc ∑ i ∈ Sel, (Pop i).card ≤ ∑ i ∈ Sel, R * h i := sum_le_sum hP
    _ = R * ∑ i ∈ Sel, h i := by rw [mul_sum]
    _ ≤ R * (2 * a) := Nat.mul_le_mul_left _ hh
    _ = 2 * R * a := by ring

/-! ## The whole block -/

/-- The code data of a block with `a` answers: the marked positions `M`, the center data of the
`a − |M|` unmarked answers, a mark (dense index `< Qm` and orientation) per marked answer, and two
answer bits per answer. -/
abbrev BlockCode (α : Type) (B a Qm : ℕ) :=
  Σ M : Finset (Fin a), (Finset (Fin B) × (Fin B → Finset α)) × ((M → Fin Qm × Bool) × (Fin a → Fin 4))

/-- The codes of a block. -/
def blockData (Pop : Fin B → Finset α) (R a Qm : ℕ) : Finset (BlockCode α B a Qm) :=
  univ.sigma fun M => centerData Pop (2 * R * a) (a - M.card) ×ˢ univ

lemma pow_mix {R X m a : ℕ} (hR : R ≤ X) {Y : ℕ} (hY : Y ≤ X) (hm : m ≤ a) :
    (R:ℝ)^(a - m) * (Y:ℝ)^m ≤ (X:ℝ)^a := by
  calc (R:ℝ)^(a - m) * (Y:ℝ)^m ≤ (X:ℝ)^(a - m) * (X:ℝ)^m := by gcongr
    _ = (X:ℝ)^a := by rw [← pow_add, Nat.sub_add_cancel hm]

/-- **The codes of a block number at most `2^B · (8 e² X)^a`**, `X ≥ R, 2Qm`. -/
theorem blockData_bound (Pop : Fin B → Finset α) (R a Qm X : ℕ) (hR : R ≤ X) (hQ : 2 * Qm ≤ X) :
    ((blockData Pop R a Qm).card : ℝ) ≤ 2^B * (8 * Real.exp 2 * X)^a := by
  rw [blockData, card_sigma]
  push_cast
  have hterm : ∀ M : Finset (Fin a),
      (((centerData Pop (2 * R * a) (a - M.card) ×ˢ (univ : Finset ((M → Fin Qm × Bool) ×
        (Fin a → Fin 4)))).card : ℕ) : ℝ) ≤ 2^B * (Real.exp (2 * a) * (X:ℝ)^a * 4^a) := by
    intro M
    rw [card_product, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, Fintype.card_coe]
    push_cast
    have hc := centerData_bound Pop R a (a - M.card)
    have hm : M.card ≤ a := by simpa using card_le_univ M
    have hmix := pow_mix (R := R) (Y := Qm * 2) hR (by omega) hm
    push_cast at hmix
    rw [Fintype.card_fin]
    calc ((centerData Pop (2 * R * a) (a - M.card)).card : ℝ) * (((Qm:ℝ) * 2)^M.card * 4^a)
        ≤ (2^B * ((R:ℝ)^(a - M.card) * Real.exp (2 * a))) * (((Qm:ℝ) * 2)^M.card * 4^a) := by
          gcongr
      _ = 2^B * (Real.exp (2 * a) * ((R:ℝ)^(a - M.card) * ((Qm:ℝ) * 2)^M.card) * 4^a) := by ring
      _ ≤ 2^B * (Real.exp (2 * a) * (X:ℝ)^a * 4^a) := by gcongr
  calc ∑ M : Finset (Fin a), (((centerData Pop (2 * R * a) (a - M.card) ×ˢ
        (univ : Finset ((M → Fin Qm × Bool) × (Fin a → Fin 4)))).card : ℕ) : ℝ)
      ≤ ∑ _M : Finset (Fin a), 2^B * (Real.exp (2 * a) * (X:ℝ)^a * 4^a) :=
        sum_le_sum fun M _ => hterm M
    _ = 2^B * (8 * Real.exp 2 * X)^a := by
        rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rw [show Real.exp (2 * a) = Real.exp 2 ^ a by rw [← Real.exp_nat_mul]; ring_nf]
        rw [mul_pow, mul_pow, show (8:ℝ)^a = 2^a * 4^a by rw [← mul_pow]; norm_num]
        ring

/-- **An injective code into the word index** once the count fits. -/
theorem exists_blockCode (Pop : Fin B → Finset α) (R a Qm Qw : ℕ)
    (hfit : ((blockData Pop R a Qm).card : ℝ) ≤ (Qw:ℝ)^a) (hQw : 0 < Qw) :
    ∃ code : BlockCode α B a Qm → (Fin a → Fin Qw), Set.InjOn code (blockData Pop R a Qm) := by
  have hc : Fintype.card (blockData Pop R a Qm) ≤ Fintype.card (Fin a → Fin Qw) := by
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast hfit
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨fun x => if h : x ∈ blockData Pop R a Qm then emb ⟨x, h⟩ else fun _ => ⟨0, hQw⟩,
    fun x hx y hy hxy => ?_⟩
  simp only [Finset.mem_coe] at hx hy
  simp only [dif_pos hx, dif_pos hy] at hxy
  exact congrArg Subtype.val (emb.injective hxy)

/-- **At the regime** (`C′ = 48`, so `B ≤ 96a`; `R = 2^36 t`; `Qm = 819200 t`): the block
codes inject into `Fin a → Fin (21·2^141·t)`. -/
theorem exists_blockCode_regime (Pop : Fin B → Finset α) (a t : ℕ) (ht : 0 < t)
    (hB : B ≤ 96 * a) :
    ∃ code : BlockCode α B a (819200 * t) → (Fin a → Fin (21 * 2^141 * t)),
      Set.InjOn code (blockData Pop (2^36 * t) a (819200 * t)) := by
  refine exists_blockCode Pop (2^36 * t) a (819200 * t) (21 * 2^141 * t) ?_ (by positivity)
  have h := blockData_bound Pop (2^36 * t) a (819200 * t) (2^36 * t) le_rfl (by omega)
  refine h.trans ?_
  have he : Real.exp 2 ≤ 8 := by
    have h1 := Real.exp_one_lt_d9
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith [Real.exp_pos 1]
  have h2B : (2:ℝ)^B ≤ (2^96)^a := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) hB
  calc (2:ℝ)^B * (8 * Real.exp 2 * ((2^36 * t : ℕ) : ℝ))^a
      ≤ (2^96)^a * (8 * 8 * ((2^36 * t : ℕ) : ℝ))^a := by gcongr
    _ = (2^96 * (8 * 8 * ((2^36 * t : ℕ) : ℝ)))^a := by simp only [mul_pow]
    _ ≤ ((21 * 2^141 * t : ℕ) : ℝ)^a := by
        gcongr
        push_cast
        have : (0:ℝ) ≤ t := by positivity
        nlinarith

end TheoremP.Mobius.BlockCode
