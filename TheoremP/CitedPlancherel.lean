module

public import TheoremP.Count
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Tilted Plancherel estimates for the two leading rows

We use the branching rule on the same row lengths as `TheoremP.h`.
-/

noncomputable section
open Classical Finset Real
namespace TheoremP.Tilt
open TheoremP.Count

/-- Add one cell to row zero of a zero-padded shape. -/
def raise (c : ℕ → ℕ) : ℕ → ℕ := Function.update c 0 (c 0 + 1)

@[simp] lemma raise_zero (c : ℕ → ℕ) : raise c 0 = c 0 + 1 := by simp [raise]
@[simp] lemma raise_succ (c : ℕ → ℕ) (i : ℕ) : raise c (i+1) = c (i+1) := by
  simp [raise]

lemma raise_anti {c : ℕ → ℕ} (hc : ∀ i, c (i+1) ≤ c i) :
    ∀ i, raise c (i+1) ≤ raise c i := by
  rintro (_ | i)
  · simpa using (hc 0).trans (Nat.le_succ _)
  · simpa using hc (i+1)

lemma dec_raise (c : ℕ → ℕ) (i : ℕ) :
    Function.update (raise c) (i+1) (raise c (i+1) - 1) =
      raise (Function.update c (i+1) (c (i+1) - 1)) := by
  funext j
  cases j <;> simp [Function.update_apply]

/-- Adding a top-row box increases the count by a factor between one and
`N+1`. In the branching sum the top corner contributes one copy of the old
count. For all other corners delete the corner before adding that box. -/
theorem count_raise (R N : ℕ) (c : ℕ → ℕ) (hc : ∀ i, c (i+1) ≤ c i) :
    (LW N (R+1) c).card ≤ (LW (N+1) (R+1) (raise c)).card ∧
    (LW (N+1) (R+1) (raise c)).card ≤ (N+1) * (LW N (R+1) c).card := by
  induction N generalizing c with
  | zero =>
    rw [card_LW_succ, Fin.sum_univ_succ]
    have hz : Function.update (raise c) 0 (raise c 0 - 1) = c := by
      funext i; cases i <;> simp
    rw [show ((0 : Fin (R+1)) : ℕ) = 0 from rfl,
      ite_eq_left ⟨by simp, raise_anti hc⟩, hz]
    have hempty (i : Fin R) :
        (LW 0 (R+1) (Function.update (raise c) (i.succ : ℕ)
          (raise c i.succ - 1))).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro w hw
      have h := (mem_filter.mp hw).2.2 0
      simp [Words.content] at h
    simp only [hempty, ite_self, sum_const_zero]
    simp
  | succ N ih =>
    rw [card_LW_succ (N := N+1), Fin.sum_univ_succ]
    have hz : Function.update (raise c) 0 (raise c 0 - 1) = c := by
      funext i; cases i <;> simp
    rw [show ((0 : Fin (R+1)) : ℕ) = 0 from rfl,
      ite_eq_left ⟨by simp, raise_anti hc⟩, hz]
    refine ⟨Nat.le_add_right _ _, ?_⟩
    rw [add_mul, one_mul, add_comm]
    refine Nat.add_le_add_right ?_ _
    conv_rhs => rw [card_LW_succ, Fin.sum_univ_succ, mul_add]
    refine le_trans ?_ (Nat.le_add_left _ _)
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    simp only [Fin.val_succ, dec_raise]
    by_cases hpos : 1 ≤ c (i.val+1)
    · rw [ite_eq_left ⟨by simpa, raise_anti hc⟩, ite_eq_left ⟨hpos, hc⟩]
      let d := Function.update c (i.val+1) (c (i.val+1) - 1)
      by_cases hd : ∀ r, d (r+1) ≤ d r
      · exact (ih d hd).2
      · have hr : ¬ ∀ r, raise d (r+1) ≤ raise d r := by
          intro h
          apply hd
          rintro (_ | r)
          · have := hc 0
            simp [d, Function.update_apply]
            split
            · rename_i he; have hi0 : i.val = 0 := by omega
              rw [hi0]; omega
            · omega
          · simpa using h (r+1)
        rw [LW_empty_of_not_antitone hr]
        exact Nat.zero_le _
    · rw [ite_eq_right (fun h => hpos (by simpa using h.1))]; exact Nat.zero_le _

/-- Rectangular dimension comparison for the exact shape used in `h`.
This elementary bound has log loss at most `B log(n+B)`. -/
theorem tableau_ratio {n j : ℕ} (q : Nat.Partition j) (hj : j ≤ n)
    (hq : pfirst q ≤ n-j) (B : ℕ) :
    numSYT ((n-j) :: prows q) ≤ numSYT ((n-j+B) :: prows q) ∧
    numSYT ((n-j+B) :: prows q) ≤ (n+B)^B * numSYT ((n-j) :: prows q) := by
  induction B with
  | zero => simp
  | succ B ih =>
    have hc : ∀ r, cfun (n-j+B) q (r+1) ≤ cfun (n-j+B) q r :=
      anti_cons q (by omega)
    have H := count_raise j (n+B) _ hc
    have he : raise (cfun (n-j+B) q) = cfun (n-j+(B+1)) q := by
      funext i
      cases i <;> simp [cfun, Nat.add_assoc]
    rw [he, card_LW_cfun q (by omega) (by omega) le_rfl,
      card_LW_cfun q (by omega) (by omega) le_rfl] at H
    refine ⟨ih.1.trans H.1, H.2.trans ?_⟩
    rw [pow_succ', mul_assoc]
    refine Nat.mul_le_mul_left _ (ih.2.trans ?_)
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

/-! ## A finite realization of Young's lattice

The levels use row functions with zero padding. The row bound `R` is the
largest allowed index. We only use levels `k ≤ R` in the commutators.
-/

abbrev Rows := ℕ → ℕ

structure Valid (R k : ℕ) (c : Rows) : Prop where
  anti : ∀ i, c (i+1) ≤ c i
  tail : ∀ i, R < i → c i = 0
  size : ∑ i ∈ range (R+1), c i = k

variable {R k : ℕ} {c d : Rows} {i j : ℕ}

lemma Valid.le (hc : Valid R k c) (i : ℕ) : c i ≤ k := by
  by_cases hi : i ≤ R
  · rw [← hc.size]
    exact single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  · rw [hc.tail _ (by omega)]; exact Nat.zero_le _

lemma Valid.last (hc : Valid R k c) (hk : k ≤ R) : c R = 0 := by
  by_contra! he
  have hanti : Antitone c := antitone_nat_of_succ_le hc.anti
  have hlarge : ∑ _i ∈ range (R+1), (1 : ℕ) ≤ ∑ i ∈ range (R+1), c i := by
    refine sum_le_sum fun i hi => le_trans (Nat.one_le_iff_ne_zero.mpr he) ?_
    exact hanti (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [hc.size] at hlarge
  simp at hlarge
  omega

def level (R k : ℕ) : Finset Rows :=
  (univ.image (fun v : Fin (R+1) → Fin (k+1) => fun i : ℕ =>
    if h : i < R+1 then (v ⟨i,h⟩).val else 0)).filter (Valid R k)

@[simp] lemma mem_level : c ∈ level R k ↔ Valid R k c := by
  refine ⟨fun h => (mem_filter.mp h).2, fun hc => mem_filter.mpr ⟨?_, hc⟩⟩
  refine mem_image.mpr ⟨fun i => ⟨c i, Nat.lt_succ_of_le (hc.le i)⟩, mem_univ _, ?_⟩
  funext i
  dsimp
  split
  · rfl
  · exact (hc.tail i (by omega)).symm

lemma level_zero (R : ℕ) : level R 0 = {fun _ => 0} := by
  ext c
  rw [mem_level, mem_singleton]
  constructor
  · intro hc; funext i; exact Nat.eq_zero_of_le_zero (hc.le i)
  · rintro rfl; exact ⟨fun _ => le_rfl, fun _ _ => rfl, by simp⟩

def inc (c : Rows) (i : ℕ) : Rows := fun r => c r + if r = i then 1 else 0
def dec (c : Rows) (i : ℕ) : Rows := Function.update c i (c i - 1)

@[simp] lemma inc_same (c : Rows) (i : ℕ) : inc c i i = c i + 1 := by simp [inc]
@[simp] lemma inc_ne (c : Rows) (h : j ≠ i) : inc c i j = c j := by simp [inc, h]
@[simp] lemma dec_same (c : Rows) (i : ℕ) : dec c i i = c i - 1 := by simp [dec]
@[simp] lemma dec_ne (c : Rows) (h : j ≠ i) : dec c i j = c j := by simp [dec, h]
@[simp] lemma dec_inc (c : Rows) (i : ℕ) : dec (inc c i) i = c := by
  funext j; by_cases h : j = i <;> simp [h]
lemma inc_dec (hi : 0 < c i) : inc (dec c i) i = c := by
  funext j; by_cases h : j = i
  · subst h; simp; omega
  · simp [h]

lemma inc_inj (c : Rows) : Function.Injective (inc c) := by
  intro i j h
  by_contra hij
  have := congrFun h i
  simp [hij] at this

lemma dec_inj {i j : ℕ} (hi : 0 < c i) (h : dec c i = dec c j) : i = j := by
  by_contra hij
  have := congrFun h i
  simp [hij] at this
  omega

def CanAdd (c : Rows) (i : ℕ) : Prop := i = 0 ∨ c i < c (i-1)
def CanRem (c : Rows) (i : ℕ) : Prop := c (i+1) < c i

lemma CanRem.pos (hi : CanRem c i) : 0 < c i := (Nat.zero_le _).trans_lt hi

lemma inc_anti (hc : Valid R k c) : (∀ r, inc c i (r+1) ≤ inc c i r) ↔ CanAdd c i := by
  constructor
  · intro h
    cases i with
    | zero => exact Or.inl rfl
    | succ i =>
      have := h i
      simp at this
      exact Or.inr this
  · intro h r
    have := hc.anti r
    by_cases he : r+1 = i
    · subst i
      simp [CanAdd] at h
      simp; omega
    rw [inc_ne _ he]
    simp only [inc]
    omega

lemma dec_anti (hc : Valid R k c) (hi : 0 < c i) :
    (∀ r, dec c i (r+1) ≤ dec c i r) ↔ CanRem c i := by
  constructor
  · intro h
    have := h i
    rw [dec_same, dec_ne _ (by omega)] at this
    unfold CanRem; omega
  · intro h r
    have := hc.anti r
    by_cases he : r = i
    · subst i; rw [dec_same, dec_ne _ (by omega)]; unfold CanRem at h; omega
    rw [dec_ne _ he]
    by_cases he' : r+1 = i
    · subst i; rw [dec_same]; omega
    rw [dec_ne _ he']; exact this

lemma size_inc (c : Rows) (hi : i ∈ range (R+1)) :
    ∑ r ∈ range (R+1), inc c i r = (∑ r ∈ range (R+1), c r) + 1 := by
  simp [inc, sum_add_distrib, hi]

lemma Valid.inc_iff (hc : Valid R k c) (hi : i ∈ range (R+1)) :
    Valid R (k+1) (inc c i) ↔ CanAdd c i := by
  refine ⟨fun h => (inc_anti hc).mp h.anti, fun h =>
    ⟨(inc_anti hc).mpr h, fun j hj => ?_, by rw [size_inc _ hi, hc.size]⟩⟩
  have := mem_range.mp hi
  rw [inc_ne _ (by omega), hc.tail j hj]

lemma Valid.dec_iff (hc : Valid R k c) (hi : i ∈ range (R+1)) (hp : 0 < c i) :
    Valid R (k-1) (dec c i) ↔ CanRem c i := by
  refine ⟨fun h => (dec_anti hc hp).mp h.anti, fun h =>
    ⟨(dec_anti hc hp).mpr h, fun j hj => ?_, ?_⟩⟩
  · have := mem_range.mp hi
    rw [dec_ne _ (by omega), hc.tail j hj]
  · have hs := size_inc (dec c i) hi
    rw [inc_dec hp, hc.size] at hs
    omega

def Edge (R : ℕ) (c d : Rows) : Prop := ∃ i ∈ range (R+1), inc c i = d

def upper (R k : ℕ) (c : Rows) : Finset Rows := (level R (k+1)).filter (Edge R c)
def lower (R k : ℕ) (c : Rows) : Finset Rows := (level R (k-1)).filter (fun d => Edge R d c)

@[simp] lemma mem_upper : d ∈ upper R k c ↔ Valid R (k+1) d ∧ Edge R c d := by
  simp [upper]

@[simp] lemma mem_lower : d ∈ lower R k c ↔ Valid R (k-1) d ∧ Edge R d c := by
  simp [lower]

lemma sum_upper (hc : Valid R k c) (f : Rows → ℝ) :
    ∑ d ∈ upper R k c, f d =
      ∑ i ∈ range (R+1), if CanAdd c i then f (inc c i) else 0 := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun i _ => inc c i) ?_ (fun _ _ _ _ h => inc_inj c h) ?_ (fun _ _ => rfl)
  · intro i hi
    obtain ⟨hi,ha⟩ := mem_filter.mp hi
    exact mem_upper.mpr ⟨(hc.inc_iff hi).mpr ha, i, hi, rfl⟩
  · intro d hd
    obtain ⟨hv,i,hi,rfl⟩ := mem_upper.mp hd
    exact ⟨i,mem_filter.mpr ⟨hi,(hc.inc_iff hi).mp hv⟩,rfl⟩

lemma sum_lower (hc : Valid R k c) (f : Rows → ℝ) :
    ∑ d ∈ lower R k c, f d =
      ∑ i ∈ range (R+1), if CanRem c i then f (dec c i) else 0 := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun i _ => dec c i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    obtain ⟨hi,ha⟩ := mem_filter.mp hi
    exact mem_lower.mpr ⟨(hc.dec_iff hi ha.pos).mpr ha, i, hi, inc_dec ha.pos⟩
  · intro i hi j _ h
    exact dec_inj (mem_filter.mp hi).2.pos h
  · intro d hd
    obtain ⟨hv,i,hi,he⟩ := mem_lower.mp hd
    have hp : 0 < c i := by rw [← he, inc_same]; omega
    have hdec : dec c i = d := by rw [← he, dec_inc]
    exact ⟨i,mem_filter.mpr ⟨hi,(hc.dec_iff hi hp).mp (by rwa [hdec])⟩,hdec⟩

/-! ## Young-lattice diamonds and the commutator kernel -/

abbrev Weight := Rows → Rows → ℝ

def unitW : Weight := fun _ _ => 1
def diffW (F : Rows → ℝ) : Weight := fun a b => F b - F a

/-- The kernel of `D U_w - U_w D`, where the lowering operator is unweighted. -/
def comm (R k : ℕ) (w : Weight) (c d : Rows) : ℝ :=
    (∑ u ∈ upper R k c ∩ upper R k d, w d u) -
      ∑ l ∈ lower R k c ∩ lower R k d, w l c

lemma comm_diag (hc : Valid R k c) (w : Weight) :
    comm R k w c c =
      (∑ i ∈ range (R+1), if CanAdd c i then w c (inc c i) else 0) -
        ∑ i ∈ range (R+1), if CanRem c i then w (dec c i) c else 0 := by
  rw [comm, inter_self, inter_self, sum_upper hc, sum_lower hc]

lemma inc_comm (c : Rows) (i j : ℕ) : inc (inc c i) j = inc (inc c j) i := by
  funext r; simp only [inc]; omega

lemma both_max {u : Rows} (hne : c ≠ d) (hu : u ∈ upper R k c ∩ upper R k d) :
    u = c ⊔ d := by
  obtain ⟨hc,hd⟩ := mem_inter.mp hu
  obtain ⟨_,i,_,rfl⟩ := mem_upper.mp hc
  obtain ⟨_,j,_,he⟩ := mem_upper.mp hd
  have h : i ≠ j := by
    rintro rfl
    have := congrArg (fun l => dec l i) he
    simp at this
    exact hne this.symm
  funext r
  rw [Pi.sup_apply]
  have := congrFun he r
  simp only [inc] at *
  split_ifs at * <;> omega

lemma both_min {l : Rows} (hne : c ≠ d) (hl : l ∈ lower R k c ∩ lower R k d) :
    l = c ⊓ d := by
  obtain ⟨hc,hd⟩ := mem_inter.mp hl
  obtain ⟨_,i,_,rfl⟩ := mem_lower.mp hc
  obtain ⟨_,j,_,rfl⟩ := mem_lower.mp hd
  have h : i ≠ j := by rintro rfl; exact hne rfl
  funext r
  rw [Pi.inf_apply]
  simp only [inc]
  split_ifs <;> omega

lemma lower_of_both_upper (hc : Valid R k c) (hd : Valid R k d) (hne : c ≠ d)
    {u : Rows} (hu : u ∈ upper R k c ∩ upper R k d) :
    (lower R k c ∩ lower R k d).Nonempty := by
  obtain ⟨huc,hud⟩ := mem_inter.mp hu
  obtain ⟨_,j,hj,rfl⟩ := mem_upper.mp huc
  obtain ⟨_,i,hi,he⟩ := mem_upper.mp hud
  have hij : i ≠ j := by
    rintro rfl
    have := congrArg (fun l => dec l i) he
    simp at this
    exact hne this.symm
  have hci : d i + 1 = c i := by simpa [hij] using congrFun he i
  have hdj : c j + 1 = d j := by simpa [Ne.symm hij] using (congrFun he j).symm
  have hr : CanRem c i := by
    have h := congrFun he (i+1)
    rw [inc_ne _ (by omega)] at h
    have := hd.anti i
    simp only [inc] at h
    unfold CanRem; omega
  have hdec : dec c i = dec d j := by
    funext r
    by_cases hri : r = i
    · subst r; rw [dec_same, dec_ne _ hij]; omega
    by_cases hrj : r = j
    · subst r; rw [dec_same, dec_ne _ (Ne.symm hij)]; omega
    rw [dec_ne _ hri, dec_ne _ hrj]
    simpa [hri, hrj] using (congrFun he r).symm
  have hv := (hc.dec_iff hi hr.pos).mpr hr
  refine ⟨dec c i, mem_inter.mpr ⟨mem_lower.mpr ⟨hv,i,hi,inc_dec hr.pos⟩,
    mem_lower.mpr ⟨hv,j,hj,?_⟩⟩⟩
  rw [hdec, inc_dec (show 0 < d j by omega)]

lemma upper_of_both_lower (hc : Valid R k c) (hd : Valid R k d) (hne : c ≠ d)
    {l : Rows} (hl : l ∈ lower R k c ∩ lower R k d) :
    ∃ i ∈ range (R+1), ∃ j ∈ range (R+1), i ≠ j ∧ inc l i = c ∧ inc l j = d ∧
      inc c j ∈ upper R k c ∩ upper R k d := by
  obtain ⟨hlc,hld⟩ := mem_inter.mp hl
  obtain ⟨hv,i,hi,rfl⟩ := mem_lower.mp hlc
  obtain ⟨_,j,hj,rfl⟩ := mem_lower.mp hld
  have hij : i ≠ j := by rintro rfl; exact hne rfl
  have ha : CanAdd (inc l i) j := by
    rcases (inc_anti hv).mp hd.anti with hj0 | hs
    · exact Or.inl hj0
    right
    rw [inc_ne _ (Ne.symm hij)]
    simp only [inc]; omega
  have hu := (hc.inc_iff hj).mpr ha
  exact ⟨i,hi,j,hj,hij,rfl,rfl,mem_inter.mpr ⟨mem_upper.mpr ⟨hu,j,hj,rfl⟩,
    mem_upper.mpr ⟨hu,i,hi,inc_comm l j i⟩⟩⟩

/-- Off the diagonal all nonzero entries come from one box transfer. -/
lemma comm_off (hc : Valid R k c) (hd : Valid R k d) (hne : c ≠ d) (w : Weight) :
    comm R k w c d = 0 ∨
    ∃ i ∈ range (R+1), ∃ j ∈ range (R+1), i ≠ j ∧ 0 < c i ∧
      inc (dec c i) j = d ∧
      comm R k w c d = w d (inc c j) - w (dec c i) c := by
  by_cases h : (lower R k c ∩ lower R k d).Nonempty
  · obtain ⟨l,hl⟩ := h
    obtain ⟨i,hi,j,hj,hij,he,he',hu⟩ := upper_of_both_lower hc hd hne hl
    have hdc : dec c i = l := by rw [← he, dec_inc]
    have hci : 0 < c i := by rw [← he, inc_same]; omega
    have hs : upper R k c ∩ upper R k d = {inc c j} := by
      ext u
      rw [mem_singleton]
      exact ⟨fun h => (both_max hne h).trans (both_max hne hu).symm, fun h => h.symm ▸ hu⟩
    have ht : lower R k c ∩ lower R k d = {l} := by
      ext l'
      rw [mem_singleton]
      exact ⟨fun h => (both_min hne h).trans (both_min hne hl).symm, fun h => h.symm ▸ hl⟩
    right
    refine ⟨i,hi,j,hj,hij,hci,by rwa [hdc],?_⟩
    rw [comm, hs, ht, sum_singleton, sum_singleton, hdc]
  · have hu : ¬ (upper R k c ∩ upper R k d).Nonempty :=
      fun ⟨_,h'⟩ => h (lower_of_both_upper hc hd hne h')
    left
    rw [comm, not_nonempty_iff_eq_empty.mp h, not_nonempty_iff_eq_empty.mp hu]
    simp

lemma comm_unit_off (hc : Valid R k c) (hd : Valid R k d) (hne : c ≠ d) :
    comm R k unitW c d = 0 := by
  rcases comm_off hc hd hne unitW with h | ⟨_,_,_,_,_,_,_,h⟩
  · exact h
  · rw [h, unitW, unitW, sub_self]

lemma comm_diff_symm (hc : Valid R k c) (hd : Valid R k d) (F : Rows → ℝ) :
    comm R k (diffW F) c d = comm R k (diffW F) d c := by
  by_cases hne : c = d
  · rw [hne]
  have he := comm_unit_off hc hd hne
  simp only [comm, unitW, sum_const, nsmul_eq_mul, mul_one, sub_eq_zero] at he
  rw [comm, comm, inter_comm (upper R k d), inter_comm (lower R k d)]
  simp only [diffW, sum_sub_distrib, sum_const, nsmul_eq_mul, he]
  ring

lemma comm_diag_sum (hc : Valid R k c) (hk : k ≤ R) (w : Weight)
    (a b : ℕ → ℝ) (ha : ∀ i ∈ range (R+1), w c (inc c i) = a i)
    (hb : ∀ i ∈ range (R+1), CanRem c i → w (dec c i) c = b i) :
    comm R k w c c = (∑ i ∈ range (R+1), (a i - b i)) + b R +
      ∑ i ∈ range R, if CanRem c i then 0 else b i - a (i+1) := by
  have hlast : ¬ CanRem c R := by simp [CanRem, hc.last hk]
  have hcan (i : ℕ) : CanAdd c (i+1) ↔ CanRem c i := by simp [CanAdd, CanRem]
  have hhi : (∑ i ∈ range (R+1), if CanAdd c i then w c (inc c i) else 0) =
      ∑ i ∈ range (R+1), if CanAdd c i then a i else 0 := by
    refine sum_congr rfl fun i hi => ?_
    rw [ha i hi]
  have hlo : (∑ i ∈ range (R+1), if CanRem c i then w (dec c i) c else 0) =
      ∑ i ∈ range (R+1), if CanRem c i then b i else 0 := by
    refine sum_congr rfl fun i hi => ?_
    split
    · exact hb i hi ‹_›
    · rfl
  rw [comm_diag hc, hhi, hlo, sum_sub_distrib]
  rw [sum_range_succ', sum_range_succ (fun i => if CanRem c i then b i else 0),
    sum_range_succ' a, sum_range_succ b]
  simp only [hcan, ite_eq_left (show CanAdd c 0 from Or.inl rfl), ite_eq_right hlast]
  have he : ∑ i ∈ range R, (if CanRem c i then 0 else b i - a (i+1)) =
      (∑ i ∈ range R, b i) - (∑ i ∈ range R, a (i+1)) +
      ((∑ i ∈ range R, if CanRem c i then a (i+1) else 0) -
        ∑ i ∈ range R, if CanRem c i then b i else 0) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split <;> ring
  rw [he]; ring

lemma comm_unit_diag (hc : Valid R k c) (hk : k ≤ R) : comm R k unitW c c = 1 := by
  rw [comm_diag_sum hc hk unitW (fun _ => 1) (fun _ => 1)
    (fun _ _ => rfl) (fun _ _ _ => rfl)]
  simp

/-- The unweighted Young lattice has differential constant one. -/
theorem young_differential (hc : Valid R k c) (hd : Valid R k d) (hk : k ≤ R) :
    comm R k unitW c d = if c = d then 1 else 0 := by
  by_cases h : c = d
  · subst d; simp [comm_unit_diag hc hk]
  · rw [ite_eq_right h, comm_unit_off hc hd h]

/-! ## One- and two-particle weights

Index rows at zero. The weight of row `i` is `q^(c i - i)`. The geometric
tail after the last stored row is explicit, so all sums below are finite.
-/

def z (q : ℝ) (c : Rows) (i : ℕ) : ℝ := q ^ (c i) / q ^ i
def tailW (R : ℕ) (q : ℝ) : ℝ := 1 / q^R / (q-1)
def oneW (R : ℕ) (q : ℝ) (c : Rows) : ℝ := (∑ i ∈ range (R+1), z q c i) + tailW R q
def pairW (R : ℕ) (q : ℝ) (c : Rows) : ℝ := (oneW R q c)^2 - oneW R (q^2) c
def tilt (q : ℝ) : ℝ := (q-1)^2 / q

variable {q : ℝ}

lemma z_pos (hq : 1 < q) (c : Rows) (i : ℕ) : 0 < z q c i := by
  have h0 : 0 < q := by linarith
  unfold z; positivity

lemma tail_pos (hq : 1 < q) (R : ℕ) : 0 < tailW R q := by
  have h0 : 0 < q := by linarith
  unfold tailW; positivity

lemma tilt_pos (hq : 1 < q) : 0 < tilt q := by
  have h0 : 0 < q := by linarith
  unfold tilt; positivity

lemma one_pos (hq : 1 < q) (R : ℕ) (c : Rows) : 0 < oneW R q c :=
  add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => (z_pos hq _ _).le) (tail_pos hq _)

lemma z_square (q : ℝ) (c : Rows) (i : ℕ) : z (q^2) c i = (z q c i)^2 := by
  rw [z, z, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    Nat.mul_comm 2, Nat.mul_comm 2]

lemma z_inc (q : ℝ) (c : Rows) (i : ℕ) : z q (inc c i) i = q * z q c i := by
  rw [z, inc_same, pow_succ, z]; ring

lemma z_dec (hq : 1 < q) (hp : 0 < c i) : z q (dec c i) i = z q c i / q := by
  have h0 : q ≠ 0 := by linarith
  rw [eq_div_iff h0, mul_comm, ← z_inc, inc_dec hp]

lemma z_ne_inc (q : ℝ) (c : Rows) (hne : j ≠ i) : z q (inc c i) j = z q c j := by
  rw [z, inc_ne c hne, z]

lemma z_ne_dec (q : ℝ) (c : Rows) (hne : j ≠ i) : z q (dec c i) j = z q c j := by
  rw [z, dec_ne c hne, z]

lemma one_inc (q : ℝ) (c : Rows) (hi : i ∈ range (R+1)) :
    oneW R q (inc c i) = oneW R q c + (q-1) * z q c i := by
  have he : ∑ j ∈ (range (R+1)).erase i, z q (inc c i) j =
      ∑ j ∈ (range (R+1)).erase i, z q c j :=
    sum_congr rfl fun j hj => z_ne_inc q c (mem_erase.mp hj).1
  unfold oneW
  rw [← add_sum_erase _ (z q (inc c i)) hi, ← add_sum_erase _ (z q c) hi, he, z_inc]
  ring

lemma one_dec (hq : 1 < q) (hi : i ∈ range (R+1)) (hp : 0 < c i) :
    oneW R q (dec c i) = oneW R q c - (q-1) * (z q c i / q) := by
  have h := one_inc q (dec c i) hi
  rw [inc_dec hp, z_dec hq hp] at h
  linarith

lemma pair_inc (q : ℝ) (c : Rows) (hi : i ∈ range (R+1)) :
    pairW R q (inc c i) = pairW R q c + 2*(q-1)*z q c i*(oneW R q c - z q c i) := by
  unfold pairW
  rw [one_inc q c hi, one_inc (q^2) c hi, z_square]; ring

lemma pair_dec (hq : 1 < q) (hi : i ∈ range (R+1)) (hp : 0 < c i) :
    pairW R q (dec c i) = pairW R q c -
      2*(q-1)*(z q c i / q)*(oneW R q c - z q c i) := by
  have h := pair_inc q (dec c i) hi
  rw [inc_dec hp, z_dec hq hp, one_dec hq hi hp] at h
  have he : oneW R q c - (q-1)*(z q c i / q) - z q c i / q =
      oneW R q c - z q c i := by
    have : q ≠ 0 := by linarith
    field_simp; ring
  rw [he] at h
  linarith

lemma forced_z (hc : Valid R k c) (h : ¬ CanRem c i) (q : ℝ) :
    z q c (i+1) = z q c i / q := by
  have he := hc.anti i
  unfold CanRem at h
  rw [z, z, show c (i+1) = c i by omega, pow_succ, div_div]

lemma top_tail (hc : Valid R k c) (hk : k ≤ R) (hq : 1 < q) :
    (q-1) * (z q c R / q) = tilt q * tailW R q := by
  have h0 : 0 < q := by linarith
  have h1 : 0 < q-1 := by linarith
  rw [z, hc.last hk, pow_zero, tilt, tailW]
  field_simp

lemma one_diag (hc : Valid R k c) (hk : k ≤ R) (hq : 1 < q) :
    comm R k (diffW (oneW R q)) c c = tilt q * oneW R q c := by
  have h0 : 0 < q := by linarith
  rw [comm_diag_sum hc hk (diffW (oneW R q)) (fun i => (q-1)*z q c i)
    (fun i => (q-1)*(z q c i / q)) (fun i hi => by
      rw [diffW, one_inc q _ hi]; ring)
    (fun i hi hp => by rw [diffW, one_dec hq hi hp.pos]; ring)]
  have he : ∀ i, (q-1)*z q c i - (q-1)*(z q c i / q) = tilt q * z q c i := by
    intro i; rw [tilt]; field_simp
  have hz : ∀ i, (if CanRem c i then 0 else
      (q-1)*(z q c i / q) - (q-1)*z q c (i+1)) = 0 := by
    intro i; split
    · rfl
    · rw [forced_z hc ‹_›, sub_self]
  simp only [he, hz, sum_const_zero, add_zero, top_tail hc hk hq, oneW, mul_add, mul_sum]

lemma one_off (hc : Valid R k c) (hd : Valid R k d) (hne : c ≠ d) (q : ℝ) :
    comm R k (diffW (oneW R q)) c d = 0 := by
  rcases comm_off hc hd hne (diffW (oneW R q)) with h | ⟨i,hi,j,hj,hij,hp,rfl,h⟩
  · exact h
  rw [h, diffW, diffW, one_inc q c hj, one_inc q (dec c i) hj,
    z_ne_dec q c (Ne.symm hij)]
  ring

theorem one_comm (hc : Valid R k c) (hd : Valid R k d) (hk : k ≤ R) (hq : 1 < q) :
    comm R k (diffW (oneW R q)) c d = if c = d then tilt q * oneW R q c else 0 := by
  by_cases h : c = d
  · subst d; simp [one_diag hc hk hq]
  · rw [ite_eq_right h, one_off hc hd h q]

lemma pair_split (R : ℕ) (q : ℝ) (c : Rows) :
    pairW R q c = (∑ i ∈ range (R+1), z q c i * (oneW R q c - z q c i)) +
      (tailW R q * oneW R q c - tailW R (q^2)) := by
  simp only [pairW, oneW, z_square, mul_sub, sum_sub_distrib, ← sum_mul,
    ← sq]
  ring

lemma tail_sq_le (R : ℕ) (hq : 1 < q) : tailW R (q^2) ≤ (tailW R q)^2 := by
  have h0 : 0 < q := by linarith
  have h1 : 0 < q-1 := by linarith
  have h2 : 0 < q^2-1 := by nlinarith
  unfold tailW
  rw [← pow_mul, Nat.mul_comm 2, pow_mul]
  field_simp
  nlinarith

lemma z_ge_tail_ratio (R : ℕ) (hq : 1 < q) (c : Rows) :
    tailW R (q^2) ≤ tailW R q * z q c R := by
  have h0 : 0 < q := by linarith
  have h1 : 0 < q-1 := by linarith
  have h2 : 0 < q^2-1 := by nlinarith
  have hpow : 1 ≤ q^(c R) := one_le_pow₀ hq.le
  unfold tailW z
  rw [← pow_mul, Nat.mul_comm 2, pow_mul]
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hpow) h2.le]

lemma tail_le_one (R : ℕ) (hq : 1 < q) (c : Rows) : tailW R q ≤ oneW R q c :=
  le_add_of_nonneg_left (sum_nonneg fun _ _ => (z_pos hq _ _).le)

lemma pair_tail_nonneg (R : ℕ) (hq : 1 < q) (c : Rows) :
    0 ≤ tailW R q * oneW R q c - tailW R (q^2) := by
  refine sub_nonneg.mpr ((tail_sq_le R hq).trans ?_)
  rw [sq]
  exact mul_le_mul_of_nonneg_left (tail_le_one R hq c) (tail_pos hq R).le

lemma pair_diag (hc : Valid R k c) (hk : k ≤ R) (hq : 1 < q) :
    comm R k (diffW (pairW R q)) c c ≤ 2 * tilt q * pairW R q c := by
  have h0 : 0 < q := by linarith
  have h1 : 0 < q-1 := by linarith
  let a (i : ℕ) := 2*(q-1)*z q c i*(oneW R q c - z q c i)
  let b (i : ℕ) := 2*(q-1)*(z q c i / q)*(oneW R q c - z q c i)
  rw [comm_diag_sum hc hk (diffW (pairW R q)) a b
    (fun i hi => by rw [diffW, pair_inc q _ hi]; dsimp [a]; ring)
    (fun i hi hp => by rw [diffW, pair_dec hq hi hp.pos]; dsimp [b]; ring)]
  have he (i : ℕ) : a i - b i = 2 * tilt q * (z q c i * (oneW R q c - z q c i)) := by
    dsimp [a,b,tilt]
    field_simp
  have hz : (∑ i ∈ range R, if CanRem c i then 0 else b i - a (i+1)) ≤ 0 := by
    refine sum_nonpos fun i _ => ?_
    split
    · exact le_rfl
    · apply sub_nonpos.mpr
      dsimp [a,b]
      rw [forced_z hc ‹_›]
      have hp := z_pos hq c i
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sub_le_sub_left (div_le_self hp.le hq.le) _
  have hlast : b R ≤ 2 * tilt q * (tailW R q * oneW R q c - tailW R (q^2)) := by
    have heq : b R = 2 * tilt q * (tailW R q * (oneW R q c - z q c R)) := by
      dsimp [b]; rw [mul_assoc 2 (tilt q), ← mul_assoc (tilt q), ← top_tail hc hk hq]; ring
    rw [heq]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (tilt_pos hq).le)
    rw [mul_sub]
    exact sub_le_sub_left (z_ge_tail_ratio R hq c) _
  refine (add_le_of_nonpos_right hz).trans ?_
  rw [pair_split, mul_add, mul_sum]
  simp only [he]
  exact add_le_add le_rfl hlast

lemma pair_transfer (hc : Valid R k c) (hd : Valid R k d) (hne : c ≠ d) (hq : 1 < q) :
    comm R k (diffW (pairW R q)) c d = 0 ∨
    ∃ i ∈ range (R+1), ∃ j ∈ range (R+1), i ≠ j ∧ inc (dec c i) j = d ∧
      comm R k (diffW (pairW R q)) c d = 2 * tilt q * z q c i * z q c j := by
  rcases comm_off hc hd hne (diffW (pairW R q)) with h | ⟨i,hi,j,hj,hij,hp,rfl,h⟩
  · exact Or.inl h
  right
  refine ⟨i,hi,j,hj,hij,rfl,?_⟩
  rw [h, diffW, diffW, pair_inc q c hj, pair_inc q (dec c i) hj,
    z_ne_dec q c (Ne.symm hij), one_dec hq hi hp, tilt]
  ring

def storedPairs (R : ℕ) (q : ℝ) (c : Rows) : ℝ :=
  ∑ i ∈ range (R+1), ∑ j ∈ (range (R+1)).erase i, z q c i * z q c j

lemma storedPairs_le (R : ℕ) (hq : 1 < q) (c : Rows) :
    storedPairs R q c ≤ pairW R q c := by
  rw [pair_split]
  refine le_trans ?_ (le_add_of_nonneg_right (pair_tail_nonneg R hq c))
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (z_pos hq c i).le
  rw [oneW, ← add_sum_erase _ (z q c) hi]
  linarith [tail_pos hq R]

lemma pair_ge (hq : 1 < q) (c : Rows) (hi : i ∈ range (R+1)) (hj : j ∈ range (R+1))
    (hne : j ≠ i) : z q c i * z q c j ≤ pairW R q c := by
  refine le_trans ?_ (storedPairs_le R hq c)
  have hpos (i j : ℕ) := mul_nonneg (z_pos hq c i).le (z_pos hq c j).le
  unfold storedPairs
  exact (single_le_sum (f := fun j => z q c i * z q c j) (fun j _ => hpos i j)
    (mem_erase.mpr ⟨hne,hj⟩)).trans (single_le_sum
      (f := fun i => ∑ j ∈ (range (R+1)).erase i, z q c i * z q c j)
      (fun i _ => sum_nonneg fun j _ => hpos i j) hi)

lemma pair_nonneg (R : ℕ) (hq : 1 < q) (c : Rows) : 0 ≤ pairW R q c := by
  refine le_trans ?_ (storedPairs_le R hq c)
  exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (z_pos hq c i).le (z_pos hq c j).le

lemma pair_off_nonneg (hc : Valid R k c) (hd : Valid R k d) (hne : c ≠ d) (hq : 1 < q) :
    0 ≤ comm R k (diffW (pairW R q)) c d := by
  rcases pair_transfer hc hd hne hq with h | ⟨i,_,j,_,_,_,h⟩
  · exact h.ge
  rw [h]
  have := z_pos hq c i
  have := z_pos hq c j
  have := tilt_pos hq
  positivity

lemma pair_off_le (hc : Valid R k c) (hd : Valid R k d) (hne : c ≠ d) (hq : 1 < q) :
    comm R k (diffW (pairW R q)) c d ≤
      ∑ i ∈ range (R+1), ∑ j ∈ (range (R+1)).erase i,
        if d = inc (dec c i) j then 2 * tilt q * z q c i * z q c j else 0 := by
  have hpos (i j : ℕ) :
      0 ≤ if d = inc (dec c i) j then 2 * tilt q * z q c i * z q c j else 0 := by
    have := z_pos hq c i
    have := z_pos hq c j
    have := tilt_pos hq
    split <;> positivity
  rcases pair_transfer hc hd hne hq with h | ⟨i,hi,j,hj,hij,he,h⟩
  · rw [h]; exact sum_nonneg fun i _ => sum_nonneg fun j _ => hpos i j
  rw [h]
  refine le_trans ?_ (single_le_sum (fun a _ => sum_nonneg fun b _ => hpos a b) hi)
  refine le_trans ?_ (single_le_sum (fun b _ => hpos i b) (mem_erase.mpr ⟨Ne.symm hij,hj⟩))
  rw [ite_eq_left he.symm]

/-- Each off-diagonal transfer corresponds to one ordered pair of distinct rows. -/
lemma pair_off_sum (hc : Valid R k c) (hq : 1 < q) :
    ∑ d ∈ (level R k).erase c, comm R k (diffW (pairW R q)) c d ≤
      2 * tilt q * pairW R q c := by
  refine le_trans (sum_le_sum (fun d hd => pair_off_le hc
    (mem_level.mp (mem_erase.mp hd).2) (Ne.symm (mem_erase.mp hd).1) hq)) ?_
  have ht := tilt_pos hq
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (storedPairs_le R hq c)
    (mul_nonneg (by norm_num) ht.le))
  rw [sum_comm, storedPairs, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [sum_ite_eq', ← mul_assoc]
  split
  · exact le_rfl
  · have := z_pos hq c i
    have := z_pos hq c j
    positivity

theorem pair_row_bound (hc : Valid R k c) (hk : k ≤ R) (hq : 1 < q) :
    ∑ d ∈ level R k, comm R k (diffW (pairW R q)) c d ≤
      4 * tilt q * pairW R q c := by
  rw [← add_sum_erase _ _ (mem_level.mpr hc)]
  linarith [pair_off_sum hc hq, pair_diag hc hk hq]

/-! ## The level vectors and the two moment recurrences -/

/-- Coordinates of the `k`th power of the raising operator on the empty shape. -/
def paths (R k : ℕ) (c : Rows) : ℝ := (LW k (R+1) c).card

lemma paths_zero (R : ℕ) : paths R 0 (fun _ => 0) = 1 := by simp [paths,LW_zero]

lemma paths_up (hc : Valid R (k+1) c) :
    ∑ l ∈ lower R (k+1) c, paths R k l = paths R (k+1) c := by
  rw [sum_lower hc]
  unfold paths
  rw [card_LW_succ, Nat.cast_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => ((if 1 ≤ c i ∧ ∀ r, c (r+1) ≤ c r then
    (LW k (R+1) (Function.update c i (c i-1))).card else 0 : ℕ) : ℝ)) (R+1)]
  refine sum_congr rfl fun i hi => ?_
  by_cases h : CanRem c i
  · rw [ite_eq_left h, ite_eq_left ⟨h.pos,hc.anti⟩]; rfl
  rw [ite_eq_right h]
  split
  · rename_i hp
    have hbad : ¬ ∀ r, dec c i (r+1) ≤ dec c i r := fun hn =>
      h ((dec_anti hc hp.1).mp hn)
    rw [← show dec c i = Function.update c i (c i-1) from rfl,
      LW_empty_of_not_antitone hbad, Nat.cast_zero]
  · simp

lemma pos_of_lower (hc : Valid R k c) (hl : d ∈ lower R k c) : 0 < k := by
  obtain ⟨_,i,hi,he⟩ := mem_lower.mp hl
  have := size_inc d hi
  rw [he, hc.size] at this
  omega

lemma lower_zero (hc : Valid R 0 c) : lower R 0 c = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  exact fun _ hl => Nat.lt_irrefl 0 (pos_of_lower hc hl)

lemma sum_edges (R k : ℕ) (F : Rows → Rows → ℝ) :
    ∑ c ∈ level R k, ∑ d ∈ upper R k c, F c d =
      ∑ d ∈ level R (k+1), ∑ c ∈ lower R (k+1) d, F c d := by
  simp only [upper, lower, Nat.add_sub_cancel, sum_filter]
  rw [sum_comm]

lemma sum_overlap (s t : Finset Rows) (nb : Rows → Finset Rows) (F : Rows → Rows → ℝ) :
    (∑ d ∈ s, ∑ a ∈ t ∩ nb d, F d a) =
    ∑ a ∈ t, ∑ d ∈ s.filter (fun d => a ∈ nb d), F d a := by
  have hf (d : Rows) : t ∩ nb d = t.filter (fun a => a ∈ nb d) := by ext; simp
  simp only [hf, sum_filter]
  rw [sum_comm]

lemma comm_action (hc : Valid R k c) (w : Weight) (v : Rows → ℝ) :
    ∑ d ∈ level R k, comm R k w c d * v d =
      (∑ u ∈ upper R k c, ∑ d ∈ lower R (k+1) u, w d u * v d) -
      ∑ l ∈ lower R k c, w l c * ∑ d ∈ upper R (k-1) l, v d := by
  simp only [comm, sub_mul, sum_mul, sum_sub_distrib]
  congr 1
  · rw [sum_overlap (level R k) (upper R k c) (upper R k) (fun d u => w d u * v d)]
    refine sum_congr rfl fun u hu => ?_
    have hv := (mem_upper.mp hu).1
    simp only [mem_upper, hv, true_and, lower, Nat.add_sub_cancel]
  · rw [sum_overlap (level R k) (lower R k c) (lower R k) (fun d l => w l c * v d)]
    refine sum_congr rfl fun l hl => ?_
    have hv := (mem_lower.mp hl).1
    have hpos := pos_of_lower hc hl
    simp only [mem_lower, hv, true_and, upper, Nat.sub_add_cancel hpos, mul_sum]

lemma unit_action (hc : Valid R k c) (hk : k ≤ R) :
    (∑ u ∈ upper R k c, paths R (k+1) u) -
    (∑ l ∈ lower R k c, ∑ d ∈ upper R (k-1) l, paths R k d) = paths R k c := by
  have h := comm_action hc unitW (paths R k)
  have he : ∑ d ∈ level R k, comm R k unitW c d * paths R k d = paths R k c := by
    rw [sum_eq_single_of_mem c (mem_level.mpr hc)]
    · rw [comm_unit_diag hc hk, one_mul]
    · intro d hd hne
      rw [comm_unit_off hc (mem_level.mp hd) (Ne.symm hne), zero_mul]
  rw [he] at h
  simp only [unitW, one_mul] at h
  rw [h]
  congr 1
  exact sum_congr rfl fun u hu => (paths_up (mem_upper.mp hu).1).symm

/-- Downward branching, derived from the differential identity. -/
theorem paths_down (hc : Valid R k c) (hk : k ≤ R) :
    ∑ u ∈ upper R k c, paths R (k+1) u = (k+1 : ℝ) * paths R k c := by
  induction k generalizing c with
  | zero =>
    have h := unit_action hc hk
    rw [lower_zero hc, sum_empty, sub_zero] at h
    simpa using h
  | succ k ih =>
    have h := unit_action hc hk
    have he : ∑ l ∈ lower R (k+1) c, ∑ d ∈ upper R k l, paths R (k+1) d =
        (k+1 : ℝ) * paths R (k+1) c := by
      rw [← paths_up hc, mul_sum]
      refine sum_congr rfl fun l hl => ?_
      exact ih (mem_lower.mp hl).1 (by omega)
    rw [Nat.add_sub_cancel, he] at h
    rw [Nat.cast_succ]; linarith

def moment (R k : ℕ) (F : Rows → ℝ) : ℝ :=
  ∑ c ∈ level R k, (paths R k c)^2 * F c

def weightedUp (R k : ℕ) (F : Rows → ℝ) (c : Rows) : ℝ :=
  ∑ d ∈ lower R k c, diffW F d c * paths R (k-1) d

def flux (R k : ℕ) (F : Rows → ℝ) : ℝ :=
  ∑ c ∈ level R k, paths R k c * weightedUp R k F c

def energy (R k : ℕ) (F : Rows → ℝ) : ℝ :=
  ∑ c ∈ level R k, paths R k c *
    ∑ d ∈ level R k, comm R k (diffW F) c d * paths R k d

lemma weighted_action (hc : Valid R k c) (hk : k ≤ R) (F : Rows → ℝ) :
    ∑ d ∈ level R k, comm R k (diffW F) c d * paths R k d =
      (∑ u ∈ upper R k c, weightedUp R (k+1) F u) -
      k * weightedUp R k F c := by
  rw [comm_action hc, weightedUp, mul_sum]
  congr 1
  · refine sum_congr rfl fun l hl => ?_
    cases k with
    | zero => exact False.elim (Nat.lt_irrefl _ (pos_of_lower hc hl))
    | succ k =>
      have hd : Valid R k l := (mem_lower.mp hl).1
      rw [Nat.add_sub_cancel, paths_down hd (by omega), Nat.cast_succ]
      ring

lemma transport (R k : ℕ) (F : Rows → ℝ) :
    ∑ c ∈ level R k, paths R k c * ∑ u ∈ upper R k c, F u =
      ∑ u ∈ level R (k+1), paths R (k+1) u * F u := by
  simp only [mul_sum]
  rw [sum_edges R k (fun c u => paths R k c * F u)]
  refine sum_congr rfl fun u hu => ?_
  rw [← sum_mul, paths_up (mem_level.mp hu)]

lemma flux_energy (F : Rows → ℝ) (hk : k ≤ R) :
    energy R k F = flux R (k+1) F - k * flux R k F := by
  unfold energy
  calc
    _ = ∑ c ∈ level R k,
          (paths R k c * (∑ u ∈ upper R k c, weightedUp R (k+1) F u) -
          k * (paths R k c * weightedUp R k F c)) := by
      refine sum_congr rfl fun c hc => ?_
      rw [weighted_action (mem_level.mp hc) hk]; ring
    _ = _ := by rw [sum_sub_distrib, transport, ← mul_sum]; rfl

lemma flux_succ (F : Rows → ℝ) (hk : k ≤ R) :
    flux R (k+1) F = moment R (k+1) F - (k+1 : ℝ) * moment R k F := by
  have he : flux R (k+1) F = moment R (k+1) F -
      ∑ u ∈ level R (k+1), ∑ c ∈ lower R (k+1) u,
        (paths R k c * F c) * paths R (k+1) u := by
    rw [flux, moment, ← sum_sub_distrib]
    refine sum_congr rfl fun u hu => ?_
    have hsum := paths_up (mem_level.mp hu)
    rw [weightedUp, Nat.add_sub_cancel]
    simp only [diffW, sub_mul, sum_sub_distrib]
    rw [← mul_sum, hsum]
    have hd : (∑ c ∈ lower R (k+1) u, paths R k c * F c) =
        ∑ c ∈ lower R (k+1) u, F c * paths R k c :=
      sum_congr rfl fun c _ => mul_comm _ _
    rw [← sum_mul, hd]; ring
  rw [he, ← sum_edges R k (fun c u => (paths R k c * F c) * paths R (k+1) u)]
  congr 1
  rw [moment, mul_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [← mul_sum, paths_down (mem_level.mp hc) hk]
  ring

/-- The defect in the Laguerre recurrence is the double commutator quadratic form. -/
theorem energy_eq (F : Rows → ℝ) (hk : k ≤ R) :
    energy R k F = moment R (k+1) F + (k : ℝ)^2 * moment R (k-1) F -
      (2*(k : ℝ)+1) * moment R k F := by
  rw [flux_energy F hk, flux_succ F hk]
  cases k with
  | zero => simp
  | succ k =>
    rw [flux_succ F (by omega), Nat.cast_succ, Nat.add_sub_cancel]; ring

lemma one_energy (hq : 1 < q) (hk : k ≤ R) :
    energy R k (oneW R q) = tilt q * moment R k (oneW R q) := by
  rw [energy, moment, mul_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [sum_eq_single_of_mem c hc]
  · rw [one_diag (mem_level.mp hc) hk hq]; ring
  · intro d hd hne
    rw [one_off (mem_level.mp hc) (mem_level.mp hd) (Ne.symm hne), zero_mul]

/-- A symmetric kernel with nonnegative off-diagonal entries is bounded as
a quadratic form by the diagonal matrix of its row sums. -/
lemma energy_le_rows (s : Finset Rows) (K : Rows → Rows → ℝ) (v : Rows → ℝ)
    (hs : ∀ c ∈ s, ∀ d ∈ s, K c d = K d c)
    (hp : ∀ c ∈ s, ∀ d ∈ s, c ≠ d → 0 ≤ K c d) :
    ∑ c ∈ s, v c * ∑ d ∈ s, K c d * v d ≤
      ∑ c ∈ s, (v c)^2 * ∑ d ∈ s, K c d := by
  have he : ∑ c ∈ s, ∑ d ∈ s, (v d)^2 * K c d =
      ∑ c ∈ s, ∑ d ∈ s, (v c)^2 * K c d := by
    rw [sum_comm]
    refine sum_congr rfl fun c hc => sum_congr rfl fun d hd => ?_
    rw [hs d hd c hc]
  have hb : ∑ c ∈ s, ∑ d ∈ s, 2 * (v c * (K c d * v d)) ≤
      ∑ c ∈ s, ∑ d ∈ s, ((v c)^2 * K c d + (v d)^2 * K c d) := by
    refine sum_le_sum fun c hc => sum_le_sum fun d hd => ?_
    by_cases h : c = d
    · subst d; exact le_of_eq (by ring)
    linarith [mul_nonneg (sq_nonneg (v c - v d)) (hp c hc d hd h)]
  simp only [sum_add_distrib] at hb
  rw [he] at hb
  simp only [← mul_sum] at hb
  linarith

lemma pair_energy (hq : 1 < q) (hk : k ≤ R) :
    energy R k (pairW R q) ≤ 4 * tilt q * moment R k (pairW R q) := by
  refine le_trans (energy_le_rows (level R k) (comm R k (diffW (pairW R q))) (paths R k)
    (fun _ hc _ hd => comm_diff_symm (mem_level.mp hc) (mem_level.mp hd) _)
    (fun _ hc _ hd h => pair_off_nonneg (mem_level.mp hc) (mem_level.mp hd) h hq)) ?_
  rw [moment, mul_sum]
  refine sum_le_sum fun c hc => ?_
  rw [mul_left_comm (4 * tilt q)]
  exact mul_le_mul_of_nonneg_left (pair_row_bound (mem_level.mp hc) hk hq) (sq_nonneg _)

lemma one_zero (R : ℕ) (hq : 1 < q) :
    oneW R q (fun _ => 0) = q / (q-1) := by
  have h0 : 0 < q := by linarith
  have h1 : 0 < q-1 := by linarith
  unfold oneW tailW z
  simp only [pow_zero]
  induction R with
  | zero =>
    simp only [Nat.zero_add,range_one, sum_singleton, pow_zero]
    field_simp; ring
  | succ R ih =>
    rw [sum_range_succ _ (R+1), pow_succ]
    rw [← ih]
    field_simp; ring

lemma moment_zero (R : ℕ) (F : Rows → ℝ) : moment R 0 F = F (fun _ => 0) := by
  simp [moment, level_zero, paths_zero]

def firstMoment (R : ℕ) (q : ℝ) (k : ℕ) : ℝ :=
  (q-1)/q * moment R k (oneW R q)
def secondMoment (R : ℕ) (q : ℝ) (k : ℕ) : ℝ :=
  moment R k (pairW R q)

lemma first_zero (R : ℕ) (hq : 1 < q) : firstMoment R q 0 = 1 := by
  rw [firstMoment,moment_zero,one_zero R hq]
  have h0 : 0 < q := by linarith
  have h1 : 0 < q-1 := by linarith
  field_simp

lemma second_zero (R : ℕ) (hq : 1 < q) : secondMoment R q 0 ≤ (q/(q-1))^2 := by
  rw [secondMoment,moment_zero,pairW,one_zero R hq]
  exact sub_le_self _ (one_pos (show 1 < q^2 by nlinarith) _ _).le

/-- The finite-size one-particle Laguerre recurrence. -/
theorem first_recurrence (hq : 1 < q) (hk : k ≤ R) :
    firstMoment R q (k+1) + (k : ℝ)^2 * firstMoment R q (k-1) =
      (2*(k : ℝ)+1 + (q-1)^2 / q) * firstMoment R q k := by
  have h := one_energy hq hk
  rw [energy_eq _ hk, tilt] at h
  unfold firstMoment
  linear_combination ((q-1)/q) * h

/-- The corresponding upper recurrence for the distinct-pair moment. -/
theorem second_recurrence (hq : 1 < q) (hk : k ≤ R) :
    secondMoment R q (k+1) + (k : ℝ)^2 * secondMoment R q (k-1) ≤
      (2*(k : ℝ)+1 + 4 * ((q-1)^2 / q)) * secondMoment R q k := by
  have h := pair_energy hq hk
  rw [energy_eq _ hk, tilt] at h
  unfold secondMoment
  linarith

/-! ## Returning to the row lists of the statement -/

variable {n : ℕ}

lemma cfun_valid (hR : n ≤ R) (hj : j ≤ n) (lam : Nat.Partition j)
    (hshape : pfirst lam ≤ n-j) : Valid R n (cfun (n-j) lam) := by
  have hl := length_le_sum (prows_pos lam)
  rw [prows_sum] at hl
  have hlen : ((n-j) :: prows lam).length ≤ R+1 := by simp; omega
  refine ⟨anti_cons lam hshape, ?_, ?_⟩
  · intro i hi
    simp only [cfun, List.getD_eq_getElem?_getD, List.getElem?_eq_none
      (show ((n-j) :: prows lam).length ≤ i by omega)]
    rfl
  · unfold cfun
    rw [← sum_eq_sum_getD _ _ hlen, List.sum_cons, prows_sum]
    omega

lemma cfun_inj (a : ℕ) {lam ν : Nat.Partition j} (he : cfun a lam = cfun a ν) :
    lam = ν := by
  have hrows : prows lam = prows ν :=
    eq_of_getD (prows_pos lam) (prows_pos ν) fun r => congrFun he (r+1)
  apply Nat.Partition.ext
  calc
    lam.parts = ↑(prows lam) := (Multiset.sort_eq _ _).symm
    _ = ↑(prows ν) := by rw [hrows]
    _ = ν.parts := Multiset.sort_eq _ _

/-- Recover the tail partition from a zero-padded shape, allowing the empty tail. -/
lemma cfun_exists (hc : Valid R n c) (hhead : n - c 0 = j) :
    ∃ lam : Nat.Partition j, pfirst lam ≤ n-j ∧ cfun (n-j) lam = c := by
  let u := (List.range R).map fun i => c (i+1)
  let l := u.filter (· ≠ 0)
  have hu : u.Pairwise (· ≥ ·) := by
    rw [show u = (List.range R).map (fun i => c (i+1)) from rfl, List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => (antitone_nat_of_succ_le hc.anti) (by omega)
  have hl : l.Pairwise (· ≥ ·) := List.Pairwise.filter _ hu
  have hp : ∀ a ∈ l, 0 < a := by
    intro a ha
    have h := (List.mem_filter.mp ha).2
    simp at h
    omega
  have hget (i : ℕ) : l.getD i 0 = c (i+1) := by
    rw [show l = u.filter (· ≠ 0) from rfl, getD_filter _ (anti_of_pairwise hu)]
    by_cases hi : i < R
    · simp [u, List.getD_eq_getElem?_getD, hi]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [u]; omega)]
      exact (hc.tail (i+1) (by omega)).symm
  have hsize : l.sum = j := by
    have hs := hc.size
    rw [sum_range_succ'] at hs
    have hlen : l.length ≤ R := (List.length_filter_le _ _).trans (by simp [u])
    rw [sum_eq_sum_getD l R hlen]
    simp only [hget]
    omega
  let lam : Nat.Partition j := ⟨↑l, fun he => hp _ he, by rw [Multiset.sum_coe, hsize]⟩
  have hrow : prows lam = l := List.Perm.eq_of_pairwise' (prows_pairwise lam) hl
    (Multiset.coe_eq_coe.mp (Multiset.sort_eq lam.parts (· ≥ ·)))
  have h0 : n-j = c 0 := by have := hc.le 0; omega
  refine ⟨lam, ?_, ?_⟩
  · rw [pfirst_eq, hrow, hget, h0]
    exact hc.anti 0
  · funext i
    cases i with
    | zero => simpa [cfun] using h0
    | succ i => simp only [cfun, List.getD_cons_succ, hrow, hget]

/-- The finite weighted Plancherel sum on the exact set of partitions in `h`. -/
theorem moment_partition (hR : n ≤ R) (F : Rows → ℝ) :
    moment R n F = ∑ j ∈ range (n+1), ∑ lam : Nat.Partition j,
      if pfirst lam ≤ n-j then (numSYT ((n-j) :: prows lam) : ℝ)^2 * F (cfun (n-j) lam)
      else 0 := by
  have hmap : ∀ c ∈ level R n, n - c 0 ∈ range (n+1) :=
    fun c _ => mem_range.mpr (by omega)
  rw [moment, ← sum_fiberwise_of_maps_to (g := fun c => n - c 0) hmap]
  refine sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [← sum_filter]
  symm
  refine sum_bij (fun lam _ => cfun (n-j) lam) ?_ ?_ ?_ ?_
  · intro lam hshape
    refine mem_filter.mpr ⟨mem_level.mpr (cfun_valid hR hjn lam (mem_filter.mp hshape).2),?_⟩
    simp [cfun]; omega
  · intro lam _ ν _ he
    exact cfun_inj _ he
  · intro c hc
    obtain ⟨hc,he⟩ := mem_filter.mp hc
    obtain ⟨lam,hshape,hc'⟩ := cfun_exists (mem_level.mp hc) he
    exact ⟨lam,mem_filter.mpr ⟨mem_univ _,hshape⟩,hc'⟩
  · intro lam hshape
    rw [paths, card_LW_cfun lam (mem_filter.mp hshape).2 (by omega) (by omega)]

lemma weighted_one_le (hc : Valid R n c) (hq : 1 < q) :
    (q-1)/q * oneW R q c ≤ q^(c 0) := by
  have h0 : 0 < q := by linarith
  have h1 : 0 < q-1 := by linarith
  have he : oneW R q c ≤ q^(c 0) * oneW R q (fun _ => 0) := by
    unfold oneW
    rw [mul_add, mul_sum]
    refine add_le_add (sum_le_sum fun i _ => ?_) ?_
    · rw [z, z, pow_zero, ← mul_div_assoc, mul_one]
      have hci := (antitone_nat_of_succ_le hc.anti) (Nat.zero_le i)
      exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hq.le hci) (by positivity)
    · exact le_mul_of_one_le_left (tail_pos hq R).le (one_le_pow₀ hq.le)
  refine le_trans (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ (q-1)/q)) ?_
  rw [one_zero R hq]
  exact le_of_eq (by field_simp)

lemma bad_weight_le {τ : ℝ} (hτ : 0 < τ) (hR : 1 ≤ R) {B : ℕ}
    (hbad : c 0 < c 1 + 2*(B-1)) :
    exp (τ * c 0) ≤ exp (τ * (B+1 : ℝ)) * pairW R (exp (τ/2)) c := by
  have hq : 1 < exp (τ/2) := Real.one_lt_exp_iff.mpr (by linarith)
  have hpair := pair_ge hq c (mem_range.mpr (show 0 < R+1 by omega))
    (mem_range.mpr (show 1 < R+1 by omega)) (by omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hpair (exp_pos _).le)
  have hgap : (c 0 : ℝ) ≤ c 1 + 2*(B : ℝ) := by
    exact_mod_cast (show c 0 ≤ c 1 + 2*B by omega)
  rw [z,z,pow_zero,div_one,pow_one,← Real.exp_nat_mul,← Real.exp_nat_mul,
    ← Real.exp_sub, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left hgap hτ.le]

lemma exp_cast_sq (τ : ℝ) : (exp (τ/2))^2 = exp τ := by
  rw [sq, ← exp_add]; ring_nf

lemma exp_splitting {j n : ℕ} (hj : j ≤ n) (τ : ℝ) :
    exp (-τ * j) = exp (-τ * n) * exp (τ * ((n-j : ℕ) : ℝ)) := by
  rw [← exp_add, Nat.cast_sub hj]
  congr 1; ring

lemma rect_bounds {n j : ℕ} (lam : Nat.Partition j) (hj : j ≤ n)
    (hshape : pfirst lam ≤ n-j) (B : ℕ) :
    (numSYT ((n-j) :: prows lam) : ℝ)^2 ≤
      (numSYT ((n-j+B) :: prows lam) : ℝ) * numSYT ((n-j) :: prows lam) ∧
    (numSYT ((n-j+B) :: prows lam) : ℝ) * numSYT ((n-j) :: prows lam) ≤
      ((n : ℝ) + B)^B * (numSYT ((n-j) :: prows lam) : ℝ)^2 := by
  obtain ⟨hlo,hhi⟩ := tableau_ratio lam hj hshape B
  constructor
  · rw [sq]
    exact_mod_cast Nat.mul_le_mul_right (numSYT ((n-j) :: prows lam)) hlo
  · rw [sq, ← mul_assoc]
    exact_mod_cast Nat.mul_le_mul_right (numSYT ((n-j) :: prows lam)) hhi

theorem first_le_total {τ : ℝ} (hτ : 0 < τ) (hR : n ≤ R) (B : ℕ) :
    exp (-τ * n) * firstMoment R ((exp (τ/2))^2) n ≤
      ∑ j ∈ range (n+1), exp (-τ * j) * (h n B j : ℝ) := by
  rw [exp_cast_sq, firstMoment, moment_partition hR]
  simp only [h, Nat.cast_sum, mul_sum]
  refine sum_le_sum fun j hj => sum_le_sum fun lam _ => ?_
  have hjn := Nat.le_of_lt_succ (mem_range.mp hj)
  by_cases hs : pfirst lam ≤ n-j
  · rw [ite_eq_left hs, ite_eq_left hs, Nat.cast_mul, exp_splitting hjn]
    have hlo := (rect_bounds lam hjn hs B).1
    have hq := Real.one_lt_exp_iff.mpr hτ
    have hu := weighted_one_le (cfun_valid hR hjn lam hs) hq
    have he : (exp τ - 1) / exp τ * oneW R (exp τ) (cfun (n-j) lam) ≤
        exp (τ * ((n-j : ℕ) : ℝ)) := by
      rw [mul_comm τ, Real.exp_nat_mul]
      exact hu
    calc
      _ = exp (-τ * n) * (((exp τ - 1) / exp τ * oneW R (exp τ) (cfun (n-j) lam)) *
            (numSYT ((n-j) :: prows lam) : ℝ)^2) := by ring
      _ ≤ exp (-τ * n) * (exp (τ * ((n-j : ℕ) : ℝ)) *
            ((numSYT ((n-j+B) :: prows lam) : ℝ) * numSYT ((n-j) :: prows lam))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul he hlo (sq_nonneg _) (exp_pos _).le) (exp_pos _).le
      _ = _ := by ring
  · simp [hs]

theorem bad_le_second {τ : ℝ} (hτ : 0 < τ) (hR : n ≤ R) (hR' : 1 ≤ R) (B : ℕ) :
    (∑ j ∈ range (n+1), exp (-τ * j) *
      ((h n B j : ℝ) - hGood n B (2 * (B-1)) j)) ≤
    exp (-τ * n) * (((n : ℝ) + B)^B * exp (τ * (B+1 : ℝ)) *
      secondMoment R (exp (τ/2)) n) := by
  rw [secondMoment, moment_partition hR]
  simp only [h, hGood, Nat.cast_sum, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun j hj => sum_le_sum fun lam _ => ?_
  have hjn := Nat.le_of_lt_succ (mem_range.mp hj)
  have hq : 1 < exp (τ/2) := Real.one_lt_exp_iff.mpr (by linarith)
  have hP := pair_nonneg R hq (cfun (n-j) lam)
  by_cases hs : pfirst lam ≤ n-j
  · rw [ite_eq_left hs, ite_eq_left hs]
    by_cases hg : pfirst lam + 2*(B-1) ≤ n-j
    · rw [ite_eq_left ⟨hg,hjn⟩, sub_self, mul_zero]; positivity
    rw [ite_eq_right (fun h => hg h.1), Nat.cast_zero, sub_zero, Nat.cast_mul,
      exp_splitting hjn]
    have hhi := (rect_bounds lam hjn hs B).2
    have hb : cfun (n-j) lam 0 < cfun (n-j) lam 1 + 2*(B-1) := by
      simpa [cfun,pfirst_eq] using lt_of_not_ge hg
    have he : exp (τ * ((n-j : ℕ) : ℝ)) ≤
        exp (τ * (B+1 : ℝ)) * pairW R (exp (τ/2)) (cfun (n-j) lam) :=
      bad_weight_le hτ hR' hb
    rw [mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul he hhi (by positivity) (by positivity)) (exp_pos _).le) ?_
    exact le_of_eq (by ring)
  · have hng : ¬ (pfirst lam + 2*(B-1) ≤ n-j ∧ j ≤ n) := by omega
    simp [hs,hng]

open Filter

/-!
## Scalar estimates for the tilted Plancherel moments

For the recurrence with parameter `s^2`, the auxiliary quantity
`D(k) = k f(k) - k^2 f(k-1)` satisfies
`D(k+1) = (k+1) (D(k) + s^2 f(k))`. Comparing this quantity to
`s √k f(k)` gives both exponential estimates without a series expansion.
-/

namespace Laguerre

private lemma log_step {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ 2 * x * (log (x+1) - log x) := by
  have hx' : 0 < x := by linarith
  have h := Real.one_sub_inv_le_log_of_pos
    (show 0 < (x+1) / x by positivity)
  rw [Real.log_div (by positivity) hx'.ne', inv_div] at h
  calc
    1 ≤ 2 * x * (1 - x / (x+1)) := by
      field_simp
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

private lemma root_step {x : ℝ} (hx : 0 ≤ x) :
    2 * √x * (√(x+1) - √x) ≤ 1 ∧
    1 ≤ 2 * √(x+1) * (√(x+1) - √x) ∧
    √(x+1) * (√(x+1) - √x) ≤ 1 := by
  have hm := Real.sqrt_le_sqrt (show x ≤ x+1 by linarith)
  have h0 := Real.sq_sqrt hx
  have h1 := Real.sq_sqrt (show 0 ≤ x+1 by linarith)
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (√(x+1) - √x)]
  · nlinarith [sq_nonneg (√(x+1) - √x)]
  · nlinarith [mul_nonneg (Real.sqrt_nonneg x) (sub_nonneg.mpr hm)]

private lemma root_mul {x : ℝ} (hx : 1 ≤ x) {s : ℝ} (hs : s ≤ 1) :
    s * √x ≤ x := by
  refine le_trans (mul_le_of_le_one_left (Real.sqrt_nonneg x) hs) ?_
  exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

/-- The lower envelope for `D(k)/f(k)` propagates at every step
where its new value is positive. -/
private lemma lower_step {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (h : 1 ≤ s * √(x+1)) :
    (s * √(x+1) - 1) * (x+1 + (s * √x - 1 + s^2)) ≤
      (x+1) * (s * √x - 1 + s^2) := by
  have hsx : 0 ≤ s * √(x+1) - s * √x :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hs)
  have hdiff : (x+1) * (s * √(x+1) - s * √x) ≤ s * √(x+1) := by
    calc
      _ = (s * √(x+1)) * (√(x+1) * (√(x+1) - √x)) := by
        conv_lhs => lhs; rw [← Real.sq_sqrt (show 0 ≤ x+1 by linarith)]
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (root_step hx).2.2
  have hs2 : (s * √(x+1))^2 = (x+1) * s^2 := by
    rw [mul_pow, Real.sq_sqrt (show 0 ≤ x+1 by linarith), mul_comm]
  have h1 := mul_nonneg (sub_nonneg.mpr h) hsx
  have h2 := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1 - s^2 by nlinarith)
  linarith only [hdiff, hs2, h1, h2]

/-- The upper comparison uses the same inequality in the opposite
direction with the larger envelope `s √k`. -/
private lemma upper_step {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (x+1) * (s * √x + s^2) ≤ s * √(x+1) * (x+1 + (s * √x + s^2)) := by
  have h1 := sub_nonneg.mpr (root_mul (x := x+1) (by linarith) hs')
  have h2 : 0 ≤ s * √(x+1) - s * √x :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hs)
  have hs2 : (s * √(x+1))^2 = (x+1) * s^2 := by
    rw [mul_pow, Real.sq_sqrt (show 0 ≤ x+1 by linarith), mul_comm]
  linarith only [mul_nonneg h1 h2, hs2, show 0 ≤ s * √(x+1) * s^2 by positivity]

private def lo (s x : ℝ) := 2*s*√(x+1) - 2 - 2*log (x+1)
private def hi (s x : ℝ) := 2*s*√x + 2*log (x+1)

private lemma lower_gap {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) :
    x+1 - (s * √(x+1) - 1) ≤ (x+1) * exp (lo s x - lo s (x+1)) := by
  have hx1 : 0 ≤ x+1 := by linarith
  have h1 : 2 * s * (x+1) * (√(x+1+1) - √(x+1)) ≤ s * √(x+1) := by
    calc
      _ = s * √(x+1) * (2 * √(x+1) * (√(x+1+1) - √(x+1))) := by
        conv_lhs => lhs; rhs; rw [← Real.sq_sqrt hx1]
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (root_step hx1).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hx1)
  unfold lo
  linarith only [h1, log_step (x := x+1) (by linarith)]

private lemma upper_gap {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    x+1 + (s * √x + s^2) ≤ (x+1) * exp (hi s (x+1) - hi s x) := by
  have hx1 : 0 ≤ x+1 := by linarith
  have h1 : s * √x ≤ 2 * s * (x+1) * (√(x+1) - √x) := by
    calc
      _ ≤ s * √(x+1) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hs
      _ ≤ s * √(x+1) * (2 * √(x+1) * (√(x+1) - √x)) :=
        le_mul_of_one_le_right (by positivity) (root_step hx).2.1
      _ = _ := by
        conv_rhs => lhs; rhs; rw [← Real.sq_sqrt hx1]
        ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hx1)
  unfold hi
  linarith only [h1, log_step (x := x+1) (by linarith), show s^2 ≤ 1 by nlinarith]

private def diff (f : ℕ → ℝ) (k : ℕ) := (k : ℝ) * f k - (k : ℝ)^2 * f (k-1)

private lemma diff_succ (f : ℕ → ℝ) (k : ℕ) :
    diff f (k+1) = ((k:ℝ)+1) * (f (k+1) - ((k:ℝ)+1) * f k) := by
  simp only [diff, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  ring

private lemma lower_propagate {s x F F' D : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hF : 0 ≤ F) (hD : 0 ≤ D) (hD' : (s * √x - 1) * F ≤ D)
    (hrec : F' = (x+1) * F + (D + s^2 * F)) :
    0 ≤ F' ∧ 0 ≤ (x+1) * (F' - (x+1) * F) ∧
      (s * √(x+1) - 1) * F' ≤ (x+1) * (F' - (x+1) * F) := by
  have hF' : 0 ≤ F' := by rw [hrec]; positivity
  have hd : 0 ≤ (x+1) * (F' - (x+1) * F) := by
    rw [hrec, add_sub_cancel_left]; positivity
  refine ⟨hF', hd, ?_⟩
  by_cases hy : 1 ≤ s * √(x+1)
  · have hm : 0 ≤ x+1 - (s * √(x+1) - 1) := by
      linarith only [root_mul (x := x+1) (by linarith) hs']
    rw [hrec]
    linarith only [mul_le_mul_of_nonneg_left hD' hm,
      mul_le_mul_of_nonneg_right (lower_step hx hs hs' hy) hF]
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hF') hd

private lemma lower_factor {s x F F' : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (hF' : 0 ≤ F')
    (hd : (s * √(x+1) - 1) * F' ≤ (x+1) * (F' - (x+1) * F)) :
    (x+1) * F ≤ exp (lo s x - lo s (x+1)) * F' := by
  apply le_of_mul_le_mul_left _ (show 0 < x+1 by linarith)
  linarith only [hd, mul_le_mul_of_nonneg_right (lower_gap hx hs) hF']

/-- A lower bound for the solution normalized by `f 0 = 1`. -/
theorem lower {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) {n : ℕ} {f : ℕ → ℝ}
    (h0 : f 0 = 1)
    (hrec : ∀ k < n, f (k+1) + (k : ℝ)^2 * f (k-1) =
      (2*(k : ℝ)+1 + s^2) * f k) :
    (n.factorial : ℝ) * exp (2*s*√(n:ℝ) - 2 - 2*log ((n:ℝ)+1)) ≤ f n := by
  have haux (k : ℕ) (hk : k ≤ n) :
      0 ≤ f k ∧ 0 ≤ diff f k ∧ (s * √(k:ℝ) - 1) * f k ≤ diff f k ∧
        (k.factorial : ℝ) * exp (lo s k) ≤ f k := by
    induction k with
    | zero =>
      have h : exp (2*s - 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      norm_num [diff, lo, h0, h]
    | succ k ih =>
      obtain ⟨hf, hd, hd', hlow⟩ := ih (by omega)
      have he : f (k+1) = ((k:ℝ)+1) * f k + (diff f k + s^2 * f k) := by
        unfold diff
        linarith only [hrec k (by omega)]
      obtain ⟨hf', hd1, hd2⟩ :=
        lower_propagate (x := (k:ℝ)) (by positivity) hs hs' hf hd hd' he
      rw [diff_succ, Nat.cast_succ]
      refine ⟨hf', hd1, hd2, ?_⟩
      apply le_of_mul_le_mul_left _ (Real.exp_pos (lo s k - lo s ((k:ℝ)+1)))
      refine le_trans ?_ (lower_factor (x := (k:ℝ)) (by positivity) hs hf' hd2)
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      calc
        _ = ((k:ℝ)+1) * ((k.factorial:ℝ) *
            (exp (lo s k - lo s ((k:ℝ)+1)) * exp (lo s ((k:ℝ)+1)))) := by ring
        _ ≤ _ := by
          rw [← Real.exp_add, sub_add_cancel]
          exact mul_le_mul_of_nonneg_left hlow (by positivity)
  refine le_trans ?_ (haux n le_rfl).2.2.2
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  unfold lo
  have hm := Real.sqrt_le_sqrt (show (n:ℝ) ≤ (n:ℝ)+1 by linarith)
  linarith only [mul_le_mul_of_nonneg_left hm hs]

private def majorant (s A : ℝ) (k : ℕ) :=
  A * (k.factorial : ℝ) * exp (hi s k)

private lemma majorant_step {s A : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hA : 0 ≤ A) (k : ℕ) :
    ((k:ℝ)+1 + (s*√(k:ℝ) + s^2)) * majorant s A k ≤ majorant s A (k+1) := by
  have hM : 0 ≤ majorant s A k := by unfold majorant; positivity
  refine (mul_le_mul_of_nonneg_right (upper_gap (x := (k:ℝ)) (by positivity) hs hs') hM).trans ?_
  unfold majorant
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  calc
    _ = A * (((k:ℝ)+1) * (k.factorial:ℝ)) *
        (exp (hi s ((k:ℝ)+1) - hi s k) * exp (hi s k)) := by ring
    _ ≤ _ := by rw [← Real.exp_add, sub_add_cancel]

/-- The inequality recurrence requires no sign hypothesis on `g`.
We compare its value and its scaled first difference simultaneously. -/
theorem upper {s A : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hA : 0 ≤ A) {n : ℕ}
    {g : ℕ → ℝ} (h0 : g 0 ≤ A)
    (hrec : ∀ k < n, g (k+1) + (k : ℝ)^2 * g (k-1) ≤
      (2*(k : ℝ)+1 + s^2) * g k) :
    g n ≤ A * (n.factorial : ℝ) * exp (2*s*√(n:ℝ) + 2*log ((n:ℝ)+1)) := by
  have haux (k : ℕ) (hk : k ≤ n) :
      g k ≤ majorant s A k ∧ diff g k ≤ s * √(k:ℝ) * majorant s A k := by
    induction k with
    | zero => simpa [majorant, hi, diff] using h0
    | succ k ih =>
      obtain ⟨hg, hd⟩ := ih (by omega)
      have hM : 0 ≤ majorant s A k := by unfold majorant; positivity
      have h1 : g (k+1) - ((k:ℝ)+1) * g k ≤
          (s * √(k:ℝ) + s^2) * majorant s A k := by
        unfold diff at hd
        linarith only [hrec k (by omega), hd, mul_le_mul_of_nonneg_left hg (sq_nonneg s)]
      have h2 := majorant_step hs hs' hA k
      constructor
      · linarith only [h1, h2, mul_le_mul_of_nonneg_left hg (show 0 ≤ (k:ℝ)+1 by positivity)]
      · rw [diff_succ, Nat.cast_succ]
        refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity))
        rw [← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (upper_step (by positivity) hs hs') hM
  exact (haux n le_rfl).1

/-! ### The cubic gap between the two tilts -/

/-- Write the two recurrence parameters as squares. With
`r = exp (τ/4)` and `q = r²`, the gap factors as
`(q-1) (r-1)² / q`. -/
private lemma tilt_parameters {τ X : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1/2)
    (hX : 1 ≤ τ * X) :
    let q := exp (τ / 2)
    ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
      (q^2-1)^2/q^2 = s^2 ∧ 4*((q-1)^2/q) = t^2 ∧
      τ^3/64 ≤ s-t ∧ (q/(q-1))^2 ≤ (4*X)^2 := by
  let q := exp (τ / 2)
  let r := exp (τ / 4)
  have hq : τ / 2 ≤ q - 1 := by
    unfold q
    linarith only [Real.add_one_le_exp (τ / 2)]
  have hr : τ / 4 ≤ r - 1 := by
    unfold r
    linarith only [Real.add_one_le_exp (τ / 4)]
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := Real.exp_pos _
  have hq2 : q ≤ 3/2 := by
    refine (Real.exp_bound_div_one_sub_of_interval
      (x := τ / 2) (by positivity) (by linarith)).trans ?_
    exact (div_le_iff₀ (by linarith : 0 < 1 - τ/2)).mpr (by linarith)
  have hrq : r^2 = q := by
    unfold r q
    rw [sq, ← Real.exp_add, show τ / 4 + τ / 4 = τ / 2 by ring]
  let s := (q^2 - 1) / q
  let t := 2 * (q-1) / r
  have hs0 : 0 ≤ s := div_nonneg (by nlinarith) hq0.le
  have hs1 : s ≤ 1 := (div_le_iff₀ hq0).mpr (by nlinarith)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hr0.le
  have hgap : τ^3 / 64 ≤ s-t := by
    calc
      _ ≤ (q-1) * (r-1)^2 / q := by
        rw [le_div_iff₀ hq0]
        calc
          _ ≤ τ^3 / 64 * 2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = τ / 2 * (τ / 4)^2 := by ring
          _ ≤ _ := mul_le_mul hq (pow_le_pow_left₀ (by positivity) hr 2)
            (by positivity) (by linarith)
      _ = s - t := by
        unfold s t
        rw [← hrq]
        field_simp
        ring
  have ht1 : t ≤ 1 := by linarith [show 0 ≤ τ^3 by positivity]
  refine ⟨s, t, hs0, hs1, ht0, ht1, ?_, ?_, hgap, ?_⟩
  · unfold s; rw [div_pow]
  · unfold t; rw [div_pow, mul_pow, hrq]; ring
  · apply pow_le_pow_left₀ (div_nonneg hq0.le (by linarith))
    rw [div_le_iff₀ (by linarith : 0 < q-1)]
    have hXp : 0 ≤ X := by
      by_contra! h
      linarith [mul_neg_of_pos_of_neg hτ h]
    linarith only [hq2, hX, mul_le_mul_of_nonneg_left hq hXp]

private lemma scale_gap {X y α s t : ℝ} (hX : 0 < X) (hy : 0 ≤ y)
    (hsize : X ≤ 4*y) (hgap : (X ^ (-α))^3 / 64 ≤ s-t) :
    X ^ (1/2 - 3*α) / 64 ≤ 2*s*√y - 2*t*√y := by
  have hxy : √X ≤ 2 * √y := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hy]; linarith
  have he : X ^ (1/2 - 3*α) = √X * (X ^ (-α))^3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hX.le, ← Real.rpow_add hX]
    congr 1
    norm_num; ring
  rw [he]
  linarith only [mul_le_mul hxy hgap (by positivity) (by positivity)]

/-! ### Absorbing the tableau and normalization factors -/

private lemma cap_bound (p L D : ℕ) [Fact p.Prime] :
    capB p L D ≤ p * (L+D+1) := by
  have hp := (Fact.out : p.Prime).one_lt
  have H : ∃ k, L + D < p^k := ⟨L + D, Nat.lt_pow_self hp⟩
  change p ^ Nat.find H ≤ _
  cases he : Nat.find H with
  | zero => rw [pow_zero]; exact Nat.succ_le_of_lt (by positivity)
  | succ k =>
    rw [pow_succ']
    apply Nat.mul_le_mul_left
    have hm := Nat.find_min H (m := k) (by omega)
    omega

private lemma cap_real (p : ℕ) [Fact p.Prime] {X β γ : ℝ}
    (hX : 1 ≤ X) (hβ : 0 < β) (hγβ : γ ≤ β) :
    (capB p ⌈X^β⌉₊ ⌊X^γ⌋₊ : ℝ) ≤ 4 * (p:ℝ) * X^β := by
  have hX' : 0 < X := by linarith
  have hY := Real.one_le_rpow hX hβ.le
  have hL := Nat.ceil_lt_add_one (show 0 ≤ X^β by positivity)
  have hD := (Nat.floor_le (show 0 ≤ X^γ by positivity)).trans
    (Real.rpow_le_rpow_of_exponent_le hX hγβ)
  have hc : (capB p ⌈X^β⌉₊ ⌊X^γ⌋₊ : ℝ) ≤ (p:ℝ) * (⌈X^β⌉₊ + (⌊X^γ⌋₊:ℝ) + 1) := by
    exact_mod_cast cap_bound p ⌈X^β⌉₊ ⌊X^γ⌋₊
  refine hc.trans ?_
  rw [mul_comm 4, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma log_loss {P X Y n B τ : ℝ} (hP : 1 ≤ P) (hX : 4*P+1 ≤ X)
    (hlog : 1 ≤ log X) (hY : 1 ≤ Y) (hYX : Y ≤ X)
    (hn : 0 < n) (hnX : n ≤ X) (hB : 0 ≤ B)
    (hBX : B ≤ 4*P*Y) (hτ : τ ≤ 1) :
    B*log (n+B) + τ*(B+1) + 2*log (4*X) + 4*log (n+1) + 2 ≤
      (12*P+15)*log X*Y := by
  have hX0 : 0 < X := by linarith
  have hP0 : 0 < P := by linarith
  have hY0 : 0 < Y := by linarith
  have hL : 0 ≤ log X := by linarith
  have hbound (z : ℝ) (hz : 0 < z) (hz' : z ≤ X^2) : log z ≤ 2 * log X := by
    have h := Real.log_le_log hz hz'
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have hb : B*log (n+B) ≤ 4*P*Y*(2*log X) := by
    have hb' : n+B ≤ X^2 := by
      linarith only [hnX, hBX, mul_le_mul_of_nonneg_left hYX (show 0 ≤ 4 * P by positivity),
        mul_le_mul_of_nonneg_right hX hX0.le]
    exact (mul_le_mul_of_nonneg_left (hbound _ (by positivity) hb') hB).trans
      (mul_le_mul_of_nonneg_right hBX (by positivity))
  have ht : τ*(B+1) ≤ (4*P+1)*Y*log X := by
    refine (mul_le_of_le_one_left (by positivity) hτ).trans ?_
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hlog)
    linarith only [hBX, hY]
  have h4 := hbound (4*X) (by positivity) (by nlinarith)
  have hn' := hbound (n+1) (by positivity) (by nlinarith)
  linarith only [hb, ht, h4, hn', hlog, le_mul_of_one_le_right hL hY]

private lemma eventually_small (p : ℕ) {β κ : ℝ} (hβκ : β < κ) :
    ∀ᶠ X : ℝ in atTop, (12*(p:ℝ)+15)*log X*X^β ≤ X^κ / 128 := by
  let C := 12*(p:ℝ)+15
  have hC : 0 < C := by unfold C; positivity
  filter_upwards [(isLittleO_log_rpow_atTop (sub_pos.mpr hβκ)).bound
    (c := 1/(128*C)) (by positivity), eventually_gt_atTop (0:ℝ)] with X h hX
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hX (κ-β))] at h
  have hlog := (le_abs_self _).trans h
  have he : X^(κ-β) * X^β = X^κ := by rw [← Real.rpow_add hX, sub_add_cancel]
  calc
    _ ≤ C * (1 / (128*C) * X^(κ-β)) * X^β :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hC.le) (by positivity)
    _ = _ := by rw [← he]; field_simp

private lemma compare {n B : ℕ} {X K τ s t F G : ℝ} (hX : 0 < X) (hn : 0 < (n:ℝ))
    (hgap : K / 64 ≤ 2*s*√(n:ℝ) - 2*t*√(n:ℝ))
    (hloss : (B:ℝ)*log ((n:ℝ)+B) + τ*((B:ℝ)+1) +
      2*log (4*X) + 4*log ((n:ℝ)+1) + 2 ≤ K / 128)
    (hf : (n.factorial : ℝ) * exp (2*s*√(n:ℝ) - 2 - 2*log ((n:ℝ)+1)) ≤ F)
    (hg : G ≤ (4*X)^2 * (n.factorial:ℝ) * exp (2*t*√(n:ℝ) + 2*log ((n:ℝ)+1))) :
    ((n:ℝ)+B)^B * exp (τ*((B:ℝ)+1)) * G ≤ exp (-(1/128) * K) * F := by
  refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le)
  have hpow (x : ℝ) (hx : 0 < x) (m : ℕ) : x^m = exp ((m:ℝ)*log x) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  rw [hpow _ (by positivity) B, hpow (4*X) (by positivity) 2]
  norm_num only [Nat.cast_ofNat]
  calc
    _ = (n.factorial : ℝ) * exp ((B:ℝ)*log ((n:ℝ)+B) + τ*((B:ℝ)+1) +
          2*log (4*X) + (2*t*√(n:ℝ) + 2*log ((n:ℝ)+1))) := by
      simp only [Real.exp_add]
      ring
    _ ≤ (n.factorial : ℝ) * exp (-(1/128)*K +
          (2*s*√(n:ℝ) - 2 - 2*log ((n:ℝ)+1))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hgap, hloss]))
        (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

end Laguerre

/-- The comparison holds at the fixed level `⌊N/2⌋`. The cubic gap
saves `N^(1/2-3α)/64` in the exponent. Half of that saving absorbs
the dimension comparison and all moment normalization factors. -/
theorem laguerre_tilt (p : ℕ) [Fact p.Prime] (γ α β : ℝ)
    (hγ : 0 < γ) (hγα : γ < α) (hβ : α + γ < β) (hκ : β < 1/2 - 3 * α) :
    ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀,
      let D := ⌊(N : ℝ) ^ γ⌋₊
      let τ := (N : ℝ) ^ (-α)
      let L := ⌈(N : ℝ) ^ β⌉₊
      let B := capB p L D
      let q := Real.exp (τ / 2)
      ∃ n : ℕ, N ≤ 4 * n ∧ 4 * n ≤ 3 * N ∧ 0 < τ ∧
        ∀ f g : ℕ → ℝ, f 0 = 1 → g 0 ≤ (q / (q-1))^2 →
          (∀ k < n, f (k+1) + (k : ℝ)^2 * f (k-1) =
            (2*(k : ℝ)+1 + (q^2-1)^2 / q^2) * f k) →
          (∀ k < n, g (k+1) + (k : ℝ)^2 * g (k-1) ≤
            (2*(k : ℝ)+1 + 4 * ((q-1)^2 / q)) * g k) →
          ((n : ℝ) + B)^B * Real.exp (τ * (B+1 : ℝ)) * g n ≤
            Real.exp (-c * (N : ℝ) ^ (1/2 - 3 * α)) * f n := by
  have hα : 0 < α := hγ.trans hγα
  have hβ0 : 0 < β := by linarith
  have hβ1 : β ≤ 1 := by linarith
  have hp : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hτlim : ∀ᶠ X : ℝ in atTop, X ^ (-α) < 1/2 :=
    (tendsto_rpow_neg_atTop hα).eventually (gt_mem_nhds (by norm_num))
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  refine ⟨1/128, by norm_num, eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop (4:ℕ), hcast.eventually hτlim,
    hcast.eventually (eventually_ge_atTop (4*(p:ℝ)+1)),
    hcast.eventually (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)),
    hcast.eventually (Laguerre.eventually_small p hκ)] with N h4 hτ' hN hlog hsmall
  let n := N / 2
  have hn₁ : N ≤ 4 * n := by unfold n; omega
  have hn₂ : 4 * n ≤ 3 * N := by unfold n; omega
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnN : (n:ℝ) ≤ (N:ℝ) := by exact_mod_cast (show n ≤ N by omega)
  have hN₁ : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hN₀ : 0 < (N:ℝ) := by linarith
  have hτ : 0 < (N:ℝ)^(-α) := Real.rpow_pos_of_pos hN₀ _
  have hτN : 1 ≤ (N:ℝ)^(-α) * (N:ℝ) := by
    calc
      _ ≤ (N:ℝ)^(-α + 1) := Real.one_le_rpow hN₁ (by linarith)
      _ = _ := by rw [Real.rpow_add hN₀, Real.rpow_one]
  obtain ⟨s,t,hs,hs',ht,ht',heq₁,heq₂,hgap,hA⟩ :=
    Laguerre.tilt_parameters hτ hτ'.le hτN
  have hgap' := Laguerre.scale_gap hN₀ hn.le
    (show (N:ℝ) ≤ 4*(n:ℝ) by exact_mod_cast hn₁) hgap
  have hY := Real.one_le_rpow hN₁ hβ0.le
  have hYX := Real.rpow_le_rpow_of_exponent_le hN₁ hβ1
  rw [Real.rpow_one] at hYX
  have hB := Laguerre.cap_real p hN₁ hβ0 (show γ ≤ β by linarith)
  have hloss := (Laguerre.log_loss hp hN hlog hY hYX hn hnN (by positivity)
    hB (hτ'.le.trans (by norm_num))).trans hsmall
  refine ⟨n, hn₁, hn₂, hτ, ?_⟩
  intro f g hf₀ hg₀ hf hg
  simp only [heq₁] at hf
  simp only [heq₂] at hg
  exact Laguerre.compare hN₀ hn hgap' hloss (Laguerre.lower hs hs' hf₀ hf)
    (Laguerre.upper ht ht' (by positivity) (hg₀.trans hA) hg)

end TheoremP.Tilt

namespace TheoremP
open TheoremP.Tilt

/-- The tilted exceptional-mass estimate, with the exact parameters of
`Plancherel`. The proof uses fixed-size Young-lattice moments. -/
theorem plancherel_proof : Plancherel := by
  intro p hp γ α β hγ hγα hβ hκ
  obtain ⟨c,hc,N₀,hN₀⟩ := laguerre_tilt p γ α β hγ hγα hβ hκ
  refine ⟨c,hc,N₀,?_⟩
  intro N hN
  let D := ⌊(N : ℝ) ^ γ⌋₊
  let τ := (N : ℝ) ^ (-α)
  let L := ⌈(N : ℝ) ^ β⌉₊
  let B := capB p L D
  let q := exp (τ/2)
  obtain ⟨n,hn₁,hn₂,hτ,hcomp⟩ := hN₀ N hN
  refine ⟨n,hn₁,hn₂,?_⟩
  have hq : 1 < q := one_lt_exp_iff.mpr (half_pos hτ)
  have hq₂ : 1 < q^2 := by nlinarith
  have hbound := hcomp (firstMoment (n+1) (q^2)) (secondMoment (n+1) q)
    (first_zero _ hq₂) (second_zero _ hq)
    (fun k hk => first_recurrence hq₂ (by omega))
    (fun k hk => second_recurrence hq (by omega))
  refine (bad_le_second hτ (Nat.le_succ n) (by omega) B).trans ?_
  refine (mul_le_mul_of_nonneg_left hbound (exp_pos _).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (first_le_total hτ (Nat.le_succ n) B) (exp_pos _).le

end TheoremP
