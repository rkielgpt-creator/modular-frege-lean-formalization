module

public import TheoremP.D9ChronoMeta

@[expose] public section

/-!
# The spurious-mark schedule fits in the existing word

For j support edges and a class answers there are at most j productive
ordinary stages with a total of at most a early marks. Stars and bars,
including a slack part, uses choose(j+a,a) schedules. The binomial
estimate with weights 4 and 1 absorbs the schedules at a cost of one
base-five digit per class answer. This leaves room for the chronological
roles, delimiters and the interrupted-block data.

Private H10.
-/
noncomputable section
namespace TheoremP.Mobius.Deferred
open Finset Classical TheoremP.Mobius.BlockCode

abbrev Schedule (j a : ℕ) := ↥((univ : Finset (Fin (j+a))).powersetCard a)

theorem schedule_card (j a : ℕ) : Fintype.card (Schedule j a) = (j+a).choose a := by
  simp [Schedule]

theorem schedule_bound (j a : ℕ) : (j+a).choose a * 4^j ≤ 5^(j+a) := by
  have h : a ∈ range (j+a+1) := mem_range.mpr (by omega)
  have w := single_le_sum (f := fun i => 1^i * 4^(j+a-i) * (j+a).choose i)
    (fun _ _ => Nat.zero_le _) h
  have hexp := add_pow (1:ℕ) 4 (j+a)
  simp only [Nat.cast_id] at hexp
  rw [← hexp] at w
  simpa only [one_pow, one_mul, Nat.add_sub_cancel,
    show (1:ℕ)+4 = 5 by decide, mul_comm] using w

private theorem schedule_aux (j d : ℕ) (hd : 11*d ≤ j) :
    30^j * 2^d ≤ 32^j := by
  calc
    _ = 30^(j-11*d) * (30^11 * 2)^d := by
      rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hd]
    _ ≤ 32^(j-11*d) * (32^11)^d :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hd]

theorem schedule_total (j a d : ℕ) (hd : 11*d ≤ j) :
    24^j * (2^d * (j+a).choose a) ≤ 32^j * 5^a := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 4^j by positivity)
  calc
    _ = 24^j * 2^d * ((j+a).choose a * 4^j) := by ac_rfl
    _ ≤ 24^j * 2^d * 5^(j+a) := Nat.mul_le_mul_left _ (schedule_bound j a)
    _ = 30^j * 2^d * 5^a * 4^j := by
      rw [pow_add]
      have h : 24^j * 5^j = 30^j * 4^j := by rw [← mul_pow, ← mul_pow]; rfl
      calc
        _ = (24^j * 5^j) * 2^d * 5^a := by ac_rfl
        _ = _ := by rw [h]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (schedule_aux j d hd))

variable {t j : ℕ}

def scheduleBits (a : ℕ) (ht : 0 < t) (hj : 2^20*t ≤ j) :
    ((Fin j → ChronoField) × TerminalBlock t × Schedule j a) ↪
      ((Fin j → Fin 32) × (Fin a → Fin 5)) := by
  apply Classical.choice
  apply Function.Embedding.nonempty_of_card_le
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, schedule_card]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (terminalBlock_card_le t))).trans
    (schedule_total _ _ _ (by omega))

def scheduleSlot (t : ℕ) : RawSlot t × Fin 5 ↪ RegSlot t := by
  apply Classical.choice
  apply Function.Embedding.nonempty_of_card_le
  simp only [RawSlot, MarkDigit, CenterDigit, PackDigit, RegSlot, Fintype.card_prod,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  omega

end TheoremP.Mobius.Deferred
