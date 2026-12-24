module

public import TheoremP.SamplingAt

@[expose] public section

/-!
# The dense vertices `H(J)` are fewer than `k` (MixedSwitching §Setup, audit §1)

After the first matching a term has at most `4096 t M` free edges, so it has at most
`409600 t` rows and at most `409600 t` columns of degree above `M/100`: `819200 t < 2^20 t`
dense vertices in all.

* `dense_rows_le`, `dense_cols_le`, `dense_le`.

Written by the thread "Finish the formal stronger-exponent theorem" (account 3), 22 Dec 2026.
HELD, H10.
-/
noncomputable section
namespace TheoremP.Light.Classes
open TheoremP.Light Finset Classical

variable {α β : Type} [DecidableEq α] [DecidableEq β]

theorem dense_rows_le (J : Finset (α × β)) (X : Finset α) (Y : Finset β) {t M : ℕ}
    (hM : 0 < M) (hJ : (J ∩ X ×ˢ Y).card ≤ 4096*t*M) :
    ((heavy J X Y ((M:ℝ)/100)).card : ℝ) ≤ 409600*t := by
  have h := heavy_card J X Y ((M:ℝ)/100)
  have hJR : ((J ∩ X ×ˢ Y).card : ℝ) ≤ 4096*t*M := by exact_mod_cast hJ
  have MR : (0:ℝ) < M := by exact_mod_cast hM
  have h2 : ((heavy J X Y ((M:ℝ)/100)).card : ℝ) * M ≤ (409600*t) * M := by nlinarith
  exact le_of_mul_le_mul_right h2 MR

theorem dense_cols_le (J : Finset (α × β)) (X : Finset α) (Y : Finset β) {t M : ℕ}
    (hM : 0 < M) (hJ : (J ∩ X ×ˢ Y).card ≤ 4096*t*M) :
    ((heavyCol J X Y ((M:ℝ)/100)).card : ℝ) ≤ 409600*t :=
  dense_rows_le (tr J) Y X hM (by rw [tr_inter_card]; exact hJ)

/-- **Fewer than `k = 2^20 t` dense vertices.** -/
theorem dense_le (J : Finset (α × β)) (X : Finset α) (Y : Finset β) {t M : ℕ}
    (hM : 0 < M) (hJ : (J ∩ X ×ˢ Y).card ≤ 4096*t*M) :
    ((heavy J X Y ((M:ℝ)/100)).card : ℝ) + (heavyCol J X Y ((M:ℝ)/100)).card ≤ 819200*t ∧
    (819200:ℝ)*t ≤ 2^20*t := by
  refine ⟨by linarith [dense_rows_le J X Y hM hJ, dense_cols_le J X Y hM hJ], ?_⟩
  have : (0:ℝ) ≤ t := Nat.cast_nonneg t
  nlinarith

end TheoremP.Light.Classes
