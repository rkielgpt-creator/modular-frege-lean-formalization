module

public import TheoremP.NetBound

@[expose] public section
/-!
# The `1/(6d−8)` bound in `php_size` form

`NetData.functional_explicit` (account 5, PR 594, `gpt/common-restriction/NetBound.lean`) says:
if `scriptThreshold p d r B ≤ N`, every written script of depth at most `d` refuting a
subfamily of functional pigeonhole on `N + B` pigeons and `N` holes has size above `2^r`.
This file inverts it, so that the size of the script appears on the right.

* `php_size_log`: `N < scriptThreshold p d ⌈log₂ S⌉ B`, the exact contrapositive (it keeps the
  logarithmic saving).
* `scriptThreshold_le`: `scriptThreshold p d r B ≤ ⌈B/C⌉ · 2^71 · A · (6(r+1))^(6d−8)`,
  with `C = tileScale p d`, `A = boardScale p d`.
* `php_size`: `N < ⌈B/C⌉ · 2^71 · A · (6(⌈log₂ S⌉+1))^(6d−8)`, in natural numbers only.
  So `log₂ S ≥ (N / (⌈B/C⌉·2^71·A))^(1/(6d−8)) / 6 − 1`.

Scope, as in `NetBound.md`: written `ModTree` scripts, subfamilies of `FPHPT`; no onto clauses.

Written by the thread "Finish the formal stronger-exponent theorem" (account 3), 22 Dec 2026.
HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.NetData
open ModFrege Light
variable {p d r B N : ℕ} [Fact p.Prime]
set_option exponentiation.threshold 512

lemma tileScale_pos (p d : ℕ) [Fact p.Prime] : 0 < tileScale p d := by
  have hp : 0 < p-1 := primePred p
  unfold tileScale
  positivity

/-- `log (2t) ≥ 2` once `t ≥ 6`, since `e² < 12`.  This keeps a factor `2` of the
logarithmic saving in the plain form. -/
lemma log_two_le {t : ℕ} (ht : 6 ≤ t) : 2 ≤ Real.log (2*(t:ℝ)) := by
  have ht' : (6:ℝ) ≤ (t:ℝ) := by exact_mod_cast ht
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  rw [h2]
  nlinarith

/-- The threshold without its logarithm and with the copy count bounded by `⌈B/C⌉`. -/
theorem scriptThreshold_le (p d r B : ℕ) [Fact p.Prime] :
    scriptThreshold p d r B ≤
      ⌈(B:ℝ)/(tileScale p d : ℝ)⌉₊ * (2^71 * boardScale p d * (6*(r+1))^(6*d-8)) := by
  unfold scriptThreshold
  simp only []
  set t := 6*(r+1) with ht
  have ht6 : 6 ≤ t := by omega
  have hC := tileScale_pos p d
  apply Nat.mul_le_mul
  · apply Nat.ceil_mono
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hC)
    exact_mod_cast Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  · have hlog := log_two_le ht6
    have hx : (2:ℝ)^65 * (boardScale p d : ℝ) * (t:ℝ)^(6*d-8)
        = 2 * ((2^64 * boardScale p d * t^(6*d-8) : ℕ) : ℝ) := by push_cast; ring
    have hle : (2:ℝ)^65 * (boardScale p d : ℝ) * (t:ℝ)^(6*d-8) / Real.log (2*(t:ℝ))
        ≤ ((2^64 * boardScale p d * t^(6*d-8) : ℕ) : ℝ) := by
      have hY : (0:ℝ) ≤ ((2^64 * boardScale p d * t^(6*d-8) : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [div_le_iff₀ (by linarith), hx]
      nlinarith
    have hceil := Nat.ceil_le.mpr hle
    calc 128 * ⌈(2:ℝ)^65 * (boardScale p d : ℝ) * (t:ℝ)^(6*d-8) / Real.log (2*(t:ℝ))⌉₊
        ≤ 128 * (2^64 * boardScale p d * t^(6*d-8)) := Nat.mul_le_mul_left _ hceil
      _ = 2^71 * boardScale p d * t^(6*d-8) := by ring

/-- **`php_size`, with the logarithmic saving.**  The number of holes is below the threshold
at `r = ⌈log₂ S⌉`, `S` the size of the script. -/
theorem php_size_log (hpos : 1 ≤ B) (hd : 2 ≤ d)
    {F : CNF (Fin (N+B) × Fin N)} (hF : F ⊆ FPHPT (Fin (N+B)) (Fin N))
    {l : ModTree.Script p (Fin (N+B) × Fin N)}
    (ref : ModTree.Refutes F l) (limit : ModTree.depth l ≤ d) :
    N < scriptThreshold p d (Nat.clog 2 (ModTree.size l)) B := by
  by_contra h
  have hlt := functional_explicit hpos hd (not_lt.mp h) hF ref limit
  exact absurd (Nat.le_pow_clog (by norm_num) _) (not_le.mpr hlt)

/-- **`php_size` at exponent `1/(6d−8)`.**  Every written script of depth at most `d ≥ 2`
refuting a subfamily of functional pigeonhole with `N + B` pigeons and `N` holes (`B ≥ 1`) has
size `S` with `N < ⌈B/C⌉ · 2^71 · A · (6(⌈log₂ S⌉ + 1))^(6d−8)`, where `C = tileScale p d` and
`A = boardScale p d` depend only on `p` and `d`. -/
theorem php_size (hpos : 1 ≤ B) (hd : 2 ≤ d)
    {F : CNF (Fin (N+B) × Fin N)} (hF : F ⊆ FPHPT (Fin (N+B)) (Fin N))
    {l : ModTree.Script p (Fin (N+B) × Fin N)}
    (ref : ModTree.Refutes F l) (limit : ModTree.depth l ≤ d) :
    N < ⌈(B:ℝ)/(tileScale p d : ℝ)⌉₊ *
      (2^71 * boardScale p d * (6*(Nat.clog 2 (ModTree.size l)+1))^(6*d-8)) :=
  lt_of_lt_of_le (php_size_log hpos hd hF ref limit) (scriptThreshold_le _ _ _ _)

end TheoremP.Mobius.NetData
