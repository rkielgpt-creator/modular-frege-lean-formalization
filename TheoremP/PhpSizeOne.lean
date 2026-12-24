module

public import TheoremP.PhpSizeLimit

@[expose] public section

/-!
# The `1/(6d−8)` bound for `PHP N` and `FPHP N` (one extra pigeon)

`php_size` and `php_size_limit` at `B = 1`, in the `PHP N` / `FPHP N` form of the older
theorems (`TheoremP.Graded.php_size` at `6d−4`, `theoremP'_uniform`), so that the comparison
is a theorem.  Asked for by the meaning check `audits/graded-6d8-meaning-check.md` (PR 641).

For the dependence on the surplus `B` (exponent `1/(5d−7)`), cite `php_size_log`, not
`php_size`.

Written by the thread "Finish the formal stronger-exponent theorem" (account 3), 22 Dec 2026.
HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.NetData
open ModFrege
variable {p d N : ℕ} [Fact p.Prime]
set_option exponentiation.threshold 512

lemma FPHP_eq (N : ℕ) : FPHP N = FPHPT (Fin (N+1)) (Fin N) := by
  unfold FPHP PHP FPHPT pigeonClauses holeClauses functionalClauses pigeonVars negPair negPairT
  congr!

lemma ceil_one_div_tileScale (p d : ℕ) [Fact p.Prime] :
    ⌈((1:ℕ):ℝ)/(tileScale p d : ℝ)⌉₊ = 1 := by
  have hC : (1:ℝ) ≤ (tileScale p d : ℝ) := by exact_mod_cast tileScale_pos p d
  apply le_antisymm
  · exact Nat.ceil_le.mpr (by rw [Nat.cast_one, div_le_iff₀ (by linarith)]; linarith)
  · exact Nat.ceil_pos.mpr (by positivity)

/-- **`FPHP N` and its subfamilies at exponent `1/(6d−8)`.** -/
theorem fphp_size (hd : 2 ≤ d) {F : CNF (Var N)} (hF : F ⊆ FPHP N)
    {l : ModTree.Script p (Var N)} (ref : ModTree.Refutes F l)
    (limit : ModTree.depth l ≤ d) :
    N < 2^71 * boardScale p d * (6*(Nat.clog 2 (ModTree.size l)+1))^(6*d-8) := by
  have h := php_size (B := 1) le_rfl hd (FPHP_eq N ▸ hF) ref limit
  rwa [ceil_one_div_tileScale, one_mul] at h

/-- **`PHP N` at exponent `1/(6d−8)`.** -/
theorem php_size_one (hd : 2 ≤ d) {l : ModTree.Script p (Var N)}
    (ref : ModTree.Refutes (PHP N) l) (limit : ModTree.depth l ≤ d) :
    N < 2^71 * boardScale p d * (6*(Nat.clog 2 (ModTree.size l)+1))^(6*d-8) :=
  fphp_size hd (PHP_subset_FPHP N) ref limit

/-- The limit form for subfamilies of `FPHP N`:
`(N·log N / M)^{1/(6d−8)}/6 − 2 < log₂ S`, `M = limitConst p d 1`. -/
theorem fphp_size_limit (hd : 2 ≤ d) {F : CNF (Var N)} (hF : F ⊆ FPHP N)
    {l : ModTree.Script p (Var N)} (ref : ModTree.Refutes F l)
    (limit : ModTree.depth l ≤ d) :
    ((N:ℝ) * Real.log N / limitConst p d 1)^((((6*d-8 : ℕ) : ℝ))⁻¹) / 6 - 2 <
      Real.logb 2 (ModTree.size l) :=
  php_size_limit (B := 1) le_rfl hd (FPHP_eq N ▸ hF) ref limit

/-- The limit form for `PHP N`. -/
theorem php_size_one_limit (hd : 2 ≤ d) {l : ModTree.Script p (Var N)}
    (ref : ModTree.Refutes (PHP N) l) (limit : ModTree.depth l ≤ d) :
    ((N:ℝ) * Real.log N / limitConst p d 1)^((((6*d-8 : ℕ) : ℝ))⁻¹) / 6 - 2 <
      Real.logb 2 (ModTree.size l) :=
  fphp_size_limit hd (PHP_subset_FPHP N) ref limit

end TheoremP.Mobius.NetData
