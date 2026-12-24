module

public import TheoremP.NetScript
public import TheoremP.NetConstants

@[expose] public section
/-! A single explicit bound for functional PHP scripts, with the logarithmic saving.
The two constants depend only on the modulus and the depth. -/
noncomputable section
namespace TheoremP.Mobius.NetData
open Finset Classical ModFrege Graded Matching Common Light
variable {p d r t B N : ℕ} [Fact p.Prime]
set_option exponentiation.threshold 512

def tileScale (p d : ℕ) :=
  2^26*(d+1)*(2^30*(p-1)*(p-1)^(d-1))

def boardScale (p d : ℕ) :=
  2*(16384*(p*tileScale p d)*(2^30*(p-1)*(p-1)^(d-2))^2)^2

def scriptThreshold (p d r B : ℕ) : ℕ :=
  let t := 6*(r+1)
  ⌈(B:ℝ)/(↑(tileScale p d * t^(d-1) : ℕ) : ℝ)⌉₊ *
    (128 * ⌈(2:ℝ)^65 * (boardScale p d : ℝ) * (t:ℝ)^(6*d-8) / Real.log (2*(t:ℝ))⌉₊)

private lemma cutoff_eq (p d t : ℕ) :
    2^26*(d+1)*(2^30*(p-1)*(rate p t)^(d-1)) = tileScale p d * t^(d-1) := by
  unfold tileScale rate
  rw [mul_pow]
  ring

private lemma board_eq (p d t : ℕ) (hd : 2 ≤ d) :
    t^2 * (2*(16384*(p*(tileScale p d*t^(d-1)))*(2^30*(p-1)*(rate p t)^(d-2))^2)^2)
      = boardScale p d * t^(6*d-8) := by
  unfold rate boardScale
  rw [mul_pow t (p-1)]
  rw [show 6*d-8 = 2+(d-1)*2+(d-2)*4 by omega, pow_add, pow_add, pow_mul, pow_mul]
  ring

set_option maxHeartbeats 800000 in
/-- Every depth-at-most-d written refutation of any subfamily has size above 2^r
once the number of holes reaches scriptThreshold. No board witnesses are inputs. -/
theorem functional_explicit (hpos : 1 ≤ B) (hd : 2 ≤ d)
    (hq : scriptThreshold p d r B ≤ N)
    {F : CNF (Fin (N+B) × Fin N)} (hF : F ⊆ FPHPT (Fin (N+B)) (Fin N))
    {l : ModTree.Script p (Fin (N+B) × Fin N)}
    (ref : ModTree.Refutes F l) (limit : ModTree.depth l ≤ d) : 2^r < ModTree.size l := by
  let t := 6*(r+1)
  let L := 2^30*(p-1)
  let η := L*(rate p t)^(d-2)
  let Δ := L*(rate p t)^(d-1)
  let M := tileScale p d * t^(d-1)
  have ht : t = 6*(r+1) := rfl
  have ht6 : 6 ≤ t := by omega
  have hM : 2^26*(d+1)*Δ = M := cutoff_eq _ _ _
  obtain ⟨e,hlo,hhi,_,hB,hlog,hS,hlarge⟩ :=
    functional_parameters_at p (2^26) le_rfl (by norm_num) hd ht (show L = 2^30*(p-1) from rfl)
      (show η = L*(rate p t)^(d-2) from rfl) (show Δ = L*(rate p t)^(d-1) from rfl)
  rw [hM] at hlo hhi
  let n := 2*(16384*p^e*η^2)^2
  refine functional_script (n:=n) (b:=p^e) (L:=L) (η:=η) (Δ:=Δ) hpos ?_ hd ht
    rfl rfl rfl e hB hlog hS rfl rfl hlarge hF ref limit
  have hMp : 0 < M := by
    have := (Fact.out : Nat.Prime p).two_le
    unfold M tileScale
    have hp : 0 < p-1 := by omega
    positivity
  refine le_trans (Nat.mul_le_mul ?_ ?_) hq
  · exact Nat.ceil_mono (div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast hMp : (0:ℝ) < (M:ℝ)) (by exact_mod_cast hlo))
  · have hscale : t^2*n ≤ boardScale p d * t^(6*d-8) := by
      rw [← board_eq p d t hd]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hhi.le)) _))
    change 2 * (64 * ⌈ratio t n⌉₊) ≤ 128 * ⌈(2:ℝ)^65 * (boardScale p d : ℝ)
      * (t:ℝ)^(6*d-8) / Real.log (2*(t:ℝ))⌉₊
    rw [← Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    apply Nat.ceil_mono
    apply div_le_div_of_nonneg_right _ (by linarith [log_large ht6])
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hscale) (by positivity)

end TheoremP.Mobius.NetData

