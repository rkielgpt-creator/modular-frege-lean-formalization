module

public import TheoremP.LightProb
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.GCongr

@[expose] public section

/-! Numerical scale for the logarithmic saving.

Constants (22 Dec 2026, constant seat, `lines/L5-ac0p-frege/CONSTANTS.md`): the degree cap `A`
only has to lie between `2·q·m/t + 8t + log 3M` (`cap`) and `(cut − 2·q·u)/(8t)` (`final_tail`).
It was `n/(2^75 t)`, far below the second limit `≈ n/(2^25 t)`; at `n/(2^27 t)` the lower bound on
the outer board `M·log(2t) ≥ 2^71·t²·n` suffices (it was `2^120`), which cuts `2^49` from `M`. -/
noncomputable section
namespace TheoremP.Light
set_option exponentiation.threshold 512
open Real Finset Classical

structure Scale where
  t : ℝ
  n : ℝ
  m : ℝ
  M : ℝ
  ht : 1 ≤ t
  hn : 2^260*t^2 ≤ n
  hm : m = 2^40*t*n
  hM : 1 ≤ M
  lo : 2^71*t^2*n ≤ M*log (2*t)
  hi : M ≤ 2^121*t^2*n

namespace Scale
variable (s : Scale)

def ell := log (2*s.t)
def q := 2*s.n/s.M
def u := 64*s.t*s.m/s.ell
def A := s.n/(2^27*s.t)
def E := 2^12*s.t*s.M
def cut := s.n/2^22

lemma tpos : 0 < s.t := lt_of_lt_of_le zero_lt_one s.ht
lemma npos : 0 < s.n := by
  have := s.tpos
  exact lt_of_lt_of_le (by positivity) s.hn
lemma mpos : 0 < s.m := by
  have := s.tpos
  have := s.npos
  rw [s.hm]
  positivity
lemma Mpos : 0 < s.M := lt_of_lt_of_le zero_lt_one s.hM
lemma epos : 0 < s.ell := log_pos (by linarith [s.ht])
lemma qpos : 0 < s.q := div_pos (mul_pos (by norm_num) s.npos) s.Mpos
lemma Apos : 0 < s.A := div_pos s.npos (mul_pos (by norm_num) s.tpos)
lemma upos : 0 < s.u := by
  have := s.tpos
  have := s.mpos
  have := s.epos
  unfold u
  positivity
lemma Epos : 0 < s.E := by
  have := s.tpos
  have := s.Mpos
  unfold E
  positivity

lemma ell_le : s.ell ≤ 2*s.t := (log_le_sub_one_of_pos (by linarith [s.ht])).trans
  (by linarith)

/-- `log (2t) ≤ t` for `t ≥ 1`: `log 2 < 1` and `log t ≤ t − 1`. -/
lemma ell_le_t : s.ell ≤ s.t := by
  have ht := s.tpos
  unfold ell
  rw [log_mul (by norm_num) ht.ne']
  linarith [log_le_sub_one_of_pos ht, log_two_lt_d9]

lemma mean : s.q*s.E = 2^13*s.t*s.n := by
  have := s.Mpos
  unfold q E
  field_simp

lemma mean_large : s.q*(s.E/(s.m/s.t)) ≤ s.t/2^27 := by
  have := s.Mpos
  have := s.npos
  have := s.tpos
  rw [← mul_div_assoc,s.mean,s.hm]
  field_simp
  norm_num

lemma mean_low : s.q*(s.m/s.t) ≤ s.n/(2^30*s.t) := by
  have ht := s.tpos
  have hn := s.npos
  have hM := s.Mpos
  have h : 2^71*s.t*s.n ≤ s.M := by
    have hh := s.lo.trans (mul_le_mul_of_nonneg_left s.ell_le_t hM.le)
    apply (mul_le_mul_iff_left₀ (show 0 < s.t by positivity)).mp
    linarith
  unfold q
  rw [s.hm]
  field_simp
  linarith

lemma log_bound : log (3*s.M) ≤ 4*√s.n := by
  have ht := s.tpos
  have hn := s.npos
  have hM := s.Mpos
  have h : 3*s.M ≤ s.n^2 := by
    have := mul_le_mul_of_nonneg_right s.hn hn.le
    linarith [s.hi,show 0 < s.t^2*s.n by positivity]
  have hsq : 0 < √s.n := by positivity
  calc
    _ ≤ log (s.n^2) := log_le_log (by positivity) h
    _ = 4*log (√s.n) := by rw [log_pow,log_sqrt hn.le]; norm_num; ring
    _ ≤ _ := by linarith [log_le_sub_one_of_pos hsq]

lemma cap : 2*(s.q*(s.m/s.t))-s.A ≤ -8*s.t-log (3*s.M) := by
  have ht := s.tpos
  have hn := s.npos
  have h : 2^130*s.t ≤ √s.n := by
    apply (le_sqrt (by positivity) hn.le).mpr
    exact s.hn.trans' (by ring_nf; exact le_rfl)
  have hs : 2^130*s.t*√s.n ≤ s.n := by
    simpa [sq_sqrt,hn.le,← sq] using mul_le_mul_of_nonneg_right h (sqrt_nonneg s.n)
  have h1 : 8*s.t + 4*√s.n ≤ s.n/(2^76*s.t) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [s.hn,show 0 ≤ s.t^2 by positivity,show 0 ≤ s.t*√s.n by positivity]
  have h2 : 2*(s.n/(2^30*s.t)) + s.n/(2^76*s.t) ≤ s.A := by
    unfold A
    field_simp
    norm_num
  linarith only [s.mean_low,s.log_bound,h1,h2]

lemma tilted : ((exp (s.ell)-1)*(s.q*s.E) - (s.ell)*s.u)/s.m ≤ -32*s.t := by
  have ht := s.tpos
  have hn := s.npos
  have hm := s.mpos
  have he := s.epos
  have h3 : s.ell*s.u = 64*s.t*s.m := by unfold u; field_simp
  rw [div_le_iff₀ hm, h3, s.mean,s.hm,show exp s.ell = 2*s.t by unfold ell; rw [exp_log (by positivity)]]
  linarith [
    show 0 < s.t^2*s.n by positivity, show 0 < s.t*s.n by positivity]

lemma final_mean : s.q*s.u ≤ s.n/2^24 := by
  have ht := s.tpos
  have hn := s.npos
  have hM := s.Mpos
  have he := s.epos
  unfold q u
  rw [s.hm]
  field_simp
  have h : 2^71*s.t^2*s.n ≤ s.M*s.ell := s.lo
  linarith

lemma final_tail : (2*(s.q*s.u) - s.cut)/s.A ≤ -8*s.t := by
  have ht := s.tpos
  rw [div_le_iff₀ s.Apos,show -8*s.t*s.A = -8*s.n/2^27 by unfold A;field_simp]
  unfold cut
  linarith [s.final_mean,s.npos]

lemma large_edges : (8*s.t)*(8*s.t) ≤ s.cut := by
  unfold cut
  linarith [s.hn,s.npos]

lemma tails :
    2 * exp (-7*s.t) + 2 * exp (-32*s.t) + 4 * exp (-8*s.t) ≤ exp (-4*s.t) := by
  have h7 : 8*exp (-7*s.t) ≤ exp (-4*s.t) := by
    have h : (8:ℝ) ≤ exp (3*s.t) := by
      calc
        _ = (2:ℝ)^3 := by norm_num
        _ ≤ (exp 1)^3 := pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le _
        _ = exp (3*1) := by rw [show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,exp_nat_mul]
        _ ≤ _ := exp_le_exp.mpr (by linarith [s.ht])
    calc
      _ ≤ exp (3*s.t)*exp (-7*s.t) := mul_le_mul_of_nonneg_right h (exp_pos _).le
      _ = _ := by rw [← exp_add]; ring_nf
  have h8 := exp_le_exp.mpr (show -8*s.t ≤ -7*s.t by linarith [s.ht])
  have h32 := exp_le_exp.mpr (show -32*s.t ≤ -7*s.t by linarith [s.ht])
  linarith only [h7,h8,h32]

end Scale
end TheoremP.Light
