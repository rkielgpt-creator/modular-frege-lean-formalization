module

public import TheoremP.D9Net
public import TheoremP.PhpSizeOne

@[expose] public section

/-!
# From tiled D9 nets to written scripts

D9ScriptDecode constructs TileBarrier from the outstanding decoder data.
This conversion is conditional until those data are constructed.
The number of copies is 1 + (B-1)/b, using natural division. Padding
to N + copies*b labels avoids the extra hypothesis N ≥ 2M+b.
The two terms keep the saving in the second exponent.
Private review H10. The script step adapts NetScript, NetBound and PhpSizeLimit.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical ModFrege Graded TheoremP.Mobius.NetData
open TheoremP.Graded.D9Assembly
variable {r p d K N B : ℕ}
set_option exponentiation.threshold 512

/-- The four card conditions of d9_phpSL, for the full functional formula. -/
def TileBarrier (r p d K : ℕ) : Prop :=
  ∀ {P Q ι : Type} [Fintype P] [Fintype Q] [Fintype ι] [LinearOrder ι]
    (G : Net p (P × Q) ι d), Fintype.card ι ≤ 2^r →
    ∀ {k : ℕ}, 1 ≤ k → k * (2*d9m r p d K) ≤ Fintype.card Q →
    2*d9m r p d K + d9b r p d ≤ Fintype.card P →
    Fintype.card P ≤ Fintype.card Q + k*d9b r p d →
    ¬ Refutation G (FPHPT P Q)

def copies9 (r p d B : ℕ) := 1 + (B-1) / d9b r p d
def cutoff9 (r p d K B : ℕ) := copies9 r p d B * (2*d9m r p d K)

variable [Fact p.Prime]

lemma copies9_spec (r p d B : ℕ) [Fact p.Prime] :
    1 ≤ copies9 r p d B ∧ B ≤ copies9 r p d B * d9b r p d := by
  have hb : 0 < d9b r p d := pow_pos (Fact.out : p.Prime).pos _
  unfold copies9
  refine ⟨Nat.le_add_right _ _, ?_⟩
  rw [add_mul, one_mul, mul_comm ((B-1) / d9b r p d)]
  have h := Nat.div_add_mod (B-1) (d9b r p d)
  have hm := Nat.mod_lt (B-1) hb
  omega

/-- Padding changes neither the compiled gate indices nor their depths. -/
theorem d9_script (ready : TileBarrier r p d K) (hq : cutoff9 r p d K B ≤ N)
    {F : CNF (Fin (N+B) × Fin N)} (hF : F ⊆ FPHPT (Fin (N+B)) (Fin N))
    {l : ModTree.Script p (Fin (N+B) × Fin N)}
    (ref : ModTree.Refutes F l) (limit : ModTree.depth l ≤ d) :
    2^r < ModTree.size l := by
  let k := copies9 r p d B
  let b := d9b r p d
  let m := d9m r p d K
  have hk : 1 ≤ k := (copies9_spec r p d B).1
  have hB : B ≤ k*b := (copies9_spec r p d B).2
  have hn : k*(2*m) ≤ N := hq
  obtain ⟨f⟩ : Nonempty (Fin (N+B) ↪ Fin (N+k*b)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using Nat.add_le_add_left hB N)
  by_contra! small
  obtain ⟨G,hG,hcard⟩ := ref.compile limit
  let ι := ↥(ModTree.forest l)
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have hl : 2*m+b ≤ N+k*b :=
    Nat.add_le_add ((Nat.le_mul_of_pos_left _ hk).trans hn) (Nat.le_mul_of_pos_left _ hk)
  exact ready (padNet f G) (hcard.trans small) hk (by simpa using hn)
    (by simpa using hl) (by simp [b]) (pad_refutation f G hF hG)


def C9 (p d : ℕ) := 2^30*(d+1)*(LC p*(p-1)^(d-1))
def U9 (p d K : ℕ) := 2*K * (2*16384^2*(p*C9 p d)*(LC p*(p-1)^(d-2))^4)
def A9 (p d K : ℕ) := U9 p d K * (p*C9 p d)

lemma C9_pos (p d : ℕ) [Fact p.Prime] : 0 < C9 p d := by
  have h : 0 < p-1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  unfold C9 LC
  positivity

lemma A9_pos (p d : ℕ) [Fact p.Prime] (hK : 0 < K) : 0 < A9 p d K := by
  have h : 0 < p-1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have hp := (Fact.out : p.Prime).pos
  have hc := C9_pos p d
  unfold A9 U9 LC
  positivity

lemma d9b_bounds (r p d : ℕ) [Fact p.Prime] :
    C9 p d * (6*(r+1))^(d-1) ≤ d9b r p d ∧
    d9b r p d ≤ p*C9 p d * (6*(r+1))^(d-1) := by
  let t := 6*(r+1)
  let X := C9 p d * t^(d-1)
  have hx : 2^30*(d+1)*d9Δ r p d = X := by
    unfold d9Δ X C9 rate t
    rw [mul_pow]
    ring
  have hp := (Fact.out : p.Prime).one_lt
  unfold d9b
  rw [hx, mul_assoc p]
  refine ⟨Nat.le_pow_clog hp _, ?_⟩
  have hX : 0 < X := Nat.mul_pos (C9_pos p d) (pow_pos (by unfold t; omega) _)
  change p ^ Nat.clog p X ≤ p * X
  by_cases h1 : 1 < X
  · have h0 : Nat.clog p X ≠ 0 := by
      intro h0
      have h := Nat.le_pow_clog hp X
      rw [h0,pow_zero] at h
      omega
    have h := Nat.pow_pred_clog_lt_self hp h1
    rw [← Nat.succ_pred_eq_of_ne_zero h0, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left p h.le
  · rw [show X = 1 by omega]
    simpa using hp.le

set_option maxHeartbeats 1600000 in
lemma d9m_per_unit (r p d K : ℕ) [Fact p.Prime] (hd : 2 ≤ d) :
    2*d9m r p d K ≤ d9b r p d * (U9 p d K * (6*(r+1))^(5*d-8)) := by
  let t := 6*(r+1)
  let b := d9b r p d
  let η := d9η r p d
  calc
    2*d9m r p d K = b * (2*K * (2*16384^2*b*η^4) * t) := by
      unfold d9m d9n b η t
      ring
    _ ≤ b * (2*K * (2*16384^2*(p*C9 p d*t^(d-1))*η^4) * t) := by
      have hb : b ≤ p*C9 p d*t^(d-1) := (d9b_bounds r p d).2
      gcongr
    _ = _ := by
      change _ = b * (U9 p d K * t^(5*d-8))
      unfold U9 η d9η rate t
      rw [mul_pow (6*(r+1)) (p-1), show 5*d-8 = (d-1)+(d-2)*4+1 by omega,
        pow_add, pow_add, pow_mul]
      ring

lemma d9m_board (r p d K : ℕ) [Fact p.Prime] (hd : 2 ≤ d) :
    2*d9m r p d K ≤ A9 p d K * (6*(r+1))^(6*d-9) := by
  apply (d9m_per_unit r p d K hd).trans
  apply (Nat.mul_le_mul_right _ (d9b_bounds r p d).2).trans
  unfold A9
  rw [show 6*d-9 = (d-1)+(5*d-8) by omega, pow_add]
  exact le_of_eq (by ring)

lemma cutoff9_le (r p d K B : ℕ) [Fact p.Prime] (hd : 2 ≤ d) :
    cutoff9 r p d K B ≤ A9 p d K * (6*(r+1))^(6*d-9) +
      (B-1) * (U9 p d K * (6*(r+1))^(5*d-8)) := by
  unfold cutoff9 copies9
  rw [add_mul, one_mul]
  refine Nat.add_le_add (d9m_board r p d K hd) ?_
  apply (Nat.mul_le_mul_left _ (d9m_per_unit r p d K hd)).trans
  rw [← mul_assoc, mul_comm ((B-1)/d9b r p d)]
  exact Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)


/-- Written size with two separate powers, including variable surplus. -/
theorem d9_two_term (hd : 2 ≤ d)
    {F : CNF (Fin (N+B) × Fin N)} (hF : F ⊆ FPHPT (Fin (N+B)) (Fin N))
    {l : ModTree.Script p (Fin (N+B) × Fin N)}
    (ref : ModTree.Refutes F l) (limit : ModTree.depth l ≤ d)
    (ready : TileBarrier (Nat.clog 2 (ModTree.size l)) p d K) :
    let t := 6*(Nat.clog 2 (ModTree.size l)+1)
    N < A9 p d K * t^(6*d-9) + (B-1) * (U9 p d K * t^(5*d-8)) := by
  let r := Nat.clog 2 (ModTree.size l)
  have hlt : N < cutoff9 r p d K B := by
    by_contra! h
    exact absurd (Nat.le_pow_clog (by norm_num) _) (not_le.mpr (d9_script ready h hF ref limit))
  exact hlt.trans_le (cutoff9_le r p d K B hd)

/-- The fixed one-pigeon bound, as a real logarithmic inequality. -/
theorem d9_limit (hd : 2 ≤ d) (hK : 0 < K)
    {F : CNF (Var N)} (hF : F ⊆ FPHP N)
    {l : ModTree.Script p (Var N)} (ref : ModTree.Refutes F l)
    (limit : ModTree.depth l ≤ d)
    (ready : TileBarrier (Nat.clog 2 (ModTree.size l)) p d K) :
    ((N:ℝ) / (A9 p d K : ℝ))^(((6*d-9 : ℕ) : ℝ)⁻¹) / 6 - 2 <
      Real.logb 2 (ModTree.size l) := by
  let S := ModTree.size l
  let t := 6*(Nat.clog 2 S + 1)
  let a := 6*d-9
  have ha : a ≠ 0 := by unfold a; omega
  have h : N < A9 p d K * t^a := by
    simpa only [Nat.sub_self, zero_mul, add_zero] using
      (d9_two_term (B := 1) hd (FPHP_eq N ▸ hF) ref limit ready)
  have hA : 0 < (A9 p d K : ℝ) := by exact_mod_cast A9_pos p d hK
  have hx : (N:ℝ) / (A9 p d K : ℝ) < (t:ℝ)^a := by
    rw [div_lt_iff₀ hA, mul_comm]
    exact_mod_cast h
  have hr := Real.rpow_lt_rpow (by positivity) hx
    (show (0:ℝ) < (a:ℝ)⁻¹ by
      exact inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero ha))
  rw [Real.pow_rpow_inv_natCast (Nat.cast_nonneg t) ha] at hr
  have ht : (t:ℝ) ≤ 6*(Real.logb 2 S + 2) := by
    unfold t
    push_cast
    linarith [clog_le_logb S]
  change ((N:ℝ) / (A9 p d K : ℝ))^((a:ℝ)⁻¹) / 6 - 2 < Real.logb 2 S
  linarith

end TheoremP.Mobius.Stage

