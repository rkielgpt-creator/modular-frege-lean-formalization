module

public import TheoremP.LightAdditive
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section

open Classical Finset Real
noncomputable section
namespace FregeAppendixC
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem chooseFourBound (R F w : ℕ) (hw : w≤F) (hFR : F≤R) (h4 : R≤4*(F-w)) :
    (R.choose w : ℝ) ≤ 4^w*(F.choose w : ℝ) := by
  induction w generalizing R F with
  | zero => simp
  | succ w ih =>
    cases F with
    | zero => omega
    | succ F =>
      cases R with
      | zero => omega
      | succ R =>
        have hr : R≤4*(F-w) := by omega
        have hf : w≤F := by omega
        have hfr : F≤R := by omega
        have h := ih R F hf hfr hr
        have hR : ((R+1:ℕ):ℝ) * (R.choose w:ℝ) =
            ((R+1).choose (w+1):ℝ) * ((w+1:ℕ):ℝ) := by
          exact_mod_cast Nat.add_one_mul_choose_eq R w
        have hF : ((F+1:ℕ):ℝ) * (F.choose w:ℝ) =
            ((F+1).choose (w+1):ℝ) * ((w+1:ℕ):ℝ) := by
          exact_mod_cast Nat.add_one_mul_choose_eq F w
        have hRatio : ((R+1:ℕ):ℝ) ≤ 4*((F+1:ℕ):ℝ) := by
          exact_mod_cast (show R+1≤4*(F+1) by omega)
        apply (mul_le_mul_iff_right₀ (by positivity : 0 < ((w+1:ℕ):ℝ))).1
        calc
          _ = ((R+1:ℕ):ℝ)*(R.choose w:ℝ) := by rw [mul_comm,←hR]
          _ ≤ (4*((F+1:ℕ):ℝ))*(4^w*(F.choose w:ℝ)) :=
            mul_le_mul hRatio h (Nat.cast_nonneg _) (by positivity)
          _ = 4^(w+1)*(((F+1:ℕ):ℝ)*(F.choose w:ℝ)) := by ring
          _ = _ := by rw [hF] <;> ring

def pZero (R F w : ℕ) : ℝ := (F.choose w : ℝ)/(R.choose w : ℝ)/2^w

def pOne (R F U w : ℕ) : ℝ := (U:ℝ)*(F.choose (w-1):ℝ)/(R.choose w:ℝ)/2^(w-1)

theorem pZeroBounds {R F w : ℕ} (hw : 0<w) (hwF : w≤F) (hFR : F≤R)
    (h4 : R≤4*(F-w)) : 0<pZero R F w ∧ (1/8:ℝ)^w ≤ pZero R F w ∧ pZero R F w ≤ 1/2 := by
  have hRc : 0 < (R.choose w:ℝ) := by exact_mod_cast Nat.choose_pos (hwF.trans hFR)
  have hFc : 0 < (F.choose w:ℝ) := by exact_mod_cast Nat.choose_pos hwF
  have hlow : (1/4:ℝ)^w ≤ (F.choose w:ℝ)/(R.choose w:ℝ) := by
    rw [le_div_iff₀ hRc]
    have h := chooseFourBound R F w hwF hFR h4
    calc
      _ = (R.choose w:ℝ)/4^w := by rw [div_pow,one_pow]; ring
      _ ≤ _ := (div_le_iff₀ (by positivity)).2 (by simpa [mul_comm] using h)
  have hu : (F.choose w:ℝ)/(R.choose w:ℝ) ≤ 1 := by
    apply (div_le_one hRc).2
    exact_mod_cast Nat.choose_le_choose w hFR
  refine ⟨by unfold pZero; positivity,?_,?_⟩
  · unfold pZero
    calc
      _ = ((1/4:ℝ)^w)/2^w := by rw [← div_pow]; norm_num
      _ ≤ _ := div_le_div_of_nonneg_right hlow (by positivity)
  · unfold pZero
    have hpow : (2:ℝ) ≤ 2^w := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 1≤w by omega)
    calc
      _ ≤ 1/2^w := div_le_div_of_nonneg_right hu (by positivity)
      _ ≤ 1/2 := by gcongr

theorem pOneRatio {R F U w : ℕ} (hw : 0<w) (hwF : w≤F) (hFR : F≤R) :
    pOne R F U w = pZero R F w * (2*(w:ℝ)*U/((F-w+1:ℕ):ℝ)) := by
  have hRc : 0 < (R.choose w:ℝ) := by exact_mod_cast Nat.choose_pos (hwF.trans hFR)
  have hden : 0 < ((F-w+1:ℕ):ℝ) := by positivity
  have hstep : F.choose w*w=F.choose (w-1)*(F-w+1) := by
    have h := Nat.choose_succ_right_eq F (w-1)
    rw [show w-1+1=w by omega] at h
    rw [show F-(w-1)=F-w+1 by omega] at h
    exact h
  have hCast : (F.choose w : ℝ)*(w:ℝ) = (F.choose (w-1):ℝ)*((F-w+1:ℕ):ℝ) := by
    exact_mod_cast hstep
  have hpow : (2:ℝ)^w = 2^(w-1)*2 := by rw [← pow_succ,show w-1+1=w by omega]
  unfold pOne pZero
  rw [hpow]
  field_simp
  nlinarith

theorem noZeroProbability {p C lam : ℝ} (hp : 0<p) (hp1 : p≤1/2)
    (hC : 0≤C) (hl : 0≤lam) (L : ℕ) (hL : (L:ℝ)≤C*lam/p+1) :
    exp (-2*C*lam-2) ≤ (1-p)^L := by
  have hpp : 0<1-p := by linarith
  have hlog : -2*p≤log (1-p) := by
    have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hpp)
    rw [Real.log_inv] at hh
    have hfrac : (1-p)⁻¹-1 ≤ 2*p := by
      rw [inv_eq_one_div,div_sub_one hpp.ne']
      apply (div_le_iff₀ hpp).2
      nlinarith
    linarith
  have hLp : (L:ℝ)*p≤C*lam+1 := by
    have hh := mul_le_mul_of_nonneg_right hL hp.le
    rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at hh
    linarith
  have he : -2*C*lam-2≤(L:ℝ)*log (1-p) := by
    have hh := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg L)
    nlinarith
  rw [← Real.exp_log (pow_pos hpp L),Real.log_pow]
  exact Real.exp_le_exp.mpr he

theorem paperTrialBounds (M n b t : ℕ) (ht : 2000≤t)
    (hn : 2^269*t^2≤n) (hb : 1≤b ∧ b≤n) (hnM : n≤M)
    (hlam : (M:ℝ)/n≤(1/2^42:ℝ)*t) :
    let w := t/100
    let k := 2^20*t
    let R := 2*M+b
    let F := 2*M-n
    let U := n+b
    let lam := (M:ℝ)/n
    let p := pZero R F w
    let q := pOne R F U w
    let L := ⌈(2^34:ℝ)*lam/p⌉₊
    0<p ∧ (1/8:ℝ)^w≤p ∧ p≤1/2 ∧
      p*(w:ℝ)/lam≤q ∧ q≤8*p*(w:ℝ)/lam ∧
      (100*k:ℕ) ≤ L*q/(1-p) ∧
      L*q/(1-p) ≤ (2^40:ℝ)*t ∧
      exp (-(2^35:ℝ)*lam-2) ≤ (1-p)^L := by
  intro w k R F U lam p q L
  have htp : 0<t := by omega
  have hnp : 0<n := by
    have : 0<2^269*t^2 := by positivity
    omega
  have hMp : 0<M := hnp.trans_le hnM
  have hlamp : 0<lam := by dsimp [lam]; positivity
  have hlam1 : 1≤lam := by
    dsimp [lam]
    apply (one_le_div (by exact_mod_cast hnp)).2
    exact_mod_cast hnM
  have hw : 0<w := by dsimp [w]; omega
  have hw4 : 4*w≤M := by
    dsimp [w]
    have hh : t≤n := by
      have h1 : t≤t^2 := by nlinarith
      have h2 : t^2≤2^269*t^2 := by exact Nat.le_mul_of_pos_left _ (by positivity)
      omega
    omega
  have hwF : w≤F := by dsimp [F]; omega
  have hFR : F≤R := by dsimp [F,R]; omega
  have h4 : R≤4*(F-w) := by dsimp [F,R]; omega
  obtain ⟨hp,hlow,hhalf⟩ := pZeroBounds hw hwF hFR h4
  have hp' : 0<p := hp
  have hq : q = p*(2*(w:ℝ)*U/((F-w+1:ℕ):ℝ)) := pOneRatio hw hwF hFR
  have hdenp : 0<((F-w+1:ℕ):ℝ) := by positivity
  have hdenlo : (M:ℝ)/2≤((F-w+1:ℕ):ℝ) := by
    apply (div_le_iff₀ (by norm_num: (0:ℝ)<2)).2
    exact_mod_cast (show M≤(F-w+1)*2 by dsimp [F]; omega)
  have hdenhi : ((F-w+1:ℕ):ℝ)≤2*M := by
    exact_mod_cast (show F-w+1≤2*M by dsimp [F]; omega)
  have hUlo : (n:ℝ)≤U := by exact_mod_cast (show n≤U by dsimp [U]; omega)
  have hUhi : (U:ℝ)≤2*n := by exact_mod_cast (show U≤2*n by dsimp [U]; omega)
  have hnR : 0<(n:ℝ) := by exact_mod_cast hnp
  have hMR : 0<(M:ℝ) := by exact_mod_cast hMp
  have hlameq : lam*(n:ℝ)=M := by dsimp [lam]; field_simp
  have hq' : q=(2*p*(w:ℝ)*U)/((F-w+1:ℕ):ℝ) := by
    rw [hq,←mul_div_assoc]
    congr 1
    ring
  have hqlo : p*(w:ℝ)/lam≤q := by
    rw [hq',div_le_div_iff₀ hlamp hdenp]
    have hprod := mul_le_mul_of_nonneg_left hUlo hlamp.le
    have h1 : ((F-w+1:ℕ):ℝ)≤2*lam*U := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0≤p*w by positivity)
    nlinarith
  have hqhi : q≤8*p*(w:ℝ)/lam := by
    rw [hq',div_le_div_iff₀ hdenp hlamp]
    have hprod := mul_le_mul_of_nonneg_left hUhi hlamp.le
    have h1 : 2*(U:ℝ)*lam≤8*((F-w+1:ℕ):ℝ) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0≤p*w by positivity)
    nlinarith
  have hqnon : 0≤q := (by positivity : 0≤p*(w:ℝ)/lam).trans hqlo
  have hLp : (2^34:ℝ)*lam/p≤L := Nat.le_ceil _
  have hLupper : (L:ℝ)≤(2^34:ℝ)*lam/p+1 :=
    (Nat.ceil_lt_add_one (by positivity : 0≤(2^34:ℝ)*lam/p)).le
  have hcond : 0<1-p := by linarith
  have hqcondlo : q≤q/(1-p) := by
    apply (le_div_iff₀ hcond).2
    nlinarith
  have hqcondhi : q/(1-p)≤16*p*(w:ℝ)/lam := by
    apply (div_le_iff₀ hcond).2
    have hh : 8*p*(w:ℝ)/lam≤16*p*(w:ℝ)/lam*(1-p) := by
      have hh := mul_le_mul_of_nonneg_left (show (1/2:ℝ)≤1-p by linarith)
        (by positivity : 0≤16*p*(w:ℝ)/lam)
      calc
        _ = (16*p*(w:ℝ)/lam)*(1/2) := by ring
        _ ≤ _ := hh
    exact hqhi.trans hh
  have hμlo : (2^34:ℝ)*w≤L*q/(1-p) := by
    calc
      _ = ((2^34:ℝ)*lam/p)*(p*w/lam) := by field_simp
      _ ≤ (L:ℝ)*q := mul_le_mul hLp hqlo (by positivity) (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hqcondlo (Nat.cast_nonneg _)
  have hkw : ((100*k:ℕ):ℝ)≤(2^34:ℝ)*w := by
    exact_mod_cast (show 100*k≤2^34*w by dsimp [k,w]; omega)
  have hμhi : (L:ℝ)*q/(1-p)≤16*((2^34:ℝ)+1)*w := by
    rw [mul_div_assoc]
    calc
      _ ≤ ((2^34:ℝ)*lam/p+1)*(16*p*w/lam) :=
        mul_le_mul hLupper hqcondhi (by positivity) (by positivity)
      _ = 16*(2^34:ℝ)*w+16*p*w/lam := by field_simp <;> ring
      _ ≤ _ := by
        have hh : p/lam≤1 := by apply (div_le_one hlamp).2; linarith
        have hh' := mul_le_mul_of_nonneg_left hh (by positivity : 0≤16*(w:ℝ))
        have hx : 16*p*w/lam≤16*w := by convert hh' using 1 <;> ring
        linarith
  have hwle : (w:ℝ)≤t := by exact_mod_cast (show w≤t by dsimp [w]; omega)
  have hμhi' : 16*((2^34:ℝ)+1)*w≤(2^40:ℝ)*t := by nlinarith
  refine ⟨hp',hlow,hhalf,hqlo,hqhi,hkw.trans hμlo,hμhi.trans hμhi',?_⟩
  convert noZeroProbability hp' hhalf (show 0≤(2^34:ℝ) by positivity) hlamp.le L hLupper using 1 <;> ring

#print axioms chooseFourBound
#print axioms pZeroBounds
#print axioms pOneRatio
#print axioms noZeroProbability
#print axioms paperTrialBounds
end FregeAppendixC

