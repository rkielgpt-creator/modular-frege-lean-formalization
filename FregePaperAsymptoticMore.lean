module

public import FregePaperAsymptotic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

open Filter Real
open scoped Topology
noncomputable section
namespace FregePaperArithmetic
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Exact root transport for a variable denominator bounded by a power of N. -/
theorem scaledRootLower (N A C θ : ℝ) (e : ℕ)
    (hN:0<N) (hA:0<A) (hC:0<C) (he:0<e) (hbound:A≤C*N^θ) :
    N^((1-θ)/(e:ℝ)) / C^((e:ℝ)⁻¹) ≤ (N/A)^((e:ℝ)⁻¹) := by
  have hden:0<C*N^θ:=mul_pos hC (rpow_pos_of_pos hN _)
  have heR:0<(e:ℝ):=by exact_mod_cast he
  have hratio : N/(C*N^θ)=N^(1-θ)/C := by
    rw [Real.rpow_sub hN,Real.rpow_one]
    field_simp
  calc
    _ = (N^(1-θ)/C)^((e:ℝ)⁻¹) := by
      rw [Real.div_rpow (rpow_nonneg hN.le _) hC.le,←Real.rpow_mul hN.le]
      ring
    _ = (N/(C*N^θ))^((e:ℝ)⁻¹) := by rw [hratio]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hN.le hA hbound) (by positivity)

/-- The two-term logarithmic estimate retains the one-surplus exponent
when B-1 is bounded by a constant times N^((e-f)/e). -/
theorem surplusExponentPersistent (N A U B K : ℝ) (e f : ℕ)
    (hN:0<N) (hA:0<A) (hU:0<U) (hB:0<B) (hK:0<K)
    (he:0<e) (hf:0<f) (hef:f≤e)
    (hBbound:B≤K*N^(((e:ℝ)-f)/e)) :
    min ((2*A)^((e:ℝ)⁻¹))⁻¹ ((2*U*K)^((f:ℝ)⁻¹))⁻¹ * N^((e:ℝ)⁻¹) ≤
      min ((N/(2*A))^((e:ℝ)⁻¹)) ((N/(2*U*B))^((f:ℝ)⁻¹)) := by
  have heR:0<(e:ℝ):=by exact_mod_cast he
  have hfR:0<(f:ℝ):=by exact_mod_cast hf
  have hX : ((2*A)^((e:ℝ)⁻¹))⁻¹*N^((e:ℝ)⁻¹) = (N/(2*A))^((e:ℝ)⁻¹) := by
    rw [Real.div_rpow hN.le (by positivity)]
    ring
  have hden : 2*U*B≤(2*U*K)*N^(((e:ℝ)-f)/e) := by
    calc
      _ ≤ 2*U*(K*N^(((e:ℝ)-f)/e)) := mul_le_mul_of_nonneg_left hBbound (by positivity)
      _ = _ := by ring
  have hY := scaledRootLower N (2*U*B) (2*U*K) (((e:ℝ)-f)/e) f hN
    (by positivity) (by positivity) hf hden
  have hExp : (1-((e:ℝ)-f)/e)/(f:ℝ)=(e:ℝ)⁻¹ := by
    field_simp [ne_of_gt heR,ne_of_gt hfR] <;> ring
  rw [hExp] at hY
  apply le_min
  · rw [←hX]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (rpow_nonneg hN.le _)
  · calc
      _ ≤ ((2*U*K)^((f:ℝ)⁻¹))⁻¹*N^((e:ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (rpow_nonneg hN.le _)
      _ ≤ _ := by simpa [div_eq_mul_inv,mul_comm] using hY

/-- The paper's explicit dependence on the prime, with the exact real power
in the uniform p≤N^θ regime. -/
theorem primeVaryingRoot (p d N : ℕ) (θ : ℝ) (hp:2≤p) (hd:2≤d) (hN:1≤N)
    (hpN:(p:ℝ)≤(N:ℝ)^θ) :
    (N:ℝ)^((1-((6*d-2:ℕ):ℝ)*θ)/((6*d-9:ℕ):ℝ))/
      (2^492*((d:ℝ)+1)^2)^(((6*d-9:ℕ):ℝ)⁻¹) ≤
      ((N:ℝ)/(coefficient p d:ℝ))^(((6*d-9:ℕ):ℝ)⁻¹) := by
  let e:=6*d-9
  let E:=6*d-2
  have he:0<e:=by dsimp[e]; omega
  have hp1:0<p-1:=by omega
  have hNpos:0<(N:ℝ):=by exact_mod_cast hN
  have hp0 : 0<p := by omega
  have hAN : 0<coefficient p d := by unfold coefficient; positivity
  have hA:0<(coefficient p d:ℝ):=by exact_mod_cast hAN
  have hC:0<2^492*((d:ℝ)+1)^2:=by positivity
  have hA1:(coefficient p d:ℝ)≤(2^492*((d:ℝ)+1)^2)*(p:ℝ)^E := by
    have hpow : ((p-1:ℕ):ℝ)^(6*d-4)≤(p:ℝ)^(6*d-4) := by
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      exact_mod_cast Nat.sub_le p 1
    unfold coefficient
    push_cast
    calc
      _ ≤ 2^492*(p:ℝ)^2*((d:ℝ)+1)^2*(p:ℝ)^(6*d-4) := by gcongr
      _ = _ := by dsimp[E]; rw [show 6*d-2=2+(6*d-4) by omega,pow_add]; ring
  have hPpow := pow_le_pow_left₀ (Nat.cast_nonneg p) hpN E
  have hA2 : (coefficient p d:ℝ)≤(2^492*((d:ℝ)+1)^2)*(N:ℝ)^((E:ℝ)*θ) := by
    refine hA1.trans (mul_le_mul_of_nonneg_left (hPpow.trans_eq ?_) (by positivity))
    rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg N)]
    congr 1
    ring
  exact scaledRootLower N _ _ _ e hNpos hA hC he hA2

/-- The exact choice p^floor(a log_p N) has the printed interval bounds. -/
theorem primePowerChoice (p N : ℕ) (a : ℝ) (hp:2≤p) (hN:1≤N) (ha:0≤a) :
    let m:=⌊a*logb (p:ℝ) (N:ℝ)⌋₊
    (N:ℝ)^a/(p:ℝ)<((p^m:ℕ):ℝ) ∧ ((p^m:ℕ):ℝ)≤(N:ℝ)^a := by
  intro m
  have hpR:1<(p:ℝ):=by exact_mod_cast (show 1<p by omega)
  have hNp:0<(N:ℝ):=by exact_mod_cast hN
  have hN1:1≤(N:ℝ):=by exact_mod_cast hN
  have hlog:0≤logb (p:ℝ) (N:ℝ):=logb_nonneg hpR hN1
  have hm1:(m:ℝ)≤a*logb (p:ℝ) (N:ℝ):=Nat.floor_le (mul_nonneg ha hlog)
  have hm2:a*logb (p:ℝ) (N:ℝ)<(m:ℝ)+1:=Nat.lt_floor_add_one _
  have heq:(p:ℝ)^(a*logb (p:ℝ) (N:ℝ))=(N:ℝ)^a:=by
    rw [mul_comm,Real.rpow_mul (by positivity),Real.rpow_logb (by linarith) (by linarith) hNp]
  constructor
  · have hh := Real.rpow_lt_rpow_of_exponent_lt hpR hm2
    rw [heq,Real.rpow_add (by positivity),Real.rpow_natCast,Real.rpow_one] at hh
    rw [Nat.cast_pow]
    exact (div_lt_iff₀ (by positivity)).2 hh
  · have hh:=Real.rpow_le_rpow_of_exponent_le hpR.le hm1
    rwa [Real.rpow_natCast,heq,←Nat.cast_pow] at hh

/-- The paper's onto superpolynomial criterion in its direct finite-form
constants, with B and p-adic surplus size allowed to depend on N. -/
theorem ontoSuperpolyArithmetic (C₁ C₂ e f : ℕ) (h₁:0<C₁) (h₂:0<C₂)
    (he:0<e) (hf:0<f) (B V:ℕ→ℕ) (C : ℝ) (hC:0<C)
    (hVpos : ∀ᶠ N:ℕ in atTop,0<V N)
    (hB : Tendsto (fun N:ℕ=>(B N:ℝ)*log (N:ℝ)^e/(N:ℝ)) atTop (𝓝 0))
    (hV : Tendsto (fun N:ℕ=>log (N:ℝ)^f/(V N:ℝ)) atTop (𝓝 0)) :
    ∃ N₀:ℕ,∀ N≥N₀,∀ S:ℕ,0<S→(S:ℝ)≤(N:ℝ)^C→
      C₁*B N*(6*(Nat.clog 2 S+1))^e≤N ∧
      C₂*(6*(Nat.clog 2 S+1))^f≤V N := by
  let K:=6*(C/log 2+2)
  have hk:0<K:=by dsimp[K]; have : 0<log 2:=log_pos (by norm_num); positivity
  have hL : Tendsto (fun N:ℕ=>log (N:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbLim : Tendsto (fun N:ℕ=>((C₁:ℝ)*K^e)*((B N:ℝ)*log (N:ℝ)^e/(N:ℝ))) atTop (𝓝 0) := by
    simpa using hB.const_mul ((C₁:ℝ)*K^e)
  have hvLim : Tendsto (fun N:ℕ=>((C₂:ℝ)*K^f)*(log (N:ℝ)^f/(V N:ℝ))) atTop (𝓝 0) := by
    simpa using hV.const_mul ((C₂:ℝ)*K^f)
  have h1 := hbLim.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
  have h2 := hvLim.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
  have h3 : ∀ᶠ N:ℕ in atTop,1≤log (N:ℝ) := (tendsto_atTop.1 hL) 1
  have h4 : ∀ᶠ N:ℕ in atTop,0<N:=eventually_gt_atTop 0
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (h1.and (h2.and (h3.and (h4.and hVpos))))
  refine ⟨N₀,?_⟩
  intro N hN S hS hs
  obtain ⟨hN1,hN2,hLog,hNp,hVp⟩:=hN₀ N hN
  let t : ℕ:=6*(Nat.clog 2 S+1)
  have ht:(t:ℝ)≤K*log (N:ℝ):=tUnderPolynomialCap N S hS hNp C hC hLog hs
  have hNpR:0<(N:ℝ):=by exact_mod_cast hNp
  have hVpR:0<(V N:ℝ):=by exact_mod_cast hVp
  have hPow1:=pow_le_pow_left₀ (Nat.cast_nonneg t) ht e
  have hPow2:=pow_le_pow_left₀ (Nat.cast_nonneg t) ht f
  rw [mul_pow] at hPow1 hPow2
  constructor
  · have hh : (C₁:ℝ)*(B N:ℝ)*(t:ℝ)^e≤(C₁:ℝ)*K^e*((B N:ℝ)*log (N:ℝ)^e) :=
      (mul_le_mul_of_nonneg_left hPow1 (by positivity)).trans_eq (by ring)
    have hR:(C₁:ℝ)*K^e*((B N:ℝ)*log (N:ℝ)^e)<N := by
      apply (div_lt_one hNpR).1
      have heq : ((C₁:ℝ)*K^e*((B N:ℝ)*log (N:ℝ)^e))/(N:ℝ) = ((C₁:ℝ)*K^e)*((B N:ℝ)*log (N:ℝ)^e/(N:ℝ)) := by ring
      rw [heq]
      exact hN1
    exact_mod_cast hh.trans hR.le
  · have hh : (C₂:ℝ)*(t:ℝ)^f≤(C₂:ℝ)*K^f*log (N:ℝ)^f :=
      (mul_le_mul_of_nonneg_left hPow2 (Nat.cast_nonneg C₂)).trans_eq (by ring)
    have hR:(C₂:ℝ)*K^f*log (N:ℝ)^f<V N := by
      apply (div_lt_one hVpR).1
      have heq : ((C₂:ℝ)*K^f*log (N:ℝ)^f)/(V N:ℝ) = ((C₂:ℝ)*K^f)*(log (N:ℝ)^f/(V N:ℝ)) := by ring
      rw [heq]
      exact hN2
    exact_mod_cast hh.trans hR.le

#print axioms scaledRootLower
#print axioms surplusExponentPersistent
#print axioms primeVaryingRoot
#print axioms primePowerChoice
#print axioms ontoSuperpolyArithmetic
/-- The second term in the surplus root estimate remains bounded when the
surplus above one is bounded below by a positive linear fraction of N. -/
theorem linearSurplusRootBound (N U B ell : ℝ) (f : ℕ)
    (hN:0<N) (hU:0<U) (hB:0<B) (hell:0<ell) (hf:0<f)
    (hlin:ell*N≤B) :
    (N/(2*U*B))^((f:ℝ)⁻¹) ≤ ((2*U*ell)⁻¹)^((f:ℝ)⁻¹) := by
  have hden : 0<2*U*B := by positivity
  have hden' : 0<2*U*ell := by positivity
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  rw [←one_div,div_le_div_iff₀ hden hden']
  nlinarith [mul_le_mul_of_nonneg_left hlin (show 0≤2*U by positivity)]

#print axioms linearSurplusRootBound

end FregePaperArithmetic

