module

public import FregeAppendixCGoodListCore
public import FregeAppendixCListShapeBudget
public import FregeAppendixCTermProb
public import FregeAppendixCShapeProb
public import FregeAppendixCCondition
public import FregeAppendixCConstants

@[expose] public section

open Classical Finset Real
noncomputable section
namespace FregeAppendixC
open TheoremP.Light
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 400000

/-- The one-restriction random-list success event with a genuine finite sample
space. The restrictions enter only through the fixed rows, partners, and
first/final retained-column sets. -/
theorem goodListProbability {R C : Type} [Fintype R] [Fintype C] [Nonempty C]
    (M n b t : ℕ) (ht:2000≤t) (hn:2^269*t^2≤n) (hb:1≤b ∧ b≤n)
    (hnM:n≤M) (hlam:(M:ℝ)/n≤(1/2^42:ℝ)*t)
    (hR:Fintype.card R=2*M+b) (hC:Fintype.card C=2*M)
    (F:Finset R) (f:R→C) (hF:F.card=2*M-n)
    (D1 D2 : Finset C) (hD1:D1.card=M) (hD2:D2.card=n) :
    let w:=t/100
    let k:=2^20*t
    let lam:ℝ:=(M:ℝ)/n
    let p:=pZero (2*M+b) (2*M-n) w
    let L:=⌈(2^34:ℝ)*lam/p⌉₊
    exp (-(2^35:ℝ)*lam-2)/3 ≤
      prob (univ : Finset (Fin L→RandomTerm R C w M)) (goodList F f D1 D2 k) := by
  intro w k lam p L
  let U:=n+b
  let q:=pOne (2*M+b) (2*M-n) U w
  let X:=RandomTerm R C w M
  let G (x:X):Prop:=¬typeZero F f x
  let X₀:Type:={x:X//G x}
  have hnp : 0<n := by
    have : 0<2^269*t^2 := by positivity
    omega
  have hMp : 0<M := hnp.trans_le hnM
  have hw : 0<w := by dsimp [w]; omega
  have hwR : w≤Fintype.card R := by
    rw [hR]
    have htN : t≤n := by
      have h1:t≤t^2:=by nlinarith
      have h2:t^2≤2^269*t^2:=by exact Nat.le_mul_of_pos_left _ (by positivity)
      omega
    dsimp [w]
    omega
  have hH : 0<Fintype.card (Half C M) := by
    unfold Half
    rw [sizedCard,hC]
    exact Nat.choose_pos (by omega)
  have hX : 0<Fintype.card X := by
    dsimp [X]
    rw [randomTermCard]
    exact Nat.mul_pos (Nat.choose_pos hwR) (pow_pos hH _)
  let _ : Nonempty X := Fintype.card_pos_iff.mp hX
  obtain ⟨hp,hp8,hpHalf,hqlo,hqhi,hμlo,hμhi,hnozero⟩ := paperTrialBounds M n b t ht hn hb hnM hlam
  change 0<p at hp
  change (1/8:ℝ)^w≤p at hp8
  change p≤1/2 at hpHalf
  change p*(w:ℝ)/lam≤q at hqlo
  change q≤8*p*(w:ℝ)/lam at hqhi
  change (100*k:ℕ)≤L*q/(1-p) at hμlo
  change L*q/(1-p)≤(2^40:ℝ)*t at hμhi
  change exp (-(2^35:ℝ)*lam-2)≤(1-p)^L at hnozero
  have hlamp : 0<lam := by dsimp [lam]; positivity
  have hLhi : (L:ℝ)≤(2^34:ℝ)*lam/p+1 :=
    (Nat.ceil_lt_add_one (by positivity : 0≤(2^34:ℝ)*lam/p)).le
  have hPZero : prob (univ : Finset X) (typeZero F f)=p := by
    simpa [X,p,hR,hF] using typeZeroProbability hMp hC hwR F f
  have hOne : prob (univ : Finset X) (typeOne F f)=q := by
    have he : Fintype.card R-F.card=U := by rw [hR,hF]; dsimp[U]; omega
    have hh := typeOneProbability hMp hC hw hwR F f
    rw [he,hR,hF] at hh
    exact hh
  let V := (Fᶜ : Finset R)
  have hV : V.card=U := by dsimp [V,U]; rw [card_compl,hR,hF]; omega
  have hVp : 0<U := by dsimp [U]; omega
  have hVnon : V.Nonempty := card_pos.mp (hV.symm ▸ hVp)
  have hAt : ∀ r∉F,prob (univ:Finset X) (typeOneAt F f r)=q/(V.card:ℝ) := by
    intro r hr
    rw [typeOneAtProbability hMp hC hw hwR F f r hr,hV,hR,hF]
    dsimp [q]
    unfold pOne
    have hU:0<(U:ℝ):=by exact_mod_cast hVp
    have hcancel (a b c:ℝ) : (U:ℝ)*a/b/c/U=a/b/c := by
      calc
        _ = (a/b/c)*(U:ℝ)/U := by ring
        _ = _ := mul_div_cancel_right₀ _ (ne_of_gt hU)
    exact (hcancel _ _ _).symm
  let q₀ := q/(1-p)
  have hμ : (L:ℝ)*q₀≤(2^40:ℝ)*t := by simpa [q₀,mul_div_assoc] using hμhi
  have hq₀ : 0≤q₀ := by
    unfold q₀
    rw [←hOne]
    exact div_nonneg (prob_nonneg _ _) (by linarith only [hpHalf])
  have hμ₀ : 0≤(L:ℝ)*q₀ := mul_nonneg (Nat.cast_nonneg L) hq₀
  have hnR : (2^269:ℝ)*(t:ℝ)^2≤n := by exact_mod_cast hn
  have hU : (n:ℝ)≤U := by exact_mod_cast (show n≤U by dsimp [U]; omega)
  have hUpos : 0<(U:ℝ) := by exact_mod_cast hVp
  have hCb : ((L:ℝ)*q₀)^2/U≤1/100 := by
    apply (div_le_iff₀ hUpos).2
    have hpow := pow_le_pow_left₀ hμ₀ hμ 2
    have hconst : (100:ℝ)*(2^40)^2≤2^269 := by norm_num
    have hlarge : (100:ℝ)*((2^40:ℝ)*t)^2≤U := by
      calc
        _ = (100*(2^40:ℝ)^2)*(t:ℝ)^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hconst (sq_nonneg _)
        _ ≤ _ := hnR.trans hU
    have hh := mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ)≤100)
    linarith only [hh,hlarge]
  have hμlow : (100*k:ℕ)≤(L:ℝ)*q₀ := by simpa [q₀,mul_div_assoc] using hμlo
  have hk : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by dsimp [k]; omega)
  have hKb : exp ((k:ℝ)-(L:ℝ)*q₀/2)≤1/100 :=
    (exp_le_exp.mpr (by push_cast at hμlow; linarith only [hμlow,hk])).trans expNegSevenSmall
  let ShapeFail (a:Fin L→X):Prop:=∃i,shapeBad D1 D2 (a i)
  have hShape : prob (univ : Finset (Fin L→X)) ShapeFail≤2*(L:ℝ)*w*exp (-(n:ℝ)/2^15) :=
    listShapeProbability w M n L hMp hnM hwR hC D1 D2 hD1 hD2
  have hwle : w≤t := by dsimp [w]; omega
  have hShapeSmall := hShape.trans (listShapeBudget n t M w L lam p ht hn hwle hlam hlamp hp hp8 hLhi)
  apply goodListFromTrials F f D1 D2 p q (exp (-(2^35:ℝ)*lam-2)) hpHalf (exp_pos _).le hVnon hPZero hOne hAt hnozero
  · change ((L:ℝ)*q₀)^2/(V.card:ℝ)≤1/100
    rw [hV]
    exact hCb
  · exact hKb
  · exact hShapeSmall

#print axioms goodListProbability
end FregeAppendixC
