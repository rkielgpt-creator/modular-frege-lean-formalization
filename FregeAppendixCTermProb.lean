module

public import FregeAppendixCTermCounts
public import FregeAppendixCConstants
public import TheoremP.LightProb
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section

open Classical Finset
noncomputable section
namespace FregeAppendixC
open TheoremP.Light
set_option autoImplicit false
set_option maxHeartbeats 900000

def typeOne {R C : Type} [DecidableEq R] {w M : ℕ} (F : Finset R) (f : R→C)
    (T : RandomTerm R C w M) : Prop :=
  ∃ r∉F, typeOneAt F f r T

theorem typeOneAtUnique {R C : Type} [DecidableEq R] {w M : ℕ}
    {F : Finset R} {f : R→C} {T : RandomTerm R C w M} {r s:R}
    (h : typeOneAt F f r T) (h' : typeOneAt F f s T) : r=s := by
  have hh := h.1.symm.trans h'.1
  simpa using hh

theorem typeZeroNoOne {R C : Type} [DecidableEq R] {w M : ℕ}
    {F:Finset R} {f:R→C} {T:RandomTerm R C w M}
    (h:typeZero F f T) : ¬typeOne F f T := by
  intro h'
  obtain ⟨r,hr,he⟩:=h'
  have hd : T.1.1\F=∅ := sdiff_eq_empty_iff_subset.mpr h.1
  have hbad := he.1
  rw [hd] at hbad
  simp at hbad

theorem typeZeroProbability {R C : Type} [Fintype R] [Fintype C] [Nonempty C]
    {w M : ℕ} (hM:0<M) (hcard:Fintype.card C=2*M) (hw:w≤Fintype.card R)
    (F:Finset R) (f:R→C) :
    prob (univ : Finset (RandomTerm R C w M)) (typeZero F f) =
      pZero (Fintype.card R) F.card w := by
  let H := Fintype.card (Half C M)
  let g := ((univ : Finset (Half C M)).filter (contains (Classical.choice (inferInstance:Nonempty C)))).card
  have hg : 2*g=H := halfContainsCard M hcard _
  have hp : 0<H := by
    dsimp [H,Half]
    rw [sizedCard,hcard]
    exact Nat.choose_pos (by omega)
  have hpR : 0<(H:ℝ) := by exact_mod_cast hp
  have hR : 0<((Fintype.card R).choose w:ℝ) := by exact_mod_cast Nat.choose_pos hw
  have hgR : (g:ℝ)=(H:ℝ)/2 := by
    have hh : (2:ℝ)*(g:ℝ)=(H:ℝ) := by exact_mod_cast hg
    linarith
  rw [prob_count,card_univ,randomTermCard,typeZeroCount hcard F f g hg]
  simp only [Nat.cast_mul,Nat.cast_pow]
  change (F.card.choose w:ℝ)*(g:ℝ)^w*(H:ℝ)^(Fintype.card R-w)/
    (((Fintype.card R).choose w:ℝ)*(H:ℝ)^(Fintype.card R)) = _
  rw [hgR,div_pow,show (H:ℝ)^(Fintype.card R) = (H:ℝ)^w*(H:ℝ)^(Fintype.card R-w) by
    rw [←pow_add,Nat.add_sub_of_le hw]]
  unfold pZero
  field_simp [ne_of_gt hpR,ne_of_gt hR] <;> ring

theorem typeOneAtProbability {R C : Type} [Fintype R] [Fintype C] [Nonempty C]
    {w M : ℕ} (hM:0<M) (hcard:Fintype.card C=2*M) (hw:0<w) (hwR:w≤Fintype.card R)
    (F:Finset R) (f:R→C) (r:R) (hr:r∉F) :
    prob (univ : Finset (RandomTerm R C w M)) (typeOneAt F f r) =
      (F.card.choose (w-1):ℝ)/((Fintype.card R).choose w:ℝ)/2^(w-1) := by
  let H := Fintype.card (Half C M)
  let g := ((univ : Finset (Half C M)).filter (contains (Classical.choice (inferInstance:Nonempty C)))).card
  have hg : 2*g=H := halfContainsCard M hcard _
  have hp : 0<H := by
    dsimp [H,Half]
    rw [sizedCard,hcard]
    exact Nat.choose_pos (by omega)
  have hpR : 0<(H:ℝ) := by exact_mod_cast hp
  have hR : 0<((Fintype.card R).choose w:ℝ) := by exact_mod_cast Nat.choose_pos hwR
  have hgR : (g:ℝ)=(H:ℝ)/2 := by
    have hh : (2:ℝ)*(g:ℝ)=(H:ℝ) := by exact_mod_cast hg
    linarith
  rw [prob_count,card_univ,randomTermCard,typeOneAtCount hcard F f r hw hr g hg]
  simp only [Nat.cast_mul,Nat.cast_pow]
  change (F.card.choose (w-1):ℝ)*(g:ℝ)^(w-1)*(H:ℝ)^(Fintype.card R-(w-1))/
    (((Fintype.card R).choose w:ℝ)*(H:ℝ)^(Fintype.card R)) = _
  rw [hgR,div_pow,show (H:ℝ)^(Fintype.card R) = (H:ℝ)^(w-1)*(H:ℝ)^(Fintype.card R-(w-1)) by
    rw [←pow_add,Nat.add_sub_of_le (by omega : w-1≤Fintype.card R)]]
  field_simp [ne_of_gt hpR,ne_of_gt hR] <;> ring

theorem typeOneProbability {R C : Type} [Fintype R] [Fintype C] [Nonempty C]
    {w M : ℕ} (hM:0<M) (hcard:Fintype.card C=2*M) (hw:0<w) (hwR:w≤Fintype.card R)
    (F:Finset R) (f:R→C) :
    prob (univ : Finset (RandomTerm R C w M)) (typeOne F f) =
      pOne (Fintype.card R) F.card (Fintype.card R-F.card) w := by
  let B (r:R) := (univ : Finset (RandomTerm R C w M)).filter (typeOneAt F f r)
  have hB : ((univ : Finset (RandomTerm R C w M)).filter (typeOne F f)) = Fᶜ.biUnion B := by
    ext T
    simp [typeOne,B]
  have hdis : ((Fᶜ : Finset R) : Set R).PairwiseDisjoint B := by
    intro i hi j hj hij
    change Disjoint (B i) (B j)
    rw [disjoint_left]
    intro T hT hT'
    exact hij (typeOneAtUnique (mem_filter.mp hT).2 (mem_filter.mp hT').2)
  rw [prob_count,hB,card_biUnion hdis]
  simp only [Nat.cast_sum]
  rw [div_eq_mul_inv,sum_mul]
  simp only [←div_eq_mul_inv]
  change ∑ r∈(Fᶜ : Finset R), prob (univ : Finset (RandomTerm R C w M)) (typeOneAt F f r) = _
  calc
    _ = ∑ _r∈(Fᶜ : Finset R), (F.card.choose (w-1):ℝ)/((Fintype.card R).choose w:ℝ)/2^(w-1) := by
      apply sum_congr rfl
      intro r hr
      exact typeOneAtProbability hM hcard hw hwR F f r (mem_compl.mp hr)
    _ = _ := by simp [card_compl,pOne]; ring

#print axioms typeZeroProbability
#print axioms typeOneAtProbability
#print axioms typeOneProbability
end FregeAppendixC

