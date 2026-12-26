module

public import FregeAppendixCCollectionCover
public import FregeAppendixCGoodList
public import FregeAppendixCForOrder
public import FregeAppendixCFormula
public import FregeAppendixCBudgets
public import FregeAppendixCCover

@[expose] public section

open Classical Finset Real
noncomputable section
namespace TheoremP.Mobius.Stage
open Matching Deferred FregeAppendixC TheoremP.Light ModTree
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 450000
set_option maxRecDepth 2000
variable {M n b w L k p : ℕ}

/-- Appendix C's full quantified cost obstruction, with a given polynomial
bound n≤t^a, the original physical formula collection, and the actual
capped support family. No proof method beyond this specified support family
is ruled out. -/
theorem appendixC (a p : ℕ) :
    ∃ r₀:ℕ, ∀ r≥r₀, ∀ M n b D : ℕ,
      let t:=6*(r+1)
      let k:=2^20*t
      let w:=t/100
      n≤t^a → 2^269*t^2≤n → 1≤b → b≤n → n≤M →
      (M:ℝ)/n≤(1/2^42:ℝ)*t → 2*k≤D →
      ∃ L:ℕ,∃ families:Fin (2^(t/20))→Fin L→OriginalTerm M b w,
        ModTree.size (List.ofFn fun j=>appendixTreeList p (families j))≤2^r ∧
        ∀ (ρ:FirstR M b) (τ:SecondR M n b), ∃ j:Fin (2^(t/20)),
          ∀ fam:List (Term (n+b) n), fam.Perm (appendixFamily ρ τ (families j)) →
          ((n:ℝ)/3)^k≤(((supportFamily n b (2*k) k D fam (appendixQuery τ t) (appendixSat τ k)).filter fun S=>S.card=k).card:ℝ) ∧
          1≤TheoremP.Graded.Tail.weightSum (supportFamily n b (2*k) k D fam
            (appendixQuery τ t) (appendixSat τ k)) := by
  obtain ⟨r₀,hcover⟩:=appendixCollectionCover a p
  refine ⟨max r₀ 2000,?_⟩
  intro r hr M n b D t k w hna hn hb hb' hnM hlam hD
  have hr₀:r₀≤r := (le_max_left _ _).trans hr
  have hr2000 : 2000≤r := (le_max_right _ _).trans hr
  have hrt : r≤t := (Nat.le_succ r).trans (show r+1≤t by
    dsimp [t]
    exact Nat.le_mul_of_pos_left _ (by decide))
  have ht : 2000≤t := hr2000.trans hrt
  have hnp : 0<n := by
    have hp:0<2^269*t^2:=by positivity
    omega
  have hMp:0<M := hnp.trans_le hnM
  have htM : t<M := by
    have h1:t<t^2:=by
      rw [pow_two]
      exact lt_mul_of_one_lt_right (by omega) (by omega)
    have h2:t^2≤2^269*t^2:=Nat.le_mul_of_pos_left _ (by positivity)
    exact h1.trans_le (h2.trans (hn.trans hnM))
  obtain ⟨L,fam,hSize,hfam⟩:=hcover r hr₀ M n b hMp hna hn hb hb' hnM hlam
  refine ⟨L,fam,hSize,?_⟩
  · intro ρ τ
    obtain ⟨j,hgoodj⟩:=hfam (appendixPairOf ρ τ)
    refine ⟨j,?_⟩
    intro family hperm
    have hw:100*w<M := by dsimp [w]; omega
    have hk:0<k := by dsimp[k]; positivity
    have hN:15*k+10≤n := by
      have ht1 : 1≤t := by omega
      have h1 : 15*(2^20*t)+10≤(15*2^20+10)*t := by
        have h10 : 10≤10*t := by simpa using Nat.mul_le_mul_left 10 ht1
        calc
          _ ≤ 15*(2^20*t)+10*t := Nat.add_le_add_left h10 _
          _ = _ := by ring
      have h2 : (15*2^20+10:ℕ)≤2^269 := by norm_num
      have h3 : t≤t^2 := by
        rw [pow_two]
        exact Nat.le_mul_of_pos_left _ (by omega)
      dsimp [k]
      exact h1.trans ((Nat.mul_le_mul_right _ h2).trans ((Nat.mul_le_mul_left _ h3).trans hn))
    have hs := appendixFamilyBoundForOrder ρ τ hMp hnM hw hk hN D t hD (fam j) hgoodj family hperm
    exact ⟨hs,appendixWeightAtLeastOne hnp family _ _ hs⟩

#print axioms appendixC


end TheoremP.Mobius.Stage
