module

public import FregeAppendixCGeoLink
public import FregeAppendixCPolicy

@[expose] public section

open Classical Finset Real
noncomputable section
namespace TheoremP.Mobius.Stage
open Matching Deferred FregeAppendixC TheoremP.Light ModTree
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 400000
variable {M n b w L k p : ℕ}

theorem appendixFamilyBoundForOrder (ρ:FirstR M b) (τ:SecondR M n b)
    (hM:0<M) (hnM:n≤M) (hw:100*w<M) (hk:0<k) (hN:15*k+10≤n) (D t:ℕ) (hD:2*k≤D)
    (a:Fin L→OriginalTerm M b w)
    (hgood:goodList (appendixPairOf ρ τ).rows ((appendixPairOf ρ τ).partner hM)
      (appendixPairOf ρ τ).colsFirst (appendixPairOf ρ τ).colsFinal k a)
    (fam:List (Term (n+b) n)) (hperm:fam.Perm (appendixFamily ρ τ a)) :
    ((n:ℝ)/3)^k≤(((supportFamily n b (2*k) k D fam (appendixQuery τ t) (appendixSat τ k)).filter fun S=>S.card=k).card:ℝ) := by
  have hsh : ∀ j,appendixShapeFirst ρ (a j) := by
    intro j i hi
    have hh := (not_exists.mp (hgood.2.2.2 j)) i
    have h := (not_or.mp (not_and.mp hh hi)).1
    apply Nat.le_of_not_gt
    simpa only [pairOfFirstColumns] using h
  have hterms0:=appendixAllTerms ρ τ a hM hw hgood.1 hsh
  have hterms : ∀ J∈fam,J.H.Nonempty∧J.C=∅ := fun J hJ=>hterms0 J (hperm.mem_iff.mp hJ)
  obtain ⟨row,A,hA,hsel⟩:=appendixSelectedRows ρ τ a hM hnM hw hgood
  have htype : ∀i,∃J∈fam,J.H={.inl (row i)}∧∀c∈A i,(row i,c)∈J.A (.inl (row i)) := by
    intro i
    obtain ⟨J,hJ,hH,hA'⟩:=hsel i
    exact ⟨J,hperm.mem_iff.mpr hJ,hH,hA'⟩
  exact appendixSupportCount hk hD hN fam _ _
    (fun st J hJ=>appendixQueryNil τ t st J (hterms J hJ).2)
    (fun st _=>appendixSatNil τ hM k st) hterms row A hA htype

theorem appendixWeightAtLeastOne {n b k D : ℕ} (hn:0<n)
    (fam:List (Term (n+b) n)) (query:State (n+b) n→Term (n+b) n→List (Vtx (n+b) n))
    (sat:State (n+b) n→List (Vtx (n+b) n))
    (h:((n:ℝ)/3)^k≤(((supportFamily n b (2*k) k D fam query sat).filter fun S=>S.card=k).card:ℝ)) :
    1≤TheoremP.Graded.Tail.weightSum (supportFamily n b (2*k) k D fam query sat) := by
  let F:=supportFamily n b (2*k) k D fam query sat
  let H:=F.filter fun S=>S.card=k
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have hp:0≤(3/(n:ℝ))^k:=by positivity
  have hProd : ((n:ℝ)/3)*(3/(n:ℝ))=1 := by field_simp [ne_of_gt hnR]
  calc
    _ = ((n:ℝ)/3)^k*(3/(n:ℝ))^k := by rw [←mul_pow,hProd,one_pow]
    _ ≤ (H.card:ℝ)*(3/(n:ℝ))^k := mul_le_mul_of_nonneg_right h hp
    _ = ∑ _S∈H,(3/(n:ℝ))^k := by simp
    _ = ∑ S∈H,(3/(n:ℝ))^S.card :=
      sum_congr rfl (fun S hS=>by rw [(mem_filter.mp hS).2])
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)


#print axioms appendixFamilyBoundForOrder
#print axioms appendixWeightAtLeastOne
end TheoremP.Mobius.Stage
