module

public import FregeAppendixCActual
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
set_option maxHeartbeats 200000
set_option diagnostics true
variable {M n b w L k p : ℕ}

/-- The identical Appendix C statement with the two already proven-empty
policies written literally. This is an independent statement surface for
the comparator, not a different support family or different physical
restriction model. The equivalence to the actual policies holds on every
state of the construction. -/
theorem appendixCEmptyPolicies (a p : ℕ) :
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
          ((n:ℝ)/3)^k≤(((supportFamily n b (2*k) k D fam (fun _ _=>[]) (fun _=>[])).filter fun S=>S.card=k).card:ℝ) ∧
          1≤TheoremP.Graded.Tail.weightSum (supportFamily n b (2*k) k D fam
            (fun _ _=>[]) (fun _=>[])) := by
  obtain ⟨r₀,h⟩:=appendixC a p
  refine ⟨r₀,?_⟩
  intro r hr M n b D t k w hna hn hb hbn hnM hlam hD
  have ht : 0<t:=by dsimp [t]; positivity
  have hnpos : 0<n := by
    have hh:0<2^269*t^2:=by positivity
    exact hh.trans_le hn
  have hM:0<M:=hnpos.trans_le hnM
  obtain ⟨L,fam,hsize,hfam⟩:=h r hr M n b D hna hn hb hbn hnM hlam hD
  refine ⟨L,fam,hsize,?_⟩
  intro ρ τ
  obtain ⟨j,hj⟩:=hfam ρ τ
  refine ⟨j,?_⟩
  intro family hperm
  have hq : appendixQuery τ t=(fun _ _=>[]) := by
    funext st J
    exact appendixQueryAllNil τ t st J
  have hs : appendixSat τ k=(fun _=>[]) := by
    funext st
    exact appendixSatNil τ hM k st
  have hout := hj family hperm
  rw [hq,hs] at hout
  exact hout

#print axioms appendixCEmptyPolicies

end TheoremP.Mobius.Stage

