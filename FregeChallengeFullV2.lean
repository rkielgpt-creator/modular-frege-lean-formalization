module

public import FregeChallengeAppendixC
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

/-! Independent full paper statement surface, extending the original
eight statements with the separately proved deductions. -/

open Classical Finset
noncomputable section
namespace PublishedFrege
open ModFrege TheoremP
set_option autoImplicit false
set_option exponentiation.threshold 1024
abbrev codeCoeff (p d : ℕ) : ℕ := 2^89*(d+1)^2*p^2*(p-1)^(6*d-4)

abbrev ontoExampleB (p d N : ℕ) : ℕ :=
  p^⌊((d:ℝ)/((6*d-4:ℕ):ℝ))*Real.logb (p:ℝ) (N:ℝ)⌋₊

theorem codesLog {p d N : ℕ} [Fact p.Prime] (hd : 1≤d)
    {m : Fin (N+1) → ℕ} (c : ∀ i, Fin N ↪ (Fin (m i)→Fin 2))
    {F : CNF (TheoremP.Graded.CodeVar m)}
    (hF : F ⊆ TheoremP.Graded.codedPHP (m:=m) (H:=Fin N) c)
    (l : ModTree.Script p (TheoremP.Graded.CodeVar m)) (limit : ModTree.depth l≤d)
    (ref : ModTree.Refutes F l) :
    ((N:ℝ)/(codeCoeff p d:ℝ))^(((6*d-4:ℕ):ℝ)⁻¹)/6-2 < Real.logb 2 (ModTree.size l) := by
  sorry

theorem codesUniform (p d : ℕ) [Fact p.Prime] (hd : 1≤d) :
    ∃ c₀ : ℝ, 0<c₀ ∧ ∃ N₀ : ℕ, ∀ N≥N₀,
      ∀ (m : Fin (N+1)→ℕ) (c : ∀ i, Fin N ↪ (Fin (m i)→Fin 2))
        (F : CNF (TheoremP.Graded.CodeVar m)),
        F ⊆ TheoremP.Graded.codedPHP (m:=m) (H:=Fin N) c →
        ∀ l : ModTree.Script p (TheoremP.Graded.CodeVar m), ModTree.Refutes F l →
          ModTree.depth l≤d →
          (2:ℝ)^(c₀*(N:ℝ)^(((6*d-4:ℕ):ℝ)⁻¹))<(ModTree.size l:ℝ) := by
  sorry

theorem surplusLogMin {p d N B : ℕ} [Fact p.Prime] (hd:2≤d) (hB:2≤B)
    {F:CNF (Fin (N+B)×Fin N)} (hF:F⊆FPHPT (Fin (N+B)) (Fin N))
    {l:ModTree.Script p (Fin (N+B)×Fin N)} (ref:ModTree.Refutes F l)
    (limit:ModTree.depth l≤d) :
    min (((N:ℝ)/(2*(A p d:ℝ)))^(((6*d-9:ℕ):ℝ)⁻¹))
      (((N:ℝ)/(2*(U p d:ℝ)*((B-1:ℕ):ℝ)))^(((5*d-8:ℕ):ℝ)⁻¹))/6-2 <
      Real.logb 2 (ModTree.size l) := by
  sorry

theorem surplusPersistent {p d N B : ℕ} [Fact p.Prime] (hd:2≤d) (hB:2≤B) (hN:1≤N)
    (K:ℝ) (hK:0<K) (hSurplus:((B-1:ℕ):ℝ)≤(K*(N:ℝ)^(((d-1:ℕ):ℝ)/((6*d-9:ℕ):ℝ))))
    {F:CNF (Fin (N+B)×Fin N)} (hF:F⊆FPHPT (Fin (N+B)) (Fin N))
    {l:ModTree.Script p (Fin (N+B)×Fin N)} (ref:ModTree.Refutes F l)
    (limit:ModTree.depth l≤d) :
    (min ((2*(A p d:ℝ))^(((6*d-9:ℕ):ℝ)⁻¹))⁻¹
        ((2*(U p d:ℝ)*K)^(((5*d-8:ℕ):ℝ)⁻¹))⁻¹) *
      (N:ℝ)^(((6*d-9:ℕ):ℝ)⁻¹)/6-2 < Real.logb 2 (ModTree.size l) := by
  sorry

theorem surplusSuperpolynomial (p d:ℕ) [Fact p.Prime] (hd:2≤d)
    (B:ℕ→ℕ) (hBp:∀N,1≤B N)
    (hB:Filter.Tendsto (fun N:ℕ=>(B N:ℝ)*Real.log (N:ℝ)^(5*d-8)/(N:ℝ))
      Filter.atTop (nhds 0)) (C:ℝ) (hC:0<C) :
    ∃ N₀:ℕ,∀ N≥N₀,∀ (F:CNF (Fin (N+B N)×Fin N)),
      F⊆FPHPT (Fin (N+B N)) (Fin N) →
      ∀ l:ModTree.Script p (Fin (N+B N)×Fin N),ModTree.Refutes F l →
      ModTree.depth l≤d → (N:ℝ)^C<(ModTree.size l:ℝ) := by
  sorry

theorem varyingPrimeLog {p d N:ℕ} [Fact p.Prime] (hd:2≤d) (hN:1≤N)
    (θ:ℝ) (hpN:(p:ℝ)≤(N:ℝ)^θ)
    {F:CNF (Var N)} (hF:F⊆FPHP N) {l:ModTree.Script p (Var N)}
    (ref:ModTree.Refutes F l) (limit:ModTree.depth l≤d) :
    (N:ℝ)^((1-((6*d-2:ℕ):ℝ)*θ)/((6*d-9:ℕ):ℝ))/
      (2^492*((d:ℝ)+1)^2)^(((6*d-9:ℕ):ℝ)⁻¹)/6-2 <
      Real.logb 2 (ModTree.size l) := by
  sorry

theorem ontoSuperpolynomial (p d:ℕ) [Fact p.Prime] (hd:1≤d)
    (B:ℕ→ℕ) (hBpos:∀N,1≤B N)
    (hB:Filter.Tendsto (fun N:ℕ=>(B N:ℝ)*Real.log (N:ℝ)^(5*d-4)/(N:ℝ))
      Filter.atTop (nhds 0))
    (hV:Filter.Tendsto (fun N:ℕ=>Real.log (N:ℝ)^d/((p^(padicValNat p (B N)):ℕ):ℝ))
      Filter.atTop (nhds 0)) (C:ℝ) (hC:0<C) :
    ∃ N₀:ℕ,∀ N≥N₀,∀ (F:CNF (Fin (N+B N)×Fin N)), F⊆ontoFPHP (Fin (N+B N)) (Fin N) →
      ∀ l:ModTree.Script p (Fin (N+B N)×Fin N),ModTree.Refutes F l →
      ModTree.depth l≤d → (N:ℝ)^C<(ModTree.size l:ℝ) := by
  sorry

theorem ontoPowerExample {p d N:ℕ} [Fact p.Prime] (hd:1≤d) (hN:1≤N)
    {F:CNF (Fin (N+ontoExampleB p d N)×Fin N)}
    (hF:F⊆ontoFPHP (Fin (N+ontoExampleB p d N)) (Fin N))
    (l:ModTree.Script p (Fin (N+ontoExampleB p d N)×Fin N)) (limit:ModTree.depth l≤d)
    (ref:ModTree.Refutes F l) :
    min ((2^59*((d:ℝ)+1)*p)^(((5*d-4:ℕ):ℝ)⁻¹))⁻¹
        ((2^30*((d:ℝ)+1)*p)^((d:ℝ)⁻¹))⁻¹ *
      (N:ℝ)^(((6*d-4:ℕ):ℝ)⁻¹)/(6*((p:ℝ)-1))-2 <
      Real.logb 2 (ModTree.size l) := by
  sorry

end PublishedFrege

namespace FregePaperArithmetic
theorem linearSurplusRootBound (N U B ell : ℝ) (f : ℕ)
    (hN:0<N) (hU:0<U) (hB:0<B) (hell:0<ell) (hf:0<f)
    (hlin:ell*N≤B) :
    (N/(2*U*B))^((f:ℝ)⁻¹) ≤ ((2*U*ell)⁻¹)^((f:ℝ)⁻¹) := by
  sorry

end FregePaperArithmetic

