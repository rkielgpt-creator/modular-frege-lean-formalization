module

public import TheoremP.Pigeonhole6d9
public import TheoremP.GradedExtensions
public import TheoremP.GradedCodes
public import TheoremP.GradedMain

@[expose] public section

/-!
# Verified principal bounds in the 23 December 2026 published proof

These declarations are deliberately kept separate from the Challenge and use
only the archived version-one development from DOI 10.5281/zenodo.25571704.
-/

namespace PublishedFrege
open ModFrege TheoremP TheoremP.Mobius.Stage
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2000000

abbrev A (p d : ℕ) : ℕ := 2^492 * p^2 * (d+1)^2 * (p-1)^(6*d-4)
abbrev U (p d : ℕ) : ℕ := 2^422 * p * (d+1) * (p-1)^(5*d-4)

theorem functionalLog {p d N : ℕ} [Fact p.Prime] (hd : 2 ≤ d)
    {F : CNF (Var N)} (hF : F ⊆ FPHP N)
    {l : ModTree.Script p (Var N)} (ref : ModTree.Refutes F l)
    (limit : ModTree.depth l ≤ d) :
    ((N : ℝ) / (A p d : ℝ))^(((6*d-9 : ℕ) : ℝ)⁻¹) / 6 - 2 <
      Real.logb 2 (ModTree.size l) :=
  fphp_log_6d9 hd hF ref limit

theorem functionalUniform (p d : ℕ) [Fact p.Prime] (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ F : CNF (Var N), F ⊆ FPHP N →
      ∀ l : ModTree.Script p (Var N), ModTree.Refutes F l → ModTree.depth l ≤ d →
        (2 : ℝ) ^ (c * (N : ℝ)^(((6*d-9 : ℕ) : ℝ)⁻¹)) < (ModTree.size l : ℝ) :=
  fphp_size_6d9 p d hd

private theorem U_eq (p d : ℕ) (hd : 2 ≤ d) :
    U p d = U9 p d (2^162) := by
  have h := (explicit_costs p d 1 hd).2
  simp only [one_pow, mul_one] at h
  rw [h, U, show 5*d-4 = 4+(5*d-8) by omega, pow_add]
  ac_rfl

theorem writtenSurplus {p d N B : ℕ} [Fact p.Prime] (hd : 2 ≤ d) (_hB : 1 ≤ B)
    {F : CNF (Fin (N+B) × Fin N)} (hF : F ⊆ FPHPT (Fin (N+B)) (Fin N))
    {l : ModTree.Script p (Fin (N+B) × Fin N)}
    (ref : ModTree.Refutes F l) (limit : ModTree.depth l ≤ d) :
    let t := 6*(Nat.clog 2 (ModTree.size l)+1)
    N < A p d * t^(6*d-9) + (B-1)*(U p d * t^(5*d-8)) := by
  intro t
  have h := causal_surplus (N:=N) (B:=B) hd (K:=2^162) le_rfl
    (Nat.pow_le_pow_right (by decide) (by decide)) hF ref limit
  change N < A9 p d (2^162)*t^(6*d-9) + (B-1)*(U9 p d (2^162)*t^(5*d-8)) at h
  rw [← writtenCoeff_eq p d hd, ← U_eq p d hd] at h
  exact h

theorem forestSurplus {p d N B : ℕ} [Fact p.Prime] (hd : 2 ≤ d) (_hB : 1 ≤ B)
    {F : CNF (Fin (N+B) × Fin N)} (hF : F ⊆ FPHPT (Fin (N+B)) (Fin N))
    {l : ModTree.Script p (Fin (N+B) × Fin N)}
    (ref : ModTree.Refutes F l) (limit : ModTree.depth l ≤ d) :
    let t := 6*(Nat.clog 2 (ModTree.forest l).card+1)
    N < A p d * t^(6*d-9) + (B-1)*(U p d * t^(5*d-8)) := by
  intro t
  have h := (causal_forest (N:=N) (B:=B) hd (K:=2^162) le_rfl
    (Nat.pow_le_pow_right (by decide) (by decide)) hF ref limit).2
  change N < A9 p d (2^162)*t^(6*d-9) + (B-1)*(U9 p d (2^162)*t^(5*d-8)) at h
  rw [← writtenCoeff_eq p d hd, ← U_eq p d hd] at h
  exact h

theorem functionalExplicit {p d N : ℕ} [Fact p.Prime] (hd : 2 ≤ d)
    (hN : A p d * 24^(6*d-9) ≤ N)
    {F : CNF (Var N)} (hF : F ⊆ FPHP N)
    {l : ModTree.Script p (Var N)} (ref : ModTree.Refutes F l)
    (limit : ModTree.depth l ≤ d) :
    (2 : ℝ) ^ ((12 * (A p d : ℝ)^(((6*d-9 : ℕ) : ℝ)⁻¹))⁻¹ *
        (N : ℝ)^(((6*d-9 : ℕ) : ℝ)⁻¹)) < (ModTree.size l : ℝ) := by
  have ha : 0 < A p d := by
    change 0 < writtenCoeff p d
    rw [writtenCoeff_eq p d hd]
    exact A9_pos p d (by positivity)
  have he : 0 < 6*d-9 := by omega
  exact written_size_conversion ha he hN (functionalLog hd hF ref limit)

abbrev paperR (p r : ℕ) : ℕ := 6*(r+1)*(p-1)
abbrev paperC (p d r : ℕ) : ℕ := 2^89*(d+1)^2*p^2*(paperR p r)^(6*d-4)
abbrev paperUnit (p d r : ℕ) : ℕ := 2^59*(d+1)*p*(paperR p r)^(5*d-4)

theorem directUnary {p d r N B : ℕ} [Fact p.Prime] (hd : 1 ≤ d) (_hB : 1 ≤ B)
    (hN : paperC p d r + (B-1)*paperUnit p d r ≤ N)
    {F : CNF (Fin (N+B) × Fin N)} (hF : F ⊆ FPHPT (Fin (N+B)) (Fin N))
    (l : ModTree.Script p (Fin (N+B) × Fin N)) (limit : ModTree.depth l ≤ d)
    (ref : ModTree.Refutes F l) : 2^r < ModTree.size l :=
  TheoremP.Graded.packed_surplus (p:=p) (r:=r) (N:=N) (B:=B) hd hN hF l limit ref

theorem directCodes {p d r N B : ℕ} [Fact p.Prime] (hd : 1 ≤ d) (_hB : 1 ≤ B)
    (hN : paperC p d r + (B-1)*paperUnit p d r ≤ N)
    {m : Fin (N+B) → ℕ} (c : ∀ i, Fin N ↪ (Fin (m i) → Fin 2))
    {F : CNF (TheoremP.Graded.CodeVar m)}
    (hF : F ⊆ TheoremP.Graded.codedPHP (m:=m) (H:=Fin N) c)
    (l : ModTree.Script p (TheoremP.Graded.CodeVar m)) (limit : ModTree.depth l ≤ d)
    (ref : ModTree.Refutes F l) : 2^r < ModTree.size l :=
  TheoremP.Graded.coded_of_subset (p:=p) (r:=r) (N:=N) (B:=B) (m:=m)
    hd hN c hF l limit ref

theorem directOnto {p d r N B : ℕ} [Fact p.Prime] (hd : 1 ≤ d) (_hB : 1 ≤ B)
    (hN : B*paperUnit p d r ≤ N)
    (hq : 2^30*(d+1)*(paperR p r)^d ≤ p^(padicValNat p B))
    {F : CNF (Fin (N+B) × Fin N)} (hF : F ⊆ ontoFPHP (Fin (N+B)) (Fin N))
    (l : ModTree.Script p (Fin (N+B) × Fin N)) (limit : ModTree.depth l ≤ d)
    (ref : ModTree.Refutes F l) : 2^r < ModTree.size l :=
  TheoremP.Graded.onto (p:=p) (r:=r) (N:=N) (B:=B) hd hN hq hF l limit ref

#print axioms functionalExplicit
#print axioms directUnary
#print axioms directCodes
#print axioms directOnto
#print axioms functionalLog
#print axioms functionalUniform
#print axioms writtenSurplus
#print axioms forestSurplus

end PublishedFrege
