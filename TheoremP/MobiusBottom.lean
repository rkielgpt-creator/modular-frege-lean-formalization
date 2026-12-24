module

public import TheoremP.MobiusLiteral
public import TheoremP.LocalJoin

@[expose] public section
/-! Bundling the bottom gate into the actual local simulation interface. -/
noncomputable section
namespace TheoremP.Mobius
open Finset MvPolynomial Matching Classical ModFrege Graded Graded.LocalGate
variable {m n p k s Δ : ℕ} [Fact p.Prime] {σ ι : Type}
  {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ}
  {v : Alg (ZMod p) m n} {z : Poly p σ} {f : Fn p m n}
  {H : Finset (Vtx m n)} {J : Finset (E m n)}
  {I : Finset ι} {T : ι → Finset (E m n)} {u : ι → Poly p σ}

/-- The least implication, starting at an arbitrary level. -/
theorem Board.bottom_least (B : Board S x) (hv : v ∈ S.A 0)
    (hf : Models f H J) (hh : H.card < k)
    (hl : ∀ i ∈ I, Literal S x (u i) (T i)) (hj : J ⊆ I.biUnion T)
    (hd : z.totalDegree ≤ s) (hz : ∀ i ∈ I, ZeroAt S v s (z * u i)) :
    ZeroAt S v (s + mu p (k-1)) (z * bottom x k f) := by
  apply B.least_edges hv hf hh hd
  intro e he
  obtain ⟨i,hi,he'⟩ := mem_biUnion.mp (hj he)
  exact (hl i hi).lower B.edge he' (hz i hi)

/-- Uniformly valid for every budget at least μ. In particular this supplies
the 2μ budget of LocalGate.depth_two with its 4μ upper equation. -/
theorem Board.bottom_join (B : Board S x) (hv : v ∈ S.A 0)
    (hf : Models f H J) (hh : H.card < k)
    (hl : ∀ i ∈ I, Literal S x (u i) (T i)) (hj : J = I.biUnion T)
    (ht : Tails S x v k (mu p k) f) (hΔ : mu p k ≤ Δ) :
    JoinLaw S Δ I u (bottom x k f) v := by
  have hk : 1 ≤ k := by omega
  constructor
  · intro i hi
    have hT : T i ⊆ J := fun _ he => hj.symm ▸ mem_biUnion.mpr ⟨i, hi, he⟩
    exact ((hl i hi).upper B hv hk hf ht hT).up (by omega)
  · intro s z hd hz
    have := sharp_succ p hk
    exact (B.bottom_least hv hf hh hl hj.le hd hz).up (by omega)

theorem Board.bottom_4mu (B : Board S x) (hv : v ∈ S.A 0)
    (hf : Models f H J) (hh : H.card < k)
    (hl : ∀ i ∈ I, Literal S x (u i) (T i)) (hj : J = I.biUnion T)
    (ht : Tails S x v k (2 * mu p k) f) :
    (bottom x k f).totalDegree ≤ mu p k ∧ Boolean (bottom x k f) ∧
      JoinLaw S (2 * mu p k) I u (bottom x k f) v := by
  have := sharp_succ p (show 1 ≤ k by omega)
  exact ⟨(bottom_degree _ _ _).trans (by omega), bottom_boolean _ _ _,
    B.bottom_join hv hf hh hl hj (ht.shrink (by omega)) (by omega)⟩

/-- A fixed true child, checked at the operator level, makes the gate true.
This works for any graded system, regardless of the values of the other children. -/
theorem fixed_true_join {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    {S : System p σ V} {v : V} {i : ι} (hi : i ∈ I) (ht : S.ev (u i) = 1) :
    JoinLaw S Δ I u 1 v := by
  constructor
  · intro j hj
    simp [ZeroAt]
  · intro r z _ h
    have hi' := (h i hi).up (show r ≤ r+Δ by omega)
    rw [ZeroAt,map_mul,ht,mul_one] at hi'
    rw [mul_one]
    exact hi'

end TheoremP.Mobius
