module
public import ModFrege.Arithmetic
public import ModFrege.Polynomial

@[expose] public section
noncomputable section
namespace ModFrege
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {σ : Type}

/-- Exact polynomial for the disjunction of two Boolean values. -/
def either (x y : Poly p σ) : Poly p σ := 1-(1-x)*(1-y)

/-- Exact polynomial for Boolean equivalence, by the two implications. -/
def equivVal (x y : Poly p σ) : Poly p σ :=
  either (1-x) y * either x (1-y)

lemma positive {t : ℕ} (ht : 1≤t) (p : ℕ) [Fact p.Prime] : 0<rate p t :=
  Nat.mul_pos (by omega) (primePred p)

end ModFrege
