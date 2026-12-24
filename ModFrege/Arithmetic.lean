module
public import ModFrege.Syntax
public import Mathlib.Tactic

@[expose] public section
namespace ModFrege

/-- Multiplicative degree cost of t independent linear probes. -/
def rate (p t : ℕ) : ℕ := t * (p - 1)

def budget (p t d : ℕ) : ℕ := (rate p t)^d

def under (p t d : ℕ) : ℕ :=
  if d=0 then 0 else budget p t (d-1)

lemma primePred (p : ℕ) [Fact p.Prime] : 1 ≤ p-1 :=
  Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt

lemma budget_one {t : ℕ} (ht : 1 ≤ t) (p : ℕ) [Fact p.Prime] (d : ℕ) :
    1 ≤ budget p t d := by
  exact Nat.pow_pos (Nat.mul_pos (by omega) (primePred p))

lemma budget_mono {t d e : ℕ} (ht : 1 ≤ t) (p : ℕ) [Fact p.Prime] (h : d ≤ e) :
    budget p t d ≤ budget p t e := by
  exact Nat.pow_le_pow_right (Nat.mul_pos (by omega) (primePred p)) h

lemma budget_under {t d e : ℕ} (ht : 1 ≤ t) (p : ℕ) [Fact p.Prime] (h : d < e) :
    budget p t d ≤ under p t e := by
  rw [under, if_neg (by omega : e ≠ 0)]
  exact budget_mono ht p (by omega)

lemma grow (p t d : ℕ) : rate p t * under p t d ≤ budget p t d := by
  cases d with
  | zero => simp [under, budget]
  | succ k => simp [under, budget, pow_succ, Nat.mul_comm]

lemma Net.or_cost {p ℓ : ℕ} {σ ι : Type} (G : Net p σ ι ℓ)
    {t : ℕ} (ht : 1 ≤ t) (i : ι) [Fact p.Prime] :
    rate p t * under p t (G.depth i) ≤ budget p t ℓ :=
  (grow _ _ _).trans (budget_mono ht _ (G.limit i))

/-- Arithmetic comparison used to calibrate the finite-size contraction. -/
theorem compare (r : ℕ) : 2 * 3^(3*(r+1)) * 2^r < 4^(3*(r+1)) := by
  induction r with
  | zero => decide
  | succ r ih =>
    calc
      2 * 3^(3*(r+1+1)) * 2^(r+1) = 54 * (2 * 3^(3*(r+1)) * 2^r) := by
        rw [show 3*(r+1+1)=3*(r+1)+3 by omega, pow_add, pow_succ (2:ℕ) r]
        norm_num
        ring
      _ < 54 * 4^(3*(r+1)) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ ≤ 64 * 4^(3*(r+1)) := Nat.mul_le_mul_right _ (by decide)
      _ = 4^(3*(r+1+1)) := by
        rw [show 3*(r+1+1)=3*(r+1)+3 by omega, pow_add]
        norm_num
        ring

end ModFrege
