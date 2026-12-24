module

public import TheoremP.GradedBoard
public import TheoremP.GradedZero
public import TheoremP.SwitchCore

@[expose] public section
/-!
Möbius reconstruction on the whole Boolean cube. The degree lemma uses a
missing variable for each ordinary polynomial monomial. It is valid in
arbitrary characteristic, with no division even in the inversion step.
-/

noncomputable section
namespace TheoremP.Mobius
open Finset MvPolynomial Matching Classical
variable {α K : Type} [DecidableEq α] [CommRing K]

def wt (f : Finset α → K) (T : Finset α) := Switch.coeff f ∅ T

def point (M : Finset α) (i : α) : K := if i ∈ M then 1 else 0

def table (P : MvPolynomial α K) (M : Finset α) := eval (point M) P

def mon (T : Finset α) : MvPolynomial α K := ∏ i ∈ T, X i

lemma inversion (f : Finset α → K) (F M : Finset α) :
    ∑ T ∈ M.powerset, Switch.coeff f F T = f (F ∪ M) := by
  induction M using Finset.induction_on generalizing F with
  | empty => simp [Switch.coeff]
  | @insert e M he ih =>
    rw [sum_powerset_insert he]
    have cut : ∑ T ∈ M.powerset, Switch.coeff f F (insert e T) =
        ∑ T ∈ M.powerset, (Switch.coeff f (insert e F) T - Switch.coeff f F T) :=
      sum_congr rfl fun T hT =>
        Switch.coeff_insert (fun h => he (mem_powerset.mp hT h)) f
    rw [cut, sum_sub_distrib, ih, ih]
    have hu : insert e F ∪ M = F ∪ insert e M := by ext; simp
    rw [hu]; ring

lemma sum_wt (f : Finset α → K) (M : Finset α) :
    ∑ T ∈ M.powerset, wt f T = f M := by
  simpa only [wt, empty_union] using inversion f ∅ M

lemma eval_mon (M T : Finset α) :
    (eval (point M) (mon T) : K) = if T ⊆ M then 1 else 0 := by
  rw [mon, map_prod]
  by_cases h : T ⊆ M
  · rw [ite_eq_left h]; exact prod_eq_one fun i hi => by simp [point,h hi]
  · obtain ⟨i,hi,hM⟩ := not_subset.mp h
    rw [ite_eq_right h]
    exact prod_eq_zero hi (by simp [point,hM])

omit [DecidableEq α] in
lemma mon_degree [Nontrivial K] (T : Finset α) :
    (mon T : MvPolynomial α K).totalDegree ≤ T.card :=
  (totalDegree_finsetProd _ _).trans (by simp [totalDegree_X])

lemma wt_witness {f : Finset α → K} {T : Finset α} (hn : wt f T ≠ 0) :
    ∃ U ⊆ T, f U ≠ 0 := by
  by_contra! hh
  apply hn
  exact sum_eq_zero fun U hu => by rw [empty_union, hh U (mem_powerset.mp hu), mul_zero]

lemma wt_missing {f : Finset α → K} {T : Finset α} {i : α} (hi : i ∈ T)
    (hf : ∀ U, f (insert i U) = f U) : wt f T = 0 := by
  unfold wt
  rw [← insert_erase hi, Switch.coeff_insert (notMem_erase _ _), sub_eq_zero]
  unfold Switch.coeff
  apply sum_congr rfl
  intro U _
  rw [insert_union, hf]

lemma wt_monomial {d : α →₀ ℕ} (c : K) {T : Finset α}
    (h : d.support.card < T.card) :
    wt (table (monomial d c)) T = 0 := by
  obtain ⟨i,hi,hd⟩ := not_subset.mp (show ¬ T ⊆ d.support from
    fun he => (not_le_of_gt h) (card_le_card he))
  apply wt_missing hi
  intro U
  rw [table, table, eval_monomial, eval_monomial]
  congr 1
  apply prod_congr rfl
  intro j hj
  have hne : j ≠ i := by rintro rfl; contradiction
  simp [point,hne]

lemma wt_degree {P : MvPolynomial α K} {T : Finset α}
    (h : P.totalDegree < T.card) : wt (table P) T = 0 := by
  rw [P.as_sum]
  unfold wt Switch.coeff table
  simp_rw [map_sum, Finset.mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro d hd
  exact wt_monomial (P.coeff d) (lt_of_le_of_lt
    ((card_support_le_sum d).trans (le_totalDegree hd)) h)

variable [Fintype α]

def rebuild (f : Finset α → K) : MvPolynomial α K :=
  ∑ T : Finset α, C (wt f T) * mon T

lemma eval_rebuild_point (f : Finset α → K) (M : Finset α) :
    eval (point M) (rebuild f) = f M := by
  have hu : univ.filter (fun T => T ⊆ M) = M.powerset := by ext; simp
  rw [rebuild, map_sum, ← sum_wt f M, ← hu, sum_filter]
  apply sum_congr rfl
  intro T _
  simp [eval_mon]

lemma eval_rebuild [IsDomain K] (P : MvPolynomial α K)
    {u : α → K} (hu : ∀ i, u i * u i = u i) :
    eval u (rebuild (table P)) = eval u P := by
  let M := univ.filter fun i => u i = 1
  have hu' : u = point M := by
    funext i
    have h : u i * (u i - 1) = 0 := by rw [mul_sub,hu,mul_one,sub_self]
    rcases mul_eq_zero.mp h with h|h
    · simp [point,M,h]
    · simp [point,M,sub_eq_zero.mp h]
  rw [hu', eval_rebuild_point]; rfl

end TheoremP.Mobius
