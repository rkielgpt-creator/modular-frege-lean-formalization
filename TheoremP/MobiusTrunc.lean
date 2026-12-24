module

public import TheoremP.MobiusCore

@[expose] public section
/-! Matching-only truncation and its exact agreement when local tails vanish. -/
noncomputable section
namespace TheoremP.Mobius
open Finset MvPolynomial Matching Classical ModFrege

variable {m n p k : ℕ} [Fact p.Prime] {σ : Type}

abbrev Fn (p m n : ℕ) := Finset (E m n) → ZMod p

def IsBit (f : Fn p m n) : Prop :=
  ∀ M, IsMatching M → f M = 0 ∨ f M = 1

def trunc (k : ℕ) (f : Fn p m n) : Poly p (E m n) :=
  ∑ T : Finset (E m n) with IsMatching T ∧ T.card < k, C (wt f T) * mon T

def output (k : ℕ) (f : Fn p m n) : Poly p (E m n) := trunc k f ^ (p-1)

def mu (p k : ℕ) := (p-1)*k

lemma mu_pos (p : ℕ) [Fact p.Prime] (hk : 1 ≤ k) : 1 ≤ mu p k :=
  Nat.mul_pos (primePred p) hk

lemma sharp_succ (p : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    mu p (k-1) + 1 ≤ mu p k := by
  have := primePred p
  unfold mu
  rw [Nat.mul_sub, Nat.mul_one]
  have he : p-1 ≤ (p-1)*k := Nat.le_mul_of_pos_right _ hk
  omega

variable (f : Fn p m n)

lemma trunc_degree (k : ℕ) : (trunc k f).totalDegree ≤ k-1 := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun T hT => ?_)
  have ht := (mem_filter.mp hT).2.2
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (mon_degree T).trans (by omega)

lemma output_degree (k : ℕ) : (output k f).totalDegree ≤ mu p (k-1) :=
  (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (trunc_degree f k))

lemma output_boolean (k : ℕ) : Boolean (output k f) := by
  simpa only [output,sub_sub_cancel] using bool_neg (bool_factor (trunc k f))

lemma bool_rename {α : Type} (x : α → σ) {Q : Poly p α} (h : Boolean Q) :
    Boolean (rename x Q) := by
  intro u hu
  rw [eval_rename]
  exact h (u ∘ x) (fun i => hu (x i))

lemma eval_trunc {M : Finset (E m n)} (hM : IsMatching M)
    (h : ∀ T ⊆ M, k ≤ T.card → wt f T = 0) :
    table (trunc k f) M = f M := by
  rw [table, trunc, ← eval_rebuild_point f M, rebuild, map_sum, map_sum]
  apply sum_subset (filter_subset _ _)
  intro T _ ht
  rw [map_mul, eval_C, eval_mon]
  by_cases hT : T ⊆ M
  · have ht' : k ≤ T.card := by
      by_contra! hlt
      exact ht (mem_filter.mpr ⟨mem_univ _, hM.mono hT, hlt⟩)
    rw [h T hT ht',zero_mul]
  · rw [ite_eq_right hT, mul_zero]

lemma eval_trunc_small {M : Finset (E m n)} (hM : IsMatching M) (hs : M.card < k) :
    table (trunc k f) M = f M :=
  eval_trunc f hM fun T ht hk => by have := card_le_card ht; omega

lemma eval_output {M : Finset (E m n)} (hM : IsMatching M)
    (hb : f M = 0 ∨ f M = 1) (h : ∀ T ⊆ M, k ≤ T.card → wt f T = 0) :
    table (output k f) M = f M := by
  rw [output, table, map_pow, ← table, eval_trunc f hM h]
  rcases hb with e|e
  · rw [e,zero_pow (Nat.ne_of_gt (primePred p))]
  · rw [e,one_pow]

end TheoremP.Mobius
