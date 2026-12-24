module

public import TheoremP.Substitution

@[expose] public section

/-!
# Pigeonhole on arbitrary pigeon and hole types, and Lemma B (block copies)
(notes `lines/L5-ac0p-frege/EVERY-SURPLUS.md` §2)

`FPHPT P H` is the functional pigeonhole CNF with pigeons `P` and holes `H` (finite types),
so every surplus is covered.  `FEval p P H D` is a local evaluation of it in the sense of
Definition W (Xiao `Action`, collision and functional identities, linear totality), the
general-surplus form of `PHPEval`.

**Lemma B** (`FEval.blocks`): from an evaluation for `(P, H)` one for `k` disjoint copies plus
`R` reserved pigeon–hole pairs, `(Fin k × P ⊕ R, Fin k × H ⊕ R)`, with the same `V`, `U`, `D`.
It is Theorem C (Corollary C2) for the substitution `x_{(g,i),(g,a)} ↦ x_{i,a}`,
`x_{r,r} ↦ 1`, every other variable `↦ 0`.  **`FEval.restrict`**: deleting pigeons
(Lemma B(b)).

Written by the Lean thread "Formalize Theorem P in Lean" (account 3), 21 Dec 2026.
-/

noncomputable section
namespace TheoremP
open ModFrege RankApprox MvPolynomial Finset Classical Module Subst

variable {P H : Type}

/-- The clause `¬x ∨ ¬y`. -/
def negPairT (x y : P × H) : Finset (Lit (P × H)) := {(x, false), (y, false)}

/-- Functional pigeonhole with pigeons `P` and holes `H`. -/
def FPHPT (P H : Type) [Fintype H] : CNF (P × H) :=
  {C | ∃ i, C = posClause (univ.image fun a : H => (i, a))} ∪
  {C | ∃ i i' a, i ≠ i' ∧ C = negPairT (i, a) (i', a)} ∪
  {C | ∃ i a a', a ≠ a' ∧ C = negPairT (i, a) (i, a')}

lemma violation_negPairT {p : ℕ} {x y : P × H} (h : x ≠ y) :
    violation p (negPairT x y) = X x * X y := by
  unfold violation negPairT litVal
  rw [prod_pair (by simp [h])]
  simp

/-- A local evaluation of `FPHPT P H` through degree `D` (Definition W). -/
structure FEval (p : ℕ) [Fact p.Prime] (P H : Type) [Fintype H] (D : ℕ) where
  V : Type
  [acg : AddCommGroup V]
  [mod : Module (ZMod p) V]
  [fd : FiniteDimensional (ZMod p) V]
  U : Submodule (ZMod p) V
  A : Action (P × H) U D
  nonzero : U ≠ ⊥
  dim : finrank (ZMod p) V ≤ 2 * finrank (ZMod p) U
  coll : ∀ i i' a, i ≠ i' → Killed A (X (i, a) * X (i', a))
  func : ∀ i a a', a ≠ a' → Killed A (X (i, a) * X (i, a'))
  total : ∀ i, Killed A ((∑ a : H, X (i, a)) - 1)

attribute [instance] FEval.acg FEval.mod FEval.fd

variable {p : ℕ} [Fact p.Prime]

/-- An `FEval` is a Definition W evaluation of `FPHPT`. -/
def FEval.toWEval [Fintype H] {D : ℕ} (E : FEval p P H D) : WEval p (FPHPT P H) D where
  V := E.V
  U := E.U
  A := E.A
  nonzero := E.nonzero
  dim := E.dim
  sat := by
    rintro C ((⟨i, rfl⟩ | ⟨i, i', a, hne, rfl⟩) | ⟨i, a, a', hne, rfl⟩)
    · refine Or.inr ⟨_, rfl, ?_⟩
      intro v hv
      rw [sum_image (fun a _ b _ h => by simpa using h)]
      exact E.total i v hv
    · refine Or.inl ⟨(card_insert_le _ _).trans (by simp), ?_⟩
      rw [violation_negPairT (by simp [hne])]; exact E.coll i i' a hne
    · refine Or.inl ⟨(card_insert_le _ _).trans (by simp), ?_⟩
      rw [violation_negPairT (by simp [hne])]; exact E.func i a a' hne

-- Legacy alternate theorem omitted from the endpoint-specific independent port.





/-! ### Lemma B -/

section Blocks
variable [Fintype P] [Fintype H] (k : ℕ) (R : Type) [Fintype R]

/-- The block substitution. -/
def blockSubst : (Fin k × P ⊕ R) × (Fin k × H ⊕ R) → MvPolynomial (P × H) (ZMod p)
  | (.inl (g, i), .inl (g', a)) => if g = g' then X (i, a) else 0
  | (.inr r, .inr r') => if r = r' then 1 else 0
  | (.inl _, .inr _) => 0
  | (.inr _, .inl _) => 0

lemma rkill_X_sq {σ : Type} {D : ℕ} {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    {U : Submodule (ZMod p) V} {A : Action σ U D} (z : σ) :
    RKill A 2 ((X z : MvPolynomial σ (ZMod p)) ^ 2 - X z) := by
  refine RKill.of_cube ?_ (fun x hx => ?_)
  · refine (totalDegree_sub _ _).trans (max_le ((totalDegree_pow _ _).trans ?_) ?_)
    · rw [totalDegree_X]
    · rw [totalDegree_X]; omega
  · rw [map_sub, map_pow, eval_X, sq, hx z, sub_self]

omit [Fintype P] [Fintype H] [Fintype R] in
@[simp] lemma bS_ll (g g' : Fin k) (i : P) (a : H) :
    blockSubst (p := p) k R (.inl (g, i), .inl (g', a)) = if g = g' then X (i, a) else 0 := rfl
omit [Fintype P] [Fintype H] [Fintype R] in
@[simp] lemma bS_rr (r r' : R) :
    blockSubst (p := p) (P := P) (H := H) k R (.inr r, .inr r') = if r = r' then 1 else 0 := rfl
omit [Fintype P] [Fintype H] [Fintype R] in
@[simp] lemma bS_lr (g : Fin k) (i : P) (r : R) :
    blockSubst (p := p) (H := H) k R (.inl (g, i), .inr r) = 0 := rfl
omit [Fintype P] [Fintype H] [Fintype R] in
@[simp] lemma bS_rl (r : R) (g : Fin k) (a : H) :
    blockSubst (p := p) (P := P) k R (.inr r, .inl (g, a)) = 0 := rfl

omit [Fintype P] [Fintype H] [Fintype R] in
lemma blockSubst_deg (y : (Fin k × P ⊕ R) × (Fin k × H ⊕ R)) :
    (blockSubst (p := p) k R y).totalDegree ≤ 1 := by
  rcases y with ⟨⟨g, i⟩ | r, ⟨g', a⟩ | r'⟩ <;> simp only [bS_ll, bS_rr, bS_lr, bS_rl] <;> (try split_ifs) <;>
    simp [totalDegree_X]

lemma blockSubst_bool {D : ℕ} {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    {U : Submodule (ZMod p) V} (A : Action (P × H) U D)
    (y : (Fin k × P ⊕ R) × (Fin k × H ⊕ R)) :
    RKill A 2 (blockSubst (p := p) k R y ^ 2 - blockSubst k R y) := by
  have h0 : RKill A 2 ((0 : MvPolynomial (P × H) (ZMod p)) ^ 2 - 0) := by
    rw [sub_zero, zero_pow two_ne_zero]; exact rkill_zero 2
  have h1 : RKill A 2 ((1 : MvPolynomial (P × H) (ZMod p)) ^ 2 - 1) := by
    rw [one_pow, sub_self]; exact rkill_zero 2
  obtain ⟨π, h⟩ := y
  rcases π with ⟨g, i⟩ | r <;> rcases h with ⟨g', a⟩ | r'
  · rw [bS_ll]; split_ifs
    · exact rkill_X_sq _
    · exact h0
  · rw [bS_lr]; exact h0
  · rw [bS_rl]; exact h0
  · rw [bS_rr]; split_ifs
    · exact h1
    · exact h0

/-- **Lemma B.**  `k` block copies of an evaluation, plus `R` reserved pairs. -/
def FEval.blocks {D : ℕ} (E : FEval p P H D) (hD : 2 ≤ D) :
    FEval p (Fin k × P ⊕ R) (Fin k × H ⊕ R) D where
  V := E.V
  U := E.U
  A := pullAction E.A (blockSubst k R) (blockSubst_deg k R) hD (blockSubst_bool k R E.A)
    (D' := D) (by omega) (by omega)
  nonzero := E.nonzero
  dim := E.dim
  coll := by
    intro π π' h hne v hv
    simp only [pullAction_ev, map_mul, bind₁_X_right]
    rcases π with ⟨g, i⟩ | r <;> rcases π' with ⟨g₁, i'⟩ | r' <;> rcases h with ⟨g', a⟩ | r''
      <;> simp only [bS_ll, bS_rr, bS_lr, bS_rl]
    · split_ifs with h1 h2
      · subst h1 h2
        have : i ≠ i' := fun h => hne (by rw [h])
        exact E.coll i i' a this v hv
      all_goals simp
    all_goals (try split_ifs) <;> first | (exfalso; apply hne; simp_all; done) | simp
  func := by
    intro π h h' hne v hv
    simp only [pullAction_ev, map_mul, bind₁_X_right]
    rcases π with ⟨g, i⟩ | r <;> rcases h with ⟨g', a⟩ | r' <;> rcases h' with ⟨g₁, a'⟩ | r''
      <;> simp only [bS_ll, bS_rr, bS_lr, bS_rl]
    · split_ifs with h1 h2
      · subst h1 h2
        have : a ≠ a' := fun h => hne (by rw [h])
        exact E.func i a a' this v hv
      all_goals simp
    all_goals (try split_ifs) <;> first | (exfalso; apply hne; simp_all; done) | simp
  total := by
    intro π v hv
    rw [pullAction_ev]
    rcases π with ⟨g, i⟩ | r
    · convert E.total i v hv using 3
      simp only [map_sub, map_sum, bind₁_X_right, map_one, Fintype.sum_sum_type,
        Fintype.sum_prod_type, bS_ll, bS_rr, bS_lr, bS_rl]
      simp [Finset.sum_ite_eq, Finset.sum_comm (γ := Fin k)]
    · have : bind₁ (blockSubst (p := p) (P := P) (H := H) k R)
          ((∑ h, X (Sum.inr r, h)) - 1) = 0 := by
        simp only [map_sub, map_sum, bind₁_X_right, map_one, Fintype.sum_sum_type,
          Fintype.sum_prod_type, bS_ll, bS_rr, bS_lr, bS_rl]
        simp
      rw [this, map_zero, LinearMap.zero_apply]

end Blocks

/-- **Lemma B(b): deleting pigeons.**  An evaluation for `(P, H)` restricts along any
injection of pigeons `P₀ ↪ P` (the evaluation of a sub-instance with fewer pigeons). -/
def FEval.restrict [Fintype H] {P₀ : Type} [Finite P₀] {D : ℕ} (E : FEval p P H D) (f : P₀ ↪ P)
    (hD : 2 ≤ D) : FEval p P₀ H D where
  V := E.V
  U := E.U
  A := pullAction (k := 1) E.A (fun y => X (f y.1, y.2)) (fun _ => by simp [totalDegree_X]) hD
    (fun y => rkill_X_sq _)
    (D' := D) (by omega) (by omega)
  nonzero := E.nonzero
  dim := E.dim
  coll := fun i i' a hne v hv => by
    simp only [pullAction_ev, map_mul, bind₁_X_right]
    exact E.coll _ _ a (f.injective.ne hne) v hv
  func := fun i a a' hne v hv => by
    simp only [pullAction_ev, map_mul, bind₁_X_right]
    exact E.func _ a a' hne v hv
  total := fun i v hv => by
    rw [pullAction_ev]
    convert E.total (f i) v hv using 3
    simp only [map_sub, map_sum, bind₁_X_right, map_one]

end TheoremP
