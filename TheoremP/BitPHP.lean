module

public import TheoremP.WideW
public import TheoremP.PrimeCorollaries

@[expose] public section

/-!
# Theorem P-bit: the bit pigeonhole principle for every prime `p`
(notes `lines/L5-ac0p-frege/PHP-BIT.md`)

Tight bit-PHP^{N+1}_N with `N = 2^m` (`bitPHP m`) has variables `y_{i,b}` for pigeons
`i ≤ N` and bits `b < m`. For `i ≠ i'` and an address `a`, its clause
`⋁_b (y_{i,b} ≠ a_b) ∨ ⋁_b (y_{i',b} ≠ a_b)` has width `2m`.

* **The row lemma** (`killed_of_rowVanish`). Suppose two variables of one row multiply to a
  killed polynomial. Then every polynomial of degree `≤ D` that vanishes at the cube points
  with at most one `1` per row is killed. Proof: reduce to the multilinear form; the lowest
  row-free monomial of the support is read off at its own indicator vector.
* **Lemma Y** (`bitEval`).
  - Substitute `y_{i,b} ↦ ∑_{a : a_b = 1} x_{i,a}` (`bitSubst`) into the `PHPEval` of
    `FPHP^{N+1}_N` (Theorem C, `WEvalw.pullback`, with `k = 1` and `e = 2`).
  - Booleanity comes from the functional clauses (orthogonality within a row, not `2 = 0`).
  - Each substituted bit clause splits, through `1 − y = ∑_{a_b = 0} x + ε_i` with
    `ε_i = 1 − ∑_a x_{i,a}`, into three parts: `ε`-multiples, killed by the linear totality;
    `∏_b P_{i,b} ∏_b P_{i',b} − x_{i,a}x_{i',a}`, killed by the row lemma; and a hole clause.
  - This proves Lemma Y(iv) in Xiao's formalism.
* **Theorem P-bit** (`theoremPbit`), at `γ < 1/8` from Theorem P′'s evaluation (the note has
  `γ < 1/10`). For large `m`, a refutation of depth `≤ d` has more than `2^r` gates whenever
  `16 (3(r+1)(p−1))^d + 2m ≤ ⌊N^γ⌋`. Width costs `2m` additively, as in D's Lemma E.

— Lean thread (account 3)
-/

noncomputable section
namespace TheoremP
open ModFrege RankApprox MvPolynomial Finset Classical Module Subst

namespace BitPHP

/-! ## Killing polynomials that vanish on row-exclusive cube points -/

section RowLemma
variable {p : ℕ} [Fact p.Prime] {σ ρ V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {U : Submodule (ZMod p) V} {D : ℕ}

/-- `S` has no two variables in one row. -/
def RowFree (row : σ → ρ) (S : Finset σ) : Prop := ∀ u ∈ S, ∀ v ∈ S, row u = row v → u = v

lemma totalDegree_ml_le (g : MvPolynomial σ (ZMod p)) : (ml g).totalDegree ≤ g.totalDegree := by
  unfold ml
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  simp only [totalDegree_X]
  refine le_trans ?_ (le_totalDegree hm)
  rw [Finsupp.sum, ← Finset.card_eq_sum_ones]
  exact Finset.card_le_card_of_injOn id (fun _ h => h) (fun _ _ _ _ h => h) |>.trans
    (by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun i hi =>
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))

/-- The grouped coefficient of the multilinear monomial on `S`. -/
def gcoeff (g : MvPolynomial σ (ZMod p)) (S : Finset σ) : ZMod p :=
  ∑ m ∈ g.support.filter (fun m => m.support = S), g.coeff m

lemma ml_eq_grouped (g : MvPolynomial σ (ZMod p)) :
    ml g = ∑ S ∈ g.support.image Finsupp.support, C (gcoeff g S) * ∏ i ∈ S, X i := by
  unfold ml gcoeff
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finsupp.support) (t := g.support.image _)
    (fun m hm => Finset.mem_image_of_mem _ hm)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [(Finset.mem_filter.mp hm).2]

lemma eval_indicator_prod (S T : Finset σ) :
    eval (fun i => if i ∈ T then (1 : ZMod p) else 0) (∏ i ∈ S, X i) =
      if S ⊆ T then 1 else 0 := by
  rw [map_prod]
  simp only [eval_X]
  rw [Finset.prod_boole]
  rfl

/-- **The row lemma.** A polynomial of degree `≤ D` vanishing at every cube point with at most
one `1` in each row is killed, if products of two row-mates are killed. -/
theorem killed_of_rowVanish (A : Action σ U D) (row : σ → ρ)
    (excl : ∀ u v, u ≠ v → row u = row v → Killed A (X u * X v))
    (g : MvPolynomial σ (ZMod p)) (hg : g.totalDegree ≤ D)
    (hv : ∀ x : σ → ZMod p, (∀ i, x i * x i = x i) →
      (∀ u v, u ≠ v → row u = row v → x u * x v = 0) → eval x g = 0) :
    Killed A g := by
  -- `g − ml g` vanishes on the cube
  have h1 : Killed A (g - ml g) := by
    intro v hv'
    refine A.cube _ ((totalDegree_sub _ _).trans (max_le hg ((totalDegree_ml_le g).trans hg)))
      (fun x hx => ?_) v hv'
    rw [map_sub, eval_ml g x hx, sub_self]
  suffices h2 : Killed A (ml g) by
    have := h1.add h2
    simpa using this
  set 𝒮 := g.support.image Finsupp.support with h𝒮
  have hcard : ∀ S ∈ 𝒮, S.card ≤ D := by
    intro S hS
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hS
    refine le_trans ?_ (le_trans (le_totalDegree hm) hg)
    rw [Finsupp.sum, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun i hi =>
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  -- row-free grouped coefficients vanish
  have hzero : ∀ n, ∀ S ∈ 𝒮, S.card = n → RowFree row S → gcoeff g S = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hS hn hfree
      set x : σ → ZMod p := fun i => if i ∈ S then 1 else 0 with hx
      have hcube : ∀ i, x i * x i = x i := by intro i; simp only [hx]; split_ifs <;> simp
      have hrow : ∀ u v, u ≠ v → row u = row v → x u * x v = 0 := by
        intro u v huv hr
        simp only [hx]
        split_ifs with hu hv <;> simp
        exact huv (hfree u hu v hv hr)
      have he := hv x hcube hrow
      rw [← eval_ml g x hcube, ml_eq_grouped, map_sum] at he
      simp only [map_mul, eval_C, hx, eval_indicator_prod] at he
      rw [Finset.sum_eq_single S] at he
      · simpa using he
      · intro S' hS' hne
        by_cases hsub : S' ⊆ S
        · have hlt : S'.card < n := hn ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
          rw [ih _ hlt S' hS' rfl (fun u hu v hv hr => hfree u (hsub hu) v (hsub hv) hr)]
          simp
        · simp [hsub]
      · intro h; exact absurd hS h
  rw [ml_eq_grouped]
  refine Killed.sum _ fun S hS => ?_
  by_cases hfree : RowFree row S
  · rw [hzero _ S hS rfl hfree]; simp only [map_zero, zero_mul]; exact killed_zero
  · simp only [RowFree, not_forall] at hfree
    obtain ⟨u, hu, v, hv, hr, huv⟩ := hfree
    have hsplit : ∏ i ∈ S, (X i : MvPolynomial σ (ZMod p)) =
        (∏ i ∈ (S.erase u).erase v, X i) * (X u * X v) := by
      rw [← Finset.mul_prod_erase S _ hu, ← Finset.mul_prod_erase (S.erase u) _
        (Finset.mem_erase.mpr ⟨Ne.symm huv, hv⟩)]
      ring
    rw [hsplit, ← mul_assoc]
    intro w hw
    have hdeg : (C (gcoeff g S) * ∏ i ∈ (S.erase u).erase v, (X i : MvPolynomial σ (ZMod p))).totalDegree
        + (X u * X v : MvPolynomial σ (ZMod p)).totalDegree ≤ D := by
      have h1 := totalDegree_mul (C (gcoeff g S)) (∏ i ∈ (S.erase u).erase v, (X i : MvPolynomial σ (ZMod p)))
      have h2 := totalDegree_finsetProd ((S.erase u).erase v) (fun i => (X i : MvPolynomial σ (ZMod p)))
      have h3 := totalDegree_mul (X u : MvPolynomial σ (ZMod p)) (X v)
      simp only [totalDegree_C, totalDegree_X, Finset.sum_const, smul_eq_mul, mul_one] at h1 h2 h3
      have h4 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm huv, hv⟩)
      have h5 := Finset.card_erase_of_mem hu
      have h6 := hcard S hS
      have h7 : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, hu⟩
      have h8 : 1 ≤ (S.erase u).card := Finset.card_pos.mpr ⟨v, Finset.mem_erase.mpr ⟨Ne.symm huv, hv⟩⟩
      omega
    rw [A.mul _ _ hdeg w hw, excl u v huv hr w hw, map_zero]

end RowLemma

/-! ## The bit pigeonhole principle -/

/-- The bit variables `y_{i,b}`: pigeons `i ≤ 2^m`, bits `b < m`. -/
abbrev BVar (m : ℕ) := Fin (2 ^ m + 1) × Fin m

/-- The bits of a hole `a < 2^m`. -/
def bits {m : ℕ} (a : Fin (2 ^ m)) : Fin m → Fin 2 := finFunctionFinEquiv.symm a

/-- The literal `y_{j,b} ≠ a_b`. -/
def bitLit {m : ℕ} (j : Fin (2 ^ m + 1)) (a : Fin m → Fin 2) (b : Fin m) : Lit (BVar m) :=
  ((j, b), decide (a b = 0))

/-- The clause `⋁_b (y_{i,b} ≠ a_b) ∨ ⋁_b (y_{i',b} ≠ a_b)`: pigeons `i` and `i'` are not both
at address `a`. -/
def bitClause {m : ℕ} (i i' : Fin (2 ^ m + 1)) (a : Fin m → Fin 2) : Finset (Lit (BVar m)) :=
  univ.image (bitLit i a) ∪ univ.image (bitLit i' a)

/-- **Tight bit-PHP^{N+1}_N** with `N = 2^m`. -/
def bitPHP (m : ℕ) : CNF (BVar m) := {C | ∃ i i' a, i ≠ i' ∧ C = bitClause i i' a}

lemma bitClause_card {m : ℕ} (i i' : Fin (2 ^ m + 1)) (a : Fin m → Fin 2) :
    (bitClause i i' a).card ≤ 2 * m := by
  refine (card_union_le _ _).trans ?_
  have h1 := card_image_le (s := (univ : Finset (Fin m))) (f := bitLit i a)
  have h2 := card_image_le (s := (univ : Finset (Fin m))) (f := bitLit i' a)
  simp only [card_univ, Fintype.card_fin] at h1 h2
  omega

section Eval
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

local notation "Pol" => MvPolynomial (Var (2 ^ m)) (ZMod p)

/-- The holes with bit `b` equal to `c`. -/
def holesWith (b : Fin m) (c : Fin 2) : Finset (Fin (2 ^ m)) := univ.filter fun a' => bits a' b = c

/-- The substitution `y_{j,b} ↦ ∑_{a' : a'_b = 1} x_{j,a'}`. -/
def bitSet (y : BVar m) : Finset (Var (2 ^ m)) :=
  (holesWith y.2 1).map ⟨fun a' => (y.1, a'), fun _ _ h => by simpa using h⟩

def bitSubst (y : BVar m) : Pol := ∑ x ∈ bitSet y, X x

lemma bitSubst_eq (j : Fin (2 ^ m + 1)) (b : Fin m) :
    (bitSubst (p := p) (j, b) : Pol) = ∑ a' ∈ holesWith b 1, X (j, a') := by
  rw [bitSubst, bitSet, sum_map]; rfl

/-- `P_{j,b}`: the sum over holes agreeing with `a` at bit `b`. -/
def Pj (j : Fin (2 ^ m + 1)) (a : Fin m → Fin 2) (b : Fin m) : Pol :=
  ∑ a' ∈ holesWith b (a b), X (j, a')

/-- `ε_j = 1 − ∑_a x_{j,a}`. -/
def eps (j : Fin (2 ^ m + 1)) : Pol := 1 - ∑ a' : Fin (2 ^ m), X (j, a')

lemma fin2_one_iff (c : Fin 2) : c = 1 ↔ ¬ c = 0 := by fin_cases c <;> decide

lemma sum_holes_split (j : Fin (2 ^ m + 1)) (b : Fin m) :
    ∑ a' : Fin (2 ^ m), (X (j, a') : Pol) =
      ∑ a' ∈ holesWith b 0, X (j, a') + ∑ a' ∈ holesWith b 1, X (j, a') := by
  rw [← sum_filter_add_sum_filter_not univ (fun a' => bits a' b = 0)]
  congr 1
  refine sum_congr ?_ (fun _ _ => rfl)
  ext a'; simp [holesWith, fin2_one_iff]

lemma lit_split (j : Fin (2 ^ m + 1)) (a : Fin m → Fin 2) (b : Fin m) :
    1 - bind₁ (bitSubst (p := p)) (litVal p (bitLit j a b)) =
      Pj j a b + C (if a b = 0 then 1 else 0) * eps j := by
  have hX : bind₁ (bitSubst (p := p)) (X (j, b) : MvPolynomial (BVar m) (ZMod p)) =
      ∑ a' ∈ holesWith b 1, X (j, a') := by rw [bind₁_X_right, bitSubst_eq]
  unfold litVal bitLit
  by_cases h : a b = 0
  · have hd : decide (a b = 0) = true := by simp [h]
    rw [hd, if_pos h, if_pos rfl, hX]
    unfold Pj eps
    rw [h, sum_holes_split j b]
    simp only [map_one, one_mul]
    ring
  · have h1 : a b = 1 := (fin2_one_iff _).mpr h
    have hd : decide (a b = 0) = false := by simp [h]
    rw [hd, if_neg h, if_neg Bool.false_ne_true, map_sub, map_one, hX]
    unfold Pj
    rw [h1]
    simp only [map_zero, zero_mul, add_zero]
    ring

lemma totalDegree_sum_X {ι : Type*} (s : Finset ι) (f : ι → Var (2 ^ m)) :
    (∑ i ∈ s, (X (f i) : Pol)).totalDegree ≤ 1 :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le fun _ _ => by simp [totalDegree_X])

lemma deg_Pj (j : Fin (2 ^ m + 1)) (a : Fin m → Fin 2) (b : Fin m) :
    (Pj (p := p) j a b).totalDegree ≤ 1 := totalDegree_sum_X _ _

lemma deg_eps (j : Fin (2 ^ m + 1)) : (eps (p := p) j).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_sum_X _ _))

/-- `∏ (u_j + t_j ε) = ∏ u_j + ε h` with `deg h ≤ |s|`. -/
lemma prod_add_eps {ι : Type*} (s : Finset ι) (u : ι → Pol) (t : ι → ZMod p) (ε : Pol)
    (hu : ∀ j, (u j).totalDegree ≤ 1) (hε : ε.totalDegree ≤ 1) :
    ∃ h : Pol, ∏ j ∈ s, (u j + C (t j) * ε) = ∏ j ∈ s, u j + ε * h ∧
      h.totalDegree ≤ s.card := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert j s hj ih =>
    obtain ⟨h, he, hd⟩ := ih
    refine ⟨u j * h + C (t j) * ∏ k ∈ s, u k + C (t j) * ε * h, ?_, ?_⟩
    · rw [prod_insert hj, prod_insert hj, he]; ring
    · have hP : (∏ k ∈ s, u k).totalDegree ≤ s.card := (totalDegree_finsetProd _ _).trans
        ((sum_le_sum fun k _ => hu k).trans (by simp))
      rw [card_insert_of_notMem hj]
      refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
      · have := totalDegree_mul (u j) h; have := hu j; omega
      · have := totalDegree_mul (C (t j)) (∏ k ∈ s, u k); rw [totalDegree_C] at this; omega
      · have := totalDegree_mul (C (t j) * ε) h
        have := totalDegree_mul (C (t j)) ε; rw [totalDegree_C] at this; omega

lemma deg_prod_le {ι : Type*} (s : Finset ι) (u : ι → Pol) (hu : ∀ j, (u j).totalDegree ≤ 1) :
    (∏ j ∈ s, u j).totalDegree ≤ s.card :=
  (totalDegree_finsetProd _ _).trans ((sum_le_sum fun k _ => hu k).trans (by simp))

lemma bitLit_inj {j : Fin (2 ^ m + 1)} {a : Fin m → Fin 2} : Function.Injective (bitLit j a) := by
  intro b b' h; simp [bitLit] at h; exact h.1

/-- The substituted violation of a bit clause. -/
lemma bind_violation {i i' : Fin (2 ^ m + 1)} (hii : i ≠ i') (a : Fin m → Fin 2) :
    bind₁ (bitSubst (p := p)) (violation p (bitClause i i' a)) =
      (∏ b, (Pj i a b + C (if a b = 0 then 1 else 0) * eps i)) *
        ∏ b, (Pj i' a b + C (if a b = 0 then 1 else 0) * eps i') := by
  unfold violation bitClause
  have hdis : Disjoint (univ.image (bitLit i a)) (univ.image (bitLit i' a)) := by
    rw [disjoint_left]
    intro l h1 h2
    obtain ⟨b, _, rfl⟩ := mem_image.mp h1
    obtain ⟨b', _, hb⟩ := mem_image.mp h2
    simp [bitLit] at hb; exact hii hb.1.1.symm
  rw [prod_union hdis, map_mul, prod_image (fun _ _ _ _ h => bitLit_inj h),
    prod_image (fun _ _ _ _ h => bitLit_inj h), map_prod, map_prod]
  simp only [map_sub, map_one, lit_split]

/-- At a cube point with at most one `1` per row, `∏_b P_{j,b}` is `x_{j,a}`. -/
lemma eval_prod_Pj (hm : 1 ≤ m) (x : Var (2 ^ m) → ZMod p) (hx : ∀ i, x i * x i = x i)
    (hrow : ∀ u v, u ≠ v → u.1 = v.1 → x u * x v = 0) (j : Fin (2 ^ m + 1))
    (a : Fin m → Fin 2) :
    eval x (∏ b, Pj (p := p) j a b) = x (j, finFunctionFinEquiv a) := by
  -- the one hole of row `j` that may carry a `1`
  obtain ⟨a0, ha0⟩ : ∃ a0 : Fin (2 ^ m), ∀ a', x (j, a') = 0 ∨ a' = a0 := by
    by_cases h : ∃ a0, x (j, a0) ≠ 0
    · obtain ⟨a0, h0⟩ := h
      refine ⟨a0, fun a' => ?_⟩
      by_cases he : a' = a0
      · exact Or.inr he
      · left
        have h1 := hrow (j, a') (j, a0) (by simpa using he) rfl
        have h2 : x (j, a0) = 1 := by
          have := hx (j, a0)
          have h3 : x (j, a0) * (x (j, a0) - 1) = 0 := by rw [mul_sub, this]; ring
          rcases mul_eq_zero.mp h3 with h4 | h4
          · exact absurd h4 h0
          · exact sub_eq_zero.mp h4
        rwa [h2, mul_one] at h1
    · push_neg at h
      exact ⟨⟨0, by positivity⟩, fun a' => Or.inl (h a')⟩
  have hsum : ∀ b, eval x (Pj (p := p) j a b) = if bits a0 b = a b then x (j, a0) else 0 := by
    intro b
    rw [Pj, map_sum]
    simp only [eval_X]
    by_cases hb : bits a0 b = a b
    · rw [if_pos hb, sum_eq_single a0]
      · intro a' _ hne; rcases ha0 a' with h | h
        · exact h
        · exact absurd h hne
      · intro h; exact absurd (by simp [holesWith, hb]) h
    · rw [if_neg hb]
      refine sum_eq_zero fun a' ha' => ?_
      rcases ha0 a' with h | h
      · exact h
      · subst h; simp [holesWith] at ha'; exact absurd ha' hb
  rw [map_prod]
  simp only [hsum]
  by_cases hall : ∀ b, bits a0 b = a b
  · have ha : a0 = finFunctionFinEquiv a := by
      have : bits a0 = a := funext hall
      rw [← this, bits, Equiv.apply_symm_apply]
    simp only [hall, if_true, prod_const, card_univ, Fintype.card_fin]
    rw [← ha]
    have := pow_succ_of_idem (hx (j, a0)) (m - 1)
    rwa [Nat.sub_add_cancel hm] at this
  · push_neg at hall
    obtain ⟨b, hb⟩ := hall
    rw [prod_eq_zero (mem_univ b) (by simp [hb])]
    rcases ha0 (finFunctionFinEquiv a) with h | h
    · exact h.symm
    · exfalso; apply hb; rw [← h, bits, Equiv.symm_apply_apply]

end Eval

/-! ## The evaluation of bit-PHP and Theorem P-bit -/

section Main
variable {p : ℕ} [Fact p.Prime] {m D : ℕ}

lemma violation_negPair {N : ℕ} (u v : Var N) (h : u ≠ v) :
    violation p (negPair u v) = X u * X v := by
  unfold violation negPair
  rw [prod_pair (by simpa using h)]
  simp [litVal]

lemma excl_of_eval {N : ℕ} (E : PHPEval p N D) :
    ∀ u v : Var N, u ≠ v → u.1 = v.1 → Killed E.A (X u * X v) := by
  rintro ⟨i, a⟩ ⟨i', a'⟩ huv hr
  simp only at hr; subst hr
  have ha : a ≠ a' := fun h => huv (by rw [h])
  intro ξ hξ
  rw [← violation_negPair _ _ huv]
  exact E.narrow _ (Or.inr ⟨i, a, a', ha, rfl⟩) ξ hξ

lemma hole_of_eval {N : ℕ} (E : PHPEval p N D) {i i' : Fin (N + 1)} (hii : i ≠ i')
    (a : Fin N) : Killed E.A (X (i, a) * X (i', a)) := by
  intro ξ hξ
  rw [← violation_negPair _ _ (by simpa using hii)]
  exact E.narrow _ (Or.inl ⟨i, i', a, hii, rfl⟩) ξ hξ

lemma eps_of_eval (E : PHPEval p (2 ^ m) D) (i : Fin (2 ^ m + 1))
    (H : MvPolynomial (Var (2 ^ m)) (ZMod p)) (hH : H.totalDegree + 1 ≤ D) :
    Killed E.A (eps i * H) := by
  have hsum : ∑ x ∈ pigeonVars i, (X x : MvPolynomial (Var (2 ^ m)) (ZMod p)) =
      ∑ a' : Fin (2 ^ m), X (i, a') := by
    rw [pigeonVars, sum_image (fun _ _ _ _ h => by simpa using h)]
  have hk : Killed E.A ((∑ a' : Fin (2 ^ m), (X (i, a') : MvPolynomial (Var (2 ^ m)) (ZMod p)))
      - 1) := by
    intro ξ hξ; rw [← hsum]; exact E.total i ξ hξ
  have hr := RKill.of_killed hk ((totalDegree_sub _ _).trans
    (max_le (totalDegree_sum_X _ _) (by simp))) H hH
  have : eps (p := p) i * H = (-1 : ZMod p) • (H * ((∑ a' : Fin (2 ^ m),
      (X (i, a') : MvPolynomial (Var (2 ^ m)) (ZMod p))) - 1)) := by
    rw [eps, neg_one_smul]; ring
  rw [this]; exact hr.smul _

lemma alg4 {R : Type*} [CommRing R] (Li Li' Pi Pi' ei ei' hi hi' : R) (h1 : Li = Pi + ei * hi)
    (h2 : Li' = Pi' + ei' * hi') :
    Li * Li' = Pi * Pi' + ei' * (hi' * Pi) + ei * (hi * Li') := by
  subst h1 h2; ring

/-- **Lemma Y(iv), in Xiao's formalism.** Each substituted bit clause is killed on `U`. -/
theorem killed_bitClause (E : PHPEval p (2 ^ m) D) (hm : 1 ≤ m) (hD : 2 * m + 1 ≤ D)
    {i i' : Fin (2 ^ m + 1)} (hii : i ≠ i') (a : Fin m → Fin 2) :
    Killed E.A (bind₁ (bitSubst (p := p)) (violation p (bitClause i i' a))) := by
  rw [bind_violation hii]
  set t : Fin m → ZMod p := fun b => if a b = 0 then 1 else 0
  have hL : ∀ j, ∀ b, (Pj (p := p) j a b + C (t b) * eps j).totalDegree ≤ 1 := by
    intro j b
    refine (totalDegree_add _ _).trans (max_le (deg_Pj j a b) ?_)
    have := totalDegree_mul (C (t b)) (eps (p := p) j)
    rw [totalDegree_C] at this; have := deg_eps (p := p) j; omega
  obtain ⟨hi, ehi, dhi⟩ := prod_add_eps univ (Pj (p := p) i a) t (eps i) (deg_Pj i a) (deg_eps i)
  obtain ⟨hi', ehi', dhi'⟩ :=
    prod_add_eps univ (Pj (p := p) i' a) t (eps i') (deg_Pj i' a) (deg_eps i')
  simp only [card_univ, Fintype.card_fin] at dhi dhi'
  have hPi := deg_prod_le (univ : Finset (Fin m)) (Pj (p := p) i a) (deg_Pj i a)
  have hPi' := deg_prod_le (univ : Finset (Fin m)) (Pj (p := p) i' a) (deg_Pj i' a)
  have hLi' := deg_prod_le (univ : Finset (Fin m)) _ (hL i')
  simp only [card_univ, Fintype.card_fin] at hPi hPi' hLi'
  rw [alg4 _ _ _ _ _ _ _ _ ehi ehi']
  refine (Killed.add (Killed.add ?_ ?_) ?_)
  · -- the main term, by the row lemma and a hole clause
    set a0 : Fin (2 ^ m) := finFunctionFinEquiv a
    have hrow := killed_of_rowVanish E.A Prod.fst (excl_of_eval E)
      ((∏ b, Pj (p := p) i a b) * (∏ b, Pj i' a b) - X (i, a0) * X (i', a0)) ?_ ?_
    · have := hrow.add (hole_of_eval E hii a0)
      simpa using this
    · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · have := totalDegree_mul (∏ b, Pj (p := p) i a b) (∏ b, Pj i' a b); omega
      · have := totalDegree_mul (X (i, a0) : MvPolynomial (Var (2 ^ m)) (ZMod p)) (X (i', a0))
        simp only [totalDegree_X] at this; omega
    · intro x hx hr
      rw [map_sub, map_mul, map_mul, eval_prod_Pj hm x hx hr, eval_prod_Pj hm x hx hr]
      rw [eval_X, eval_X]; exact sub_self (x (i, a0) * x (i', a0))
  · refine eps_of_eval E i' _ ?_
    have := totalDegree_mul hi' (∏ b, Pj (p := p) i a b); omega
  · refine eps_of_eval E i _ ?_
    have := totalDegree_mul hi (∏ b, (Pj (p := p) i' a b + C (t b) * eps i')); omega

/-- The `WEval` of `FPHP` carried by a `PHPEval`. -/
def _root_.TheoremP.PHPEval.toWEval {N : ℕ} (E : PHPEval p N D) : WEval p (FPHP N) D where
  V := E.V
  U := E.U
  A := E.A
  nonzero := E.nonzero
  dim := E.dim
  sat := E.satisfiesW le_rfl

/-- **Lemma Y.** A `PHPEval` of `FPHP^{2^m+1}_{2^m}` through degree `D ≥ 2m + 1` gives an
evaluation of bit-PHP with clauses of width `2m`, through the same degree, on the same spaces. -/
def bitEval (E : PHPEval p (2 ^ m) D) (hm : 1 ≤ m) (hD : 2 * m + 1 ≤ D) :
    WEvalw p (bitPHP m) D (2 * m) :=
  WEvalw.pullback E.toWEval.toWw (2 * m) bitSubst (k := 1) (e := 2) (D' := D)
    (fun y => (totalDegree_finsetSum _ _).trans (Finset.sup_le fun _ _ => by simp [totalDegree_X]))
    (by omega)
    (fun y => rkill_sum_sq (A := E.A) (by omega) (fun x hx x' hx' hne => by
      simp only [bitSet, mem_map] at hx hx'
      obtain ⟨_, _, rfl⟩ := hx
      obtain ⟨_, _, rfl⟩ := hx'
      exact excl_of_eval E _ _ hne rfl))
    (by omega) (by omega)
    (by
      rintro C ⟨i, i', a, hii, rfl⟩
      exact Or.inl ⟨bitClause_card i i' a, killed_bitClause E hm hD hii a⟩)

end Main

end BitPHP

-- Legacy alternate theorem omitted from the endpoint-specific independent port.



















end TheoremP
