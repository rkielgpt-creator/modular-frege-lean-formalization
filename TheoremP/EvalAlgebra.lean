module

public import TheoremP.Matching
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.Data.Finsupp.Order

@[expose] public section

/-!
# Substituting edges of the board into polynomials (paper §6, the operators)

The paper evaluates a polynomial in the PHP variables by multiplying a representative in
the matching algebra `𝓜` by edges.  Here each variable `x` is sent to `g x`: either
`none` (the operator `0`) or `some G` with `G` a set of at most one edge (`G = ∅` is the
identity, `G = {e}` is multiplication by `x_e`).  Since `𝓜` is commutative and its edges
are idempotent, a monomial acts through the *set* of its variables:
`opT T` multiplies by all edges of `T` at once (`mulSet`).  `Φ g` is the resulting algebra
map `K[x] → End(𝓜)` (`AddMonoidAlgebra.lift`; the target is not commutative, but the
images commute).

* `Φ_raises`: `Φ g f` maps `A_s` into `A_{s+deg f}` and `R_s` into `R_{s+deg f}`
  (Lemma 3.1 iterated).
* `Φ_cube`: a polynomial vanishing on `{0,1}^σ` acts as `0` (Alon's Combinatorial
  Nullstellensatz, in Mathlib, and `x_e² = x_e`).

Written by the Lean thread "Formalize Theorem P's evaluation in Lean" (account 3), 21 Dec 2026.
-/

noncomputable section
open Classical Finset MvPolynomial

namespace TheoremP.Matching

variable {K : Type*} [CommRing K] {m n : ℕ}

lemma A_mono {s t : ℕ} (h : s ≤ t) : A K (m := m) (n := n) s ≤ A K t := by
  apply Submodule.span_mono
  rintro x ⟨M, hm, hc, rfl⟩
  exact ⟨M, hm, hc.trans h, rfl⟩

lemma xmul_mem_A (e : E m n) {s : ℕ} {x : Alg K m n} (hx : x ∈ A K s) :
    xmul K e x ∈ A K (s + 1) := by
  suffices h : Submodule.map (xmul K e) (A K s) ≤ A K (s + 1) from h ⟨x, hx, rfl⟩
  rw [A, Submodule.map_span_le]
  rintro _ ⟨M, hm, hc, rfl⟩
  rw [bas, xmul_single]
  split_ifs with h
  · exact Submodule.subset_span ⟨insert e M, h, (card_insert_le e M).trans (by omega), rfl⟩
  · exact Submodule.zero_mem _

/-- The relations of a matching of size `≤ s` lie in `A_{s+1}`. -/
lemma rho_mem_A {M : Finset (E m n)} (hm : IsMatching M) {s : ℕ} (hc : M.card ≤ s)
    (w : Vtx m n) : rho K M w ∈ A K (s + 1) := by
  have hM : bas K M ∈ A K s := Submodule.subset_span ⟨M, hm, hc, rfl⟩
  exact Submodule.sub_mem _ (A_mono (Nat.le_succ s) hM)
    (Submodule.sum_mem _ fun e _ => xmul_mem_A e hM)

lemma R_le_A (t : ℕ) : R K (m := m) (n := n) t ≤ A K t := by
  rw [R, Submodule.span_le]
  rintro _ ⟨M, w, hm, hc, _, rfl⟩
  have := rho_mem_A (K := K) hm (s := t - 1) (by omega) w
  rwa [show t - 1 + 1 = t by omega] at this

/-! ## Multiplication by a set of edges -/

/-- Multiplication by all edges of `G` (the identity when `G = ∅`). -/
def mulSet (G : Finset (E m n)) : Alg K m n →ₗ[K] Alg K m n :=
  if G = ∅ then LinearMap.id else
  Finsupp.linearCombination K
    (fun M => if IsMatching (M ∪ G) then Finsupp.single (M ∪ G) 1 else 0)

lemma mulSet_empty : mulSet (K := K) (∅ : Finset (E m n)) = LinearMap.id := by
  simp [mulSet]

lemma mulSet_single_ne {G : Finset (E m n)} (hG : G ≠ ∅) (M : Finset (E m n)) (k : K) :
    mulSet G (Finsupp.single M k) =
      if IsMatching (M ∪ G) then Finsupp.single (M ∪ G) k else 0 := by
  rw [mulSet, if_neg hG, Finsupp.linearCombination_single]
  split_ifs <;> simp

lemma mulSet_union (G G' : Finset (E m n)) :
    mulSet (K := K) G ∘ₗ mulSet G' = mulSet (G ∪ G') := by
  by_cases hG : G = ∅
  · subst hG; simp [mulSet_empty]
  by_cases hG' : G' = ∅
  · subst hG'; simp [mulSet_empty]
  have hGG : G ∪ G' ≠ ∅ := by
    intro h; exact hG (Finset.union_eq_empty.mp h).1
  apply Finsupp.lhom_ext
  intro M k
  simp only [LinearMap.comp_apply, mulSet_single_ne hG', mulSet_single_ne hGG]
  have hset : M ∪ G' ∪ G = M ∪ (G ∪ G') := by
    rw [Finset.union_assoc, Finset.union_comm G' G]
  by_cases h1 : IsMatching (M ∪ G')
  · rw [if_pos h1, mulSet_single_ne hG, hset]
  · rw [if_neg h1, map_zero, if_neg]
    intro h2; exact h1 (h2.mono (by
      intro x hx; rw [Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (Finset.mem_union_right _ hx)))

lemma mulSet_singleton (e : E m n) : mulSet (K := K) {e} = xmul K e := by
  apply Finsupp.lhom_ext
  intro M k
  rw [mulSet_single_ne (Finset.singleton_ne_empty e), xmul_single,
    show M ∪ {e} = insert e M by rw [Finset.union_comm]; rfl]

lemma mulSet_insert (e : E m n) (G : Finset (E m n)) :
    mulSet (K := K) (insert e G) = xmul K e ∘ₗ mulSet G := by
  rw [← mulSet_singleton, mulSet_union]; rfl

/-- An operator *raises the cap by `k`*: `A_s → A_{s+k}` and `R_s → R_{s+k}`. -/
def Raises (k : ℕ) (φ : Module.End K (Alg K m n)) : Prop :=
  ∀ s, ∀ x, (x ∈ A K s → φ x ∈ A K (s + k)) ∧ (x ∈ R K s → φ x ∈ R K (s + k))

lemma Raises.mono {k l : ℕ} {φ : Module.End K (Alg K m n)} (h : Raises k φ) (hkl : k ≤ l) :
    Raises l φ := fun s x =>
  ⟨fun hx => A_mono (by omega) ((h s x).1 hx), fun hx => R_mono (by omega) ((h s x).2 hx)⟩

lemma raises_id : Raises (K := K) (m := m) (n := n) 0 LinearMap.id :=
  fun _ _ => ⟨fun hx => hx, fun hx => hx⟩

lemma raises_zero (k : ℕ) : Raises (K := K) (m := m) (n := n) k 0 :=
  fun _ _ => ⟨fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _⟩

lemma raises_xmul (e : E m n) : Raises (K := K) 1 (xmul K e) :=
  fun _ _ => ⟨xmul_mem_A e, xmul_mem_R e⟩

lemma Raises.comp {k l : ℕ} {φ ψ : Module.End K (Alg K m n)} (hφ : Raises k φ)
    (hψ : Raises l ψ) : Raises (l + k) (φ ∘ₗ ψ) := fun s x =>
  ⟨fun hx => by
    have := (hφ (s + l) _).1 ((hψ s x).1 hx); rwa [Nat.add_assoc] at this,
   fun hx => by
    have := (hφ (s + l) _).2 ((hψ s x).2 hx); rwa [Nat.add_assoc] at this⟩

lemma Raises.add {k : ℕ} {φ ψ : Module.End K (Alg K m n)} (hφ : Raises k φ)
    (hψ : Raises k ψ) : Raises k (φ + ψ) := fun s x =>
  ⟨fun hx => Submodule.add_mem _ ((hφ s x).1 hx) ((hψ s x).1 hx),
   fun hx => Submodule.add_mem _ ((hφ s x).2 hx) ((hψ s x).2 hx)⟩

lemma Raises.smul {k : ℕ} {φ : Module.End K (Alg K m n)} (hφ : Raises k φ) (c : K) :
    Raises k (c • φ) := fun s x =>
  ⟨fun hx => Submodule.smul_mem _ c ((hφ s x).1 hx),
   fun hx => Submodule.smul_mem _ c ((hφ s x).2 hx)⟩

lemma raises_mulSet (G : Finset (E m n)) : Raises (K := K) G.card (mulSet G) := by
  induction G using Finset.induction_on with
  | empty => rw [mulSet_empty]; exact raises_id
  | insert e G he ih =>
    rw [mulSet_insert, Finset.card_insert_of_notMem he]
    exact (raises_xmul e).comp ih

/-! ## Substitutions and the algebra map `Φ` -/

variable {σ : Type*} [DecidableEq σ]

/-- The edges of a set of variables. -/
def edgesOf (g : σ → Option (Finset (E m n))) (T : Finset σ) : Finset (E m n) :=
  T.biUnion fun x => (g x).getD ∅

/-- A set of variables acts as `0` if one of them is killed, and otherwise by `mulSet`. -/
def opT (g : σ → Option (Finset (E m n))) (T : Finset σ) : Module.End K (Alg K m n) :=
  if ∃ x ∈ T, g x = none then 0 else mulSet (edgesOf g T)

lemma opT_empty (g : σ → Option (Finset (E m n))) : opT (K := K) g ∅ = 1 := by
  simp [opT, edgesOf, mulSet_empty]; rfl

lemma opT_union (g : σ → Option (Finset (E m n))) (T T' : Finset σ) :
    opT (K := K) g (T ∪ T') = opT g T * opT g T' := by
  unfold opT
  by_cases h : ∃ x ∈ T, g x = none
  · rw [if_pos h, if_pos (let ⟨x, hx, h⟩ := h; ⟨x, Finset.mem_union_left _ hx, h⟩), zero_mul]
  by_cases h' : ∃ x ∈ T', g x = none
  · rw [if_pos h', if_pos (let ⟨x, hx, h⟩ := h'; ⟨x, Finset.mem_union_right _ hx, h⟩),
      mul_zero]
  rw [if_neg h, if_neg h', if_neg]
  · rw [Module.End.mul_eq_comp, mulSet_union, edgesOf, edgesOf, edgesOf, Finset.union_biUnion]
  · rintro ⟨x, hx, hn⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · exact h ⟨x, hx, hn⟩
    · exact h' ⟨x, hx, hn⟩

/-- The monoid map on exponent vectors: a monomial acts through its support. -/
def opMon (g : σ → Option (Finset (E m n))) :
    Multiplicative (σ →₀ ℕ) →* Module.End K (Alg K m n) where
  toFun d := opT g (Multiplicative.toAdd d).support
  map_one' := by simp [opT_empty]
  map_mul' d d' := by
    simp only [toAdd_mul]
    rw [Finsupp.support_add_eq_union, opT_union]

/-- The algebra map `Φ g : K[σ] → End(𝓜)`. -/
def Φ (g : σ → Option (Finset (E m n))) : MvPolynomial σ K →ₐ[K] Module.End K (Alg K m n) :=
  AddMonoidAlgebra.lift K (Module.End K (Alg K m n)) (σ →₀ ℕ) (opMon g)

lemma Φ_monomial (g : σ → Option (Finset (E m n))) (d : σ →₀ ℕ) (c : K) :
    Φ g (monomial d c) = c • opT g d.support := by
  rw [Φ, monomial, AddMonoidAlgebra.lsingle_apply, AddMonoidAlgebra.lift_single]; rfl

lemma Φ_X (g : σ → Option (Finset (E m n))) (x : σ) : Φ (K := K) g (X x) = opT g {x} := by
  rw [X, Φ_monomial, one_smul, Finsupp.support_single_ne_zero _ one_ne_zero]


/-- `|supp d| ≤ deg d` for an exponent vector. -/
lemma card_support_le_sum (d : σ →₀ ℕ) : d.support.card ≤ d.sum fun _ e => e := by
  rw [Finsupp.sum, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)

/-- Each variable carries at most one edge. -/
def Unary (g : σ → Option (Finset (E m n))) : Prop := ∀ x G, g x = some G → G.card ≤ 1

lemma raises_opT {g : σ → Option (Finset (E m n))} (hg : Unary g) (T : Finset σ) :
    Raises (K := K) T.card (opT g T) := by
  unfold opT
  split_ifs with h
  · exact raises_zero _
  · refine (raises_mulSet _).mono ?_
    refine (Finset.card_biUnion_le).trans ?_
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun x hx => ?_
    cases hgx : g x with
    | none => exact absurd ⟨x, hx, hgx⟩ h
    | some G => simpa using hg x G hgx

lemma Raises.sum {k : ℕ} {ι : Type*} (s : Finset ι) (φ : ι → Module.End K (Alg K m n))
    (h : ∀ i ∈ s, Raises k (φ i)) : Raises k (∑ i ∈ s, φ i) := by
  induction s using Finset.induction_on with
  | empty => simpa using raises_zero (K := K) (m := m) (n := n) k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **Degree raising.** `Φ g f` maps `A_s → A_{s + deg f}` and `R_s → R_{s + deg f}`. -/
theorem Φ_raises {g : σ → Option (Finset (E m n))} (hg : Unary g) (f : MvPolynomial σ K) :
    Raises f.totalDegree (Φ g f) := by
  conv => arg 2; rw [f.as_sum]
  rw [map_sum]
  refine Raises.sum _ _ fun d hd => ?_
  rw [Φ_monomial]
  exact ((raises_opT hg _).smul _).mono
    ((card_support_le_sum d).trans (le_totalDegree hd))

/-- `Φ` of a polynomial of degree `≤ k`, as the set of polynomials (a submodule). -/
lemma opT_idem (g : σ → Option (Finset (E m n))) (x : σ) :
    opT (K := K) g {x} * opT g {x} = opT g {x} := by
  rw [← opT_union, Finset.union_self]

/-- **Boolean cube.** A polynomial vanishing on `{0,1}^σ` acts as `0`. -/
theorem Φ_cube {F : Type*} [Field F] [Finite σ] (g : σ → Option (Finset (E m n)))
    (f : MvPolynomial σ F)
    (hf : ∀ x : σ → F, (∀ i, x i * x i = x i) → eval x f = 0) : Φ g f = 0 := by
  obtain ⟨h, -, hfh⟩ := combinatorial_nullstellensatz_exists_linearCombination
    (fun _ => ({0, 1} : Finset F)) (fun _ => by simp) f (fun x hx => hf x fun i => by
      rcases Finset.mem_insert.mp (hx i) with h0 | h1
      · rw [h0, mul_zero]
      · rw [Finset.mem_singleton.mp h1, mul_one])
  have hP : ∀ i, Φ g (∏ r ∈ ({0, 1} : Finset F), (X i - C r)) = 0 := by
    intro i
    rw [Finset.prod_pair zero_ne_one, C_0, C_1, sub_zero, map_mul, map_sub, map_one, Φ_X]
    have hi := opT_idem (K := F) g i
    apply LinearMap.ext; intro v
    have := congrArg (fun φ => φ v) hi
    simp only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub,
      LinearMap.zero_apply] at this ⊢
    rw [this, sub_self]
  rw [hfh, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [smul_eq_mul, map_mul, hP, mul_zero]

end TheoremP.Matching
