module

public import TheoremP.D9SeedChange
public import TheoremP.GradedUnionLaw

@[expose] public section

/-!
# The union law for the gate polynomials, with the subset inversion at Boolean points

Prior art checked (22 Dec, 21:50 UTC): `GradedUnionLaw.c_union_level` / `union_low` /
`sum_union_low` / `g_union` (account 3's stronger-exponent thread) assume
`X (V ∪ W) = X V * X W` exactly and a hypothesis `hu` without an `X_U` factor.  For
`X T = rename x (mon T)` the first fails when `V`, `W` overlap (`X_e² ≠ X_e`), and the stage
trees give `hu` only under `X_U`.  Nothing on main or on the port branches handles either.

Here `X` is only multiplicative **at Boolean points** (`BoolMul`), which `mon` is
(`boolMul_mon`), and `hu` is assumed under `X_U`.  Every difference this makes is a polynomial
vanishing at all Boolean points, hence `≡ 0` at every level (`ZeroAt.cube`).
* `second_cube`: `X_T·Σ_V ±(f V)(g V) ≡ Σ_{V∪W=T} c_f(V) c_g(W)`.
* `c_union_cube`, `union_low_cube`, `sum_union_low_cube`, `g_union_cube`: the four statements
  of `GradedUnionLaw` with these hypotheses; proofs follow that file.

Written by the thread "Check the research companion against the repo" (account 3),
22 Dec 2026.  Trust: F once built.  HELD, H10.
-/
set_option linter.unusedSectionVars false
noncomputable section
namespace TheoremP.Graded
open RankApprox ModFrege MvPolynomial Module Finset TheoremP.SubsetInversion
variable {p : ℕ} [Fact p.Prime] {σ V ι : Type} [AddCommGroup V] [Module (ZMod p) V]
  [DecidableEq ι] {E : System p σ V} {v : V} {X : Finset ι → Poly p σ}

/-- `X` is multiplicative for unions at every Boolean point. -/
def BoolMul (X : Finset ι → Poly p σ) : Prop :=
  ∀ u : σ → ZMod p, (∀ s, u s * u s = u s) → ∀ V W,
    eval u (X (V ∪ W)) = eval u (X V) * eval u (X W)

lemma eval_c (u : σ → ZMod p) (f : Finset ι → Poly p σ) (T : Finset ι) :
    eval u (c X f T) = c (fun T => eval u (X T)) (fun U => eval u (f U)) T := by
  simp only [c, map_mul, map_sum, map_pow, map_neg, map_one]

/-- **Second inversion at Boolean points.** -/
theorem second_cube (hX : BoolMul X) (f g : Finset ι → Poly p σ) (T : Finset ι) {L : ℕ} :
    ZeroAt E v L (X T * ∑ W ∈ T.powerset, (-1 : Poly p σ) ^ (T.card - W.card) * (f W * g W) -
      ∑ q ∈ (T.powerset ×ˢ T.powerset).filter (fun q => q.1 ∪ q.2 = T),
        c X f q.1 * c X g q.2) := by
  refine ZeroAt.cube fun u hu => ?_
  have h := second_inversion (R := ZMod p) (X := fun T => eval u (X T)) (hX u hu)
    (fun U => eval u (f U)) (fun U => eval u (g U)) T
  simp only [map_sub, map_mul, map_sum, map_pow, map_neg, map_one, eval_c]
  rw [h, sub_self]

/-- `X_T X_U ≡ X_T` for `U ⊆ T`, at Boolean points. -/
lemma sub_cube (hX : BoolMul X) {U T : Finset ι} (hU : U ⊆ T) (y : Poly p σ) {L : ℕ} :
    ZeroAt E v L (X T * (X U * y) - X T * y) := by
  refine ZeroAt.cube fun u hu => ?_
  have h := hX u hu T U
  rw [union_eq_left.mpr hU] at h
  simp only [map_sub, map_mul]
  rw [← mul_assoc, ← h, sub_self]

/-- **The union law on the coefficients**, with `hu` under `X_U` and `X` Boolean-multiplicative. -/
theorem c_union_cube (hX : BoolMul X)
    (hdeg : ∀ T, (X T).totalDegree ≤ T.card) {f g u : Finset ι → Poly p σ} {T : Finset ι}
    {ℓ : ℕ} (hu : ∀ U ⊆ T, ZeroAt E v ℓ (X U * (u U - (f U + g U - f U * g U)))) :
    ZeroAt E v (ℓ + T.card) (c X u T - (c X f T + c X g T -
      ∑ q ∈ (T.powerset ×ˢ T.powerset).filter (fun q => q.1 ∪ q.2 = T),
        c X f q.1 * c X g q.2)) := by
  have h1 : ZeroAt E v (ℓ + T.card) (∑ U ∈ T.powerset,
      (-1 : Poly p σ) ^ (T.card - U.card) * (X T * (X U * (u U - (f U + g U - f U * g U))))) :=
    ZeroAt.sum fun U hU => by
      have k1 : ZeroAt E v (ℓ + T.card) (X T * (X U * (u U - (f U + g U - f U * g U)))) :=
        (hu U (mem_powerset.mp hU)).left (hdeg T) le_rfl
      exact k1.left (a := 0) (sign_degree _) (by omega)
  have h2 : ZeroAt E v (ℓ + T.card) (∑ U ∈ T.powerset,
      (-1 : Poly p σ) ^ (T.card - U.card) * (X T * (X U * (u U - (f U + g U - f U * g U))) -
        X T * (u U - (f U + g U - f U * g U)))) :=
    ZeroAt.sum fun U hU => (sub_cube (L := ℓ + T.card) hX (mem_powerset.mp hU) _).left (a := 0) (sign_degree _)
      (by omega)
  have h3 := second_cube (E := E) (v := v) (L := ℓ + T.card) hX f g T
  generalize ∑ q ∈ (T.powerset ×ˢ T.powerset).filter (fun q => q.1 ∪ q.2 = T),
      c X f q.1 * c X g q.2 = P at h3 ⊢
  have e : c X u T - (c X f T + c X g T - P) =
      (∑ U ∈ T.powerset, (-1 : Poly p σ) ^ (T.card - U.card) *
        (X T * (X U * (u U - (f U + g U - f U * g U))))) -
      (∑ U ∈ T.powerset, (-1 : Poly p σ) ^ (T.card - U.card) *
        (X T * (X U * (u U - (f U + g U - f U * g U))) -
          X T * (u U - (f U + g U - f U * g U)))) -
      (X T * ∑ W ∈ T.powerset, (-1 : Poly p σ) ^ (T.card - W.card) * (f W * g W) - P) := by
    simp only [c, mul_sum, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
    have r : ∀ (a b y : Poly p σ), a * (b * y) = b * (a * y) := fun a b y => by ring
    simp only [r (X T)]
    ring
  rw [e]
  exact (h1.sub h2).sub h3

/-- **The union law for the low replacements.**  If `u ≡ f + g - f g` at level `ℓ` on every
subset of `T`, and `c ≡ a` at level `ℓ'` for the three families on every subset of `T`,
with degrees at most `δ`, then
`a_u(T) ≡ a_f(T) + a_g(T) - ∑_{E ∪ E' = T} a_f(E) a_g(E')` at level `L`. -/
theorem union_low_cube (hX : BoolMul X)
    (hdeg : ∀ T, (X T).totalDegree ≤ T.card) {f g u af ag au : Finset ι → Poly p σ}
    {T : Finset ι} {ℓ ℓ' δ L : ℕ}
    (hu : ∀ U ⊆ T, ZeroAt E v ℓ (X U * (u U - (f U + g U - f U * g U))))
    (hf : ∀ U ⊆ T, ZeroAt E v ℓ' (c X f U - af U))
    (hg : ∀ U ⊆ T, ZeroAt E v ℓ' (c X g U - ag U))
    (hau : ZeroAt E v ℓ' (c X u T - au T))
    (dg : ∀ U ⊆ T, (c X g U).totalDegree ≤ δ) (df : ∀ U ⊆ T, (af U).totalDegree ≤ δ)
    (hL1 : ℓ + T.card ≤ L) (hL2 : ℓ' + δ ≤ L) :
    ZeroAt E v L (au T - (af T + ag T -
      ∑ q ∈ (T.powerset ×ˢ T.powerset).filter (fun q => q.1 ∪ q.2 = T),
        af q.1 * ag q.2)) := by
  have h0 := (c_union_cube hX hdeg hu).up hL1
  have hle : ℓ' ≤ L := (Nat.le_add_right _ _).trans hL2
  have hprod : ZeroAt E v L
      (∑ q ∈ (T.powerset ×ˢ T.powerset).filter (fun q => q.1 ∪ q.2 = T),
        (c X f q.1 * c X g q.2 - af q.1 * ag q.2)) := by
    refine ZeroAt.sum fun q hq => ?_
    rw [mem_filter, mem_product, mem_powerset, mem_powerset] at hq
    exact (mul_replace (hf _ hq.1.1) (hg _ hq.1.2) (dg _ hq.1.2) (df _ hq.1.1)).up hL2
  have hT : T ⊆ T := Finset.Subset.refl T
  have h1 := ((hf T hT).up hle).add ((hg T hT).up hle)
  have h2 := (h0.sub (hau.up hle)).add (h1.sub hprod)
  have e : c X u T - (c X f T + c X g T -
        ∑ q ∈ (T.powerset ×ˢ T.powerset).filter (fun q => q.1 ∪ q.2 = T),
          c X f q.1 * c X g q.2) - (c X u T - au T) +
      (c X f T - af T + (c X g T - ag T) -
        ∑ q ∈ (T.powerset ×ˢ T.powerset).filter (fun q => q.1 ∪ q.2 = T),
          (c X f q.1 * c X g q.2 - af q.1 * ag q.2)) =
      au T - (af T + ag T -
        ∑ q ∈ (T.powerset ×ˢ T.powerset).filter (fun q => q.1 ∪ q.2 = T),
          af q.1 * ag q.2) := by
    rw [sum_sub_distrib]; ring
  rwa [e] at h2

/-- The union law for the low polynomials, summed over a family of sets. -/
theorem sum_union_low_cube (hX : BoolMul X)
    (hdeg : ∀ T, (X T).totalDegree ≤ T.card) {f g u af ag au : Finset ι → Poly p σ}
    (𝒯 : Finset (Finset ι)) {ℓ ℓ' δ L : ℕ}
    (hu : ∀ T ∈ 𝒯, ∀ U ⊆ T, ZeroAt E v ℓ (X U * (u U - (f U + g U - f U * g U))))
    (hf : ∀ T ∈ 𝒯, ∀ U ⊆ T, ZeroAt E v ℓ' (c X f U - af U))
    (hg : ∀ T ∈ 𝒯, ∀ U ⊆ T, ZeroAt E v ℓ' (c X g U - ag U))
    (hau : ∀ T ∈ 𝒯, ZeroAt E v ℓ' (c X u T - au T))
    (dg : ∀ T ∈ 𝒯, ∀ U ⊆ T, (c X g U).totalDegree ≤ δ)
    (df : ∀ T ∈ 𝒯, ∀ U ⊆ T, (af U).totalDegree ≤ δ)
    (hL1 : ∀ T ∈ 𝒯, ℓ + T.card ≤ L) (hL2 : ℓ' + δ ≤ L) :
    ZeroAt E v L (∑ T ∈ 𝒯, au T - (∑ T ∈ 𝒯, af T + ∑ T ∈ 𝒯, ag T -
      ∑ T ∈ 𝒯, ∑ q ∈ (T.powerset ×ˢ T.powerset).filter (fun q => q.1 ∪ q.2 = T),
        af q.1 * ag q.2)) := by
  rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  exact ZeroAt.sum fun T hT => union_low_cube hX hdeg (hu T hT) (hf T hT) (hg T hT) (hau T hT)
    (dg T hT) (df T hT) (hL1 T hT) hL2

/-- **The union law for the low polynomials** `g_x = ∑_{E ∈ 𝒟} a_x(E)`:
`g_u ≡ g_f + g_g - g_f * g_g`.  `𝒟` is the family of small sets, `𝒯 ⊇ 𝒟` the family of
sets where the tree identities hold; the `a`'s vanish outside `𝒟`, and a product
`a_f(E) a_g(E')` whose union is not in `𝒯` is `≡ 0`. -/
theorem g_union_cube (hX : BoolMul X)
    (hdeg : ∀ T, (X T).totalDegree ≤ T.card) {f g u af ag au : Finset ι → Poly p σ}
    (𝒟 𝒯 : Finset (Finset ι)) (hsub : 𝒟 ⊆ 𝒯) {ℓ ℓ' δ L : ℕ}
    (hu : ∀ T ∈ 𝒯, ∀ U ⊆ T, ZeroAt E v ℓ (X U * (u U - (f U + g U - f U * g U))))
    (hf : ∀ T ∈ 𝒯, ∀ U ⊆ T, ZeroAt E v ℓ' (c X f U - af U))
    (hg : ∀ T ∈ 𝒯, ∀ U ⊆ T, ZeroAt E v ℓ' (c X g U - ag U))
    (hau : ∀ T ∈ 𝒯, ZeroAt E v ℓ' (c X u T - au T))
    (dg : ∀ T ∈ 𝒯, ∀ U ⊆ T, (c X g U).totalDegree ≤ δ)
    (df : ∀ T ∈ 𝒯, ∀ U ⊆ T, (af U).totalDegree ≤ δ)
    (hL1 : ∀ T ∈ 𝒯, ℓ + T.card ≤ L) (hL2 : ℓ' + δ ≤ L)
    (zf : ∀ A, A ∉ 𝒟 → af A = 0) (zg : ∀ A, A ∉ 𝒟 → ag A = 0) (zu : ∀ A, A ∉ 𝒟 → au A = 0)
    (hout : ∀ A ∈ 𝒟, ∀ B ∈ 𝒟, A ∪ B ∉ 𝒯 → ZeroAt E v L (af A * ag B)) :
    ZeroAt E v L (∑ A ∈ 𝒟, au A -
      (∑ A ∈ 𝒟, af A + ∑ A ∈ 𝒟, ag A - (∑ A ∈ 𝒟, af A) * ∑ A ∈ 𝒟, ag A)) := by
  have h0 := sum_union_low_cube hX hdeg 𝒯 hu hf hg hau dg df hL1 hL2
  rw [regroup 𝒟 𝒯 (fun A B => af A * ag B) (by
      rintro A B (h | h)
      · simp [zf A h]
      · simp [zg B h]),
    ← sum_subset hsub (fun A _ h => zu A h), ← sum_subset hsub (fun A _ h => zf A h),
    ← sum_subset hsub (fun A _ h => zg A h)] at h0
  have hsplit : (∑ A ∈ 𝒟, af A) * ∑ A ∈ 𝒟, ag A =
      ∑ q ∈ (𝒟 ×ˢ 𝒟).filter (fun q => q.1 ∪ q.2 ∈ 𝒯), af q.1 * ag q.2 +
      ∑ q ∈ (𝒟 ×ˢ 𝒟).filter (fun q => ¬ q.1 ∪ q.2 ∈ 𝒯), af q.1 * ag q.2 := by
    rw [sum_filter_add_sum_filter_not, sum_mul_sum, sum_product]
  have hrest : ZeroAt E v L
      (∑ q ∈ (𝒟 ×ˢ 𝒟).filter (fun q => ¬ q.1 ∪ q.2 ∈ 𝒯), af q.1 * ag q.2) := by
    refine ZeroAt.sum fun q hq => ?_
    rw [mem_filter, mem_product] at hq
    exact hout _ hq.1.1 _ hq.1.2 hq.2
  have h1 := h0.add hrest
  rw [hsplit]
  have e : ∀ a b c s1 s2 : Poly p σ, a - (b + c - s1) + s2 = a - (b + c - (s1 + s2)) := by
    intros; ring
  rwa [e] at h1

end TheoremP.Graded

namespace TheoremP.Graded
open RankApprox ModFrege MvPolynomial Module Finset TheoremP.SubsetInversion
variable {p : ℕ} [Fact p.Prime] {σ ι : Type} [DecidableEq ι] {X : Finset ι → Poly p σ}

lemma c_degree (hdeg : ∀ T, (X T).totalDegree ≤ T.card) {f : Finset ι → Poly p σ}
    {T : Finset ι} {D : ℕ} (hf : ∀ U ⊆ T, (f U).totalDegree ≤ D) :
    (c X f T).totalDegree ≤ T.card + D := by
  unfold c
  refine deg_mul_le (hdeg T) ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun U hU => ?_))
  simpa using deg_mul_le (sign_degree (p := p) (σ := σ) _) (hf U (mem_powerset.mp hU))

end TheoremP.Graded

namespace TheoremP.Mobius.Leaves
open Finset MvPolynomial Matching Classical ModFrege Stage Graded TheoremP.SubsetInversion
variable {m n p : ℕ} [Fact p.Prime]
  {σ : Type} {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ} {v : Alg (ZMod p) m n}

/-- The renamed edge monomials are multiplicative at Boolean points. -/
lemma boolMul_mon (x : E m n → σ) :
    BoolMul (fun T : Finset (E m n) => rename x (mon (K := ZMod p) T)) := by
  intro u hu Vs W
  simp only [mon, map_prod, rename_X, eval_X]
  have hI : (∏ e ∈ Vs ∩ W, u (x e)) * (∏ e ∈ Vs ∩ W, u (x e)) = ∏ e ∈ Vs ∩ W, u (x e) := by
    rw [← prod_mul_distrib]; exact prod_congr rfl fun e _ => hu _
  rw [← prod_union_inter, ← prod_sdiff (inter_subset_union : Vs ∩ W ⊆ Vs ∪ W), mul_assoc, hI]

lemma mon_rename_degree (x : E m n → σ) (T : Finset (E m n)) :
    (rename x (mon (K := ZMod p) T)).totalDegree ≤ T.card :=
  (totalDegree_rename_le _ _).trans (mon_degree _)

variable (k : ℕ) (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))

/-- The small seeds: matchings of size `< k`. -/
def small : Finset (Finset (E m n)) :=
  (univ : Finset (Finset (E m n))).filter fun A => IsMatching A ∧ A.card < k

/-- The seed-free tree output `f̃_F(U) = f_F(U, U)` (`stage_seed`). -/
def fT (x : E m n → σ) (fam : List (Term m n)) (U : Finset (E m n)) : Poly p σ :=
  rename x (wlsum (TTree.mcut k) anySuccess 1 (root U U k fam query sat))

/-- The coefficient of the prefix gate at a small seed (zero elsewhere). -/
def aG (x : E m n → σ) (fam : List (Term m n)) (A : Finset (E m n)) : Poly p σ :=
  if A ∈ small k then c (fun T => rename x (mon (K := ZMod p) T)) (fT (p := p) k query sat x fam) A
  else 0

lemma small_sub {T U : Finset (E m n)} (hT : T ∈ small k) (hU : U ⊆ T) : U ∈ small k := by
  simp only [small, mem_filter, mem_univ, true_and] at hT ⊢
  exact ⟨hT.1.mono hU, (card_le_card hU).trans_lt hT.2⟩

/-- **The union law for the prefix gate polynomials** `g_F = Σ_{A small} a_F(A)`:
`g_{F++G} ≡ g_F + g_G − g_F·g_G` at level `L`, from the tree union identity at each small
seed.  Hypotheses: H2 on the global families of every small seed, `hout` (products of
coefficients whose union is not a small matching), numerics. -/
theorem gate_union (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0)
    (F G : List (Term m n)) {a cC H L : ℕ}
    (hc : ∀ J ∈ F ++ G, J.C.card ≤ cC) (fit : 2 * (k + cC) + k ≤ a)
    (h1 : 1 ≤ H) (hkH : k ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H) (fitH : k + 2 * (k + H) ≤ a)
    (hL1 : a + 2 * k + k ≤ L) (hL2 : 2 * k ≤ L)
    (hF : ∀ fam ∈ [F, G, F ++ G], ∀ U ∈ small k, ∀ T ∈ globalFamily U U k fam query sat,
      ZeroAt S v (2 * T.card) (rename x (mon (K := ZMod p) T)))
    (hout : ∀ A ∈ small k, ∀ B ∈ small k, A ∪ B ∉ small k →
      ZeroAt S v L (aG (p := p) k query sat x F A * aG k query sat x G B)) :
    ZeroAt S v L (∑ A ∈ small k, aG (p := p) k query sat x (F ++ G) A -
      (∑ A ∈ small k, aG k query sat x F A + ∑ A ∈ small k, aG k query sat x G A -
        (∑ A ∈ small k, aG k query sat x F A) * ∑ A ∈ small k, aG k query sat x G A)) := by
  set X : Finset (E m n) → Poly p σ := fun T => rename x (mon (K := ZMod p) T)
  have hcard : ∀ U ∈ small (m := m) (n := n) k, U.card < k := fun U hU => by
    simp only [small, mem_filter, mem_univ, true_and] at hU; exact hU.2
  have dfT : ∀ fam U, (fT (p := p) k query sat x fam U).totalDegree ≤ k := fun fam U =>
    wlsum_degree _ x _ _ (root_deg_rename U U k fam query sat)
  have dc : ∀ fam, ∀ T ∈ small k, ∀ U ⊆ T,
      (c X (fT (p := p) k query sat x fam) U).totalDegree ≤ 2 * k := fun fam T hT U hU =>
    (c_degree (mon_rename_degree x) fun _ _ => dfT fam _).trans
      (by have := hcard U (small_sub k hT hU); omega)
  have exact0 : ∀ fam, ∀ T ∈ small k, ∀ U ⊆ T, ZeroAt S v 0
      (c X (fT (p := p) k query sat x fam) U - aG k query sat x fam U) := fun fam T hT U hU => by
    simp only [aG, if_pos (small_sub k hT hU)]; exact ZeroAt.cube (by intro u _; simp [X])
  refine g_union_cube (boolMul_mon x) (mon_rename_degree x) (small k) (small k) subset_rfl
    (ℓ := a + 2 * k) (ℓ' := 0) (δ := 2 * k) ?_ (exact0 F) (exact0 G)
    (fun T hT => exact0 (F ++ G) T hT T subset_rfl) (dc G) ?_
    (fun T hT => by have := hcard T hT; omega) (by omega) ?_ ?_ ?_ hout
  · intro T hT U hU
    have hUs := small_sub k hT hU
    exact stage_union_H2 hx Bd hv (subset_refl U) k F G query sat
      (mon_rename_degree x U |>.trans (hcard U hUs).le) hc fit h1
      ((hcard U hUs).le.trans hkH) hsat hquery fitH
      (hF F (by simp) U hUs) (hF G (by simp) U hUs) (hF (F ++ G) (by simp) U hUs)
  · intro T hT U hU
    simp only [aG, if_pos (small_sub k hT hU)]; exact dc F T hT U hU
  · intro A hA; simp [aG, hA]
  · intro A hA; simp [aG, hA]
  · intro A hA; simp [aG, hA]

end TheoremP.Mobius.Leaves
