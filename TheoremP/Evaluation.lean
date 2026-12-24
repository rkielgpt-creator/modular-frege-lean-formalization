module

public import TheoremP.Layers
public import TheoremP.PHP
public import TheoremP.EvalAlgebra
public import TheoremP.Section
public import TheoremP.EvalNumbers
public import TheoremP.CapsProof

@[expose] public section

/-!
# The local evaluation for PHP and FPHP (paper §§5–7; notes PHP-ODD §§4–6)

`PHPEval p N D` is what paper Proposition 6.2 produces: a finite-dimensional `F_p`-space
`V`, a subspace `U` with `dim V ≤ 2 dim U`, and Xiao's degree-`D` `Action` (his
Definition 3.1, `RankApprox.Action`) on the variables of `PHP^{N+1}_N`, such that the
width-2 hole and functional clauses are killed on `U` (C2) and every pigeon satisfies
the linear totality `(∑_a X_{i,a} − 1)ξ = 0` on `U` (LT).

* `PHPEval.satisfiesW`: such an evaluation satisfies Proposition W's hypothesis
  for every CNF inside `FPHP N`.
* `core` (paper §6, Lemma 6.1 and Proposition 6.2): on the `(n+B) × n` board, put
  `M = K + D`, `V = Q_M`, `U₀ = I_{K,M}`, and a section `σ` of `A_M → Q_M` along the flag
  `σ(I_{s,M}) ⊆ A_s` (`exists_flag_section`).  A polynomial `f` acts on `V` by
  `v ↦ P[Φ(f) σ(v)]_M`, where `Φ` substitutes edges for the live variables, `1`/`0` for
  the reserved ones (`subst`), and `P` projects `𝓜/R_M` onto `V`.  `U ⊆ U₀` is cut out by
  the corrections `E_T` (`T` a set of at most `D` variables), each of rank at most
  `dim ker ι_s`.  If the cap bounds leave `dim V ≤ 2 dim U` and `U ≠ 0`, the result is a
  `PHPEval`.
  The paper defines operators `T_e` on `I_{M−1,M}` first and then evaluates words; here the
  polynomial is evaluated in one step, which is the same map on `U` by Lemma 6.1 and
  avoids non-commuting products.  Xiao's (E2) (`mul`) is Lemma 6.1; his Boolean law
  (`cube`) follows from `x_e² = x_e` by the Combinatorial Nullstellensatz (`Φ_cube`).
* `evaluation` (paper §7 with §§5–6): for `γ < 1/10` and large `N` there is one with
  `D = ⌊N^γ⌋`, from the caps (Izgarshev §6 = paper Prop. 5.3), proved as `caps_of_cited`
  and the asymptotics `eventually_numbers`.

Written by the Lean thread "Formalize Theorem P in Lean" (account 3) (structure and
`satisfiesW`) and the Lean thread "Formalize Theorem P's evaluation in Lean" (account 3)
(everything else), 21 Dec 2026.
-/

noncomputable section
namespace TheoremP
open ModFrege RankApprox MvPolynomial Module Classical Matching Finset

/-! ## The assignment for `PHP^{N+1}_N` (paper §6) -/

section Subst
variable {N n B : ℕ}

/-- Live pigeons `i ≤ n` use row `i` of the `(n+B) × n` board: `x_{i,a} ↦ x_{(i,a)}` for
`a < n` and `0` for `a ≥ n`.  A reserved pigeon `i > n` gets the hole `i − 1`:
`x_{i,i−1} ↦ 1` and `x_{i,a} ↦ 0` otherwise. -/
def subst (hB : 1 ≤ B) (x : Var N) : Option (Finset (E (n + B) n)) :=
  if h : x.1.val ≤ n then
    (if h' : x.2.val < n then some {(⟨x.1.val, by omega⟩, ⟨x.2.val, h'⟩)} else none)
  else (if x.2.val + 1 = x.1.val then some ∅ else none)

lemma subst_unary (hB : 1 ≤ B) : Unary (subst (N := N) (n := n) hB) := by
  intro x G hx
  unfold subst at hx
  split_ifs at hx <;> (try cases hx) <;> simp

variable {K : Type*} [CommRing K]

lemma opT_none {σ : Type*} {g : σ → Option (Finset (E (n + B) n))} {T : Finset σ} {x : σ}
    (hx : x ∈ T) (hg : g x = none) : opT (K := K) g T = 0 := by
  unfold opT; rw [if_pos ⟨x, hx, hg⟩]

lemma mulSet_conflict {G : Finset (E (n + B) n)} {e f : E (n + B) n} (he : e ∈ G) (hf : f ∈ G)
    (hne : e ≠ f) (hc : e.1 = f.1 ∨ e.2 = f.2) : mulSet (K := K) G = 0 := by
  have hG : G ≠ ∅ := Finset.ne_empty_of_mem he
  apply Finsupp.lhom_ext
  intro M k
  rw [mulSet_single_ne hG, if_neg, LinearMap.zero_apply]
  intro hm
  rcases hc with hc | hc
  · exact not_matching_of_at (w := .inl e.1) (Finset.mem_union_right _ he)
      (Finset.mem_union_right _ hf) rfl hc.symm hne hm
  · exact not_matching_of_at (w := .inr e.2) (Finset.mem_union_right _ he)
      (Finset.mem_union_right _ hf) rfl hc.symm hne hm

lemma subst_live {hB : 1 ≤ B} {i : Fin (N + 1)} {a : Fin N} (hi : i.val ≤ n) (ha : a.val < n) :
    subst (n := n) hB (i, a) = some {(⟨i.val, by omega⟩, ⟨a.val, ha⟩)} := by
  simp [subst, hi, ha]

lemma subst_live_ge {hB : 1 ≤ B} {i : Fin (N + 1)} {a : Fin N} (hi : i.val ≤ n)
    (ha : ¬ a.val < n) : subst (n := n) hB (i, a) = none := by
  simp [subst, hi, ha]

lemma subst_res {hB : 1 ≤ B} {i : Fin (N + 1)} {a : Fin N} (hi : ¬ i.val ≤ n)
    (ha : a.val + 1 = i.val) : subst (n := n) hB (i, a) = some ∅ := by
  simp [subst, hi, ha]

lemma subst_res_ne {hB : 1 ≤ B} {i : Fin (N + 1)} {a : Fin N} (hi : ¬ i.val ≤ n)
    (ha : a.val + 1 ≠ i.val) : subst (n := n) hB (i, a) = none := by
  simp [subst, hi, ha]

/-- Two variables whose images conflict, or one of which is killed, multiply to `0`. -/
lemma Φ_XX_zero (hB : 1 ≤ B) {x y : Var N}
    (h : subst (n := n) hB x = none ∨ subst (n := n) hB y = none ∨
      ∃ e f, subst (n := n) hB x = some {e} ∧ subst hB y = some {f} ∧ e ≠ f ∧
        (e.1 = f.1 ∨ e.2 = f.2)) :
    Φ (K := K) (subst (n := n) hB) (X x * X y) = 0 := by
  rw [map_mul, Φ_X, Φ_X, ← opT_union]
  rcases h with h | h | ⟨e, f, hx, hy, hne, hc⟩
  · exact opT_none (Finset.mem_union_left _ (Finset.mem_singleton_self x)) h
  · exact opT_none (Finset.mem_union_right _ (Finset.mem_singleton_self y)) h
  · unfold opT
    rw [if_neg]
    · refine mulSet_conflict (e := e) (f := f) ?_ ?_ hne hc
      · exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_union_left _ (Finset.mem_singleton_self x),
          by rw [hx]; exact Finset.mem_singleton_self e⟩
      · exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_union_right _ (Finset.mem_singleton_self y),
          by rw [hy]; exact Finset.mem_singleton_self f⟩
    · rintro ⟨z, hz, hzn⟩
      rcases Finset.mem_union.mp hz with hz | hz <;> rw [Finset.mem_singleton.mp hz] at hzn <;>
        simp_all

lemma violation_negPair {x y : Var N} (hxy : x ≠ y) (p : ℕ) :
    violation p (negPair x y) = X x * X y := by
  have hne : ((x, false) : Lit (Var N)) ∉ ({(y, false)} : Finset (Lit (Var N))) := by simp [hxy]
  unfold violation negPair
  rw [Finset.prod_insert hne, Finset.prod_singleton]
  simp [litVal]

/-- The narrow clauses act as `0`. -/
theorem Φ_narrow (hB : 1 ≤ B) (p : ℕ) [Fact p.Prime] {C : Finset (Lit (Var N))}
    (hC : C ∈ holeClauses N ∪ functionalClauses N) :
    Φ (K := ZMod p) (subst (n := n) hB) (violation p C) = 0 := by
  rcases hC with ⟨i, i', a, hii, rfl⟩ | ⟨i, a, a', haa, rfl⟩
  · rw [violation_negPair (by simp [hii])]
    apply Φ_XX_zero
    have hv : i.val ≠ i'.val := fun h => hii (Fin.ext h)
    by_cases ha : a.val < n
    · by_cases hi : i.val ≤ n
      · by_cases hi' : i'.val ≤ n
        · right; right
          refine ⟨_, _, subst_live hi ha, subst_live hi' ha, ?_, Or.inr rfl⟩
          intro h; apply hv; simpa using congrArg (fun e => e.1.val) h
        · right; left; exact subst_res_ne hi' (by omega)
      · left; exact subst_res_ne hi (by omega)
    · by_cases hi : i.val ≤ n
      · left; exact subst_live_ge hi ha
      · by_cases hi' : i'.val ≤ n
        · right; left; exact subst_live_ge hi' ha
        · by_cases h1 : a.val + 1 = i.val
          · right; left; exact subst_res_ne hi' (by omega)
          · left; exact subst_res_ne hi h1
  · rw [violation_negPair (by simp [haa])]
    apply Φ_XX_zero
    have hv : a.val ≠ a'.val := fun h => haa (Fin.ext h)
    by_cases hi : i.val ≤ n
    · by_cases ha : a.val < n
      · by_cases ha' : a'.val < n
        · right; right
          refine ⟨_, _, subst_live hi ha, subst_live hi ha', ?_, Or.inl rfl⟩
          intro h; apply hv; simpa using congrArg (fun e => e.2.val) h
        · right; left; exact subst_live_ge hi ha'
      · left; exact subst_live_ge hi ha
    · by_cases h1 : a.val + 1 = i.val
      · right; left; exact subst_res_ne hi (by omega)
      · left; exact subst_res_ne hi h1


lemma opT_some {σ : Type*} [DecidableEq σ] {g : σ → Option (Finset (E (n + B) n))} {x : σ}
    {G : Finset (E (n + B) n)} (hg : g x = some G) : opT (K := K) g {x} = mulSet G := by
  unfold opT
  rw [if_neg (by rintro ⟨z, hz, hzn⟩; rw [Finset.mem_singleton.mp hz] at hzn; simp_all)]
  congr 1
  simp [edgesOf, hg]

/-- Row (or column) totality in the matching algebra: `∑_{e at w} x_e y − y ∈ R_{s+1}` for
`y ∈ A_s` (paper Prop. 6.2: `∑_a x_{(i,a)} M − M = −ρ_{M,i}` or `0`). -/
lemma sum_xmul_sub_mem_R {m : ℕ} (w : Vtx m n) {s : ℕ} {y : Alg K m n} (hy : y ∈ A K s) :
    (∑ e ∈ edgesAt w, xmul K e) y - y ∈ R K (s + 1) := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨M, hm, hc, rfl⟩ := hz
    rw [LinearMap.sum_apply]
    by_cases hfree : Free M w
    · have : (∑ e ∈ edgesAt w, xmul K e (bas K M)) - bas K M = -rho K M w := by
        rw [rho]; abel
      rw [this]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨M, w, hm, by omega, hfree, rfl⟩)
    · obtain ⟨f, hfM, hfw⟩ : ∃ f ∈ M, At w f := by
        by_contra h; exact hfree fun e he hat => h ⟨e, he, hat⟩
      have : ∑ e ∈ edgesAt w, xmul K e (bas K M) = bas K M := by
        rw [Finset.sum_eq_single f]
        · rw [bas, xmul_single, Finset.insert_eq_of_mem hfM, if_pos hm]
        · intro e he hef
          rw [bas, xmul_single, if_neg]
          exact not_matching_of_at (Finset.mem_insert_self e M) (Finset.mem_insert_of_mem hfM)
            (by simpa [edgesAt] using he) hfw hef
        · intro hf; exact absurd (by simpa [edgesAt] using hfw) hf
      rw [this, sub_self]; exact Submodule.zero_mem _
  | zero => simp
  | add x y _ _ hx hy =>
    have : (∑ e ∈ edgesAt w, xmul K e) (x + y) - (x + y) =
      ((∑ e ∈ edgesAt w, xmul K e) x - x) + ((∑ e ∈ edgesAt w, xmul K e) y - y) := by
      rw [map_add]; abel
    rw [this]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [map_smul, ← smul_sub]; exact Submodule.smul_mem _ c hx

/-- The row of a live pigeon. -/
def liveRow (hB : 1 ≤ B) (i : Fin (N + 1)) (hi : i.val ≤ n) : Fin (n + B) := ⟨i.val, by omega⟩

lemma Φ_pigeon_eq (hB : 1 ≤ B) (i : Fin (N + 1)) :
    Φ (K := K) (subst (n := n) hB) (∑ x ∈ pigeonVars i, X x) =
      ∑ a : Fin N, opT (subst (n := n) hB) {(i, a)} := by
  rw [map_sum, pigeonVars, Finset.sum_image (by intro a _ b _ h; simpa using h)]
  simp only [Φ_X]

/-- A live pigeon's clause is the row sum. -/
lemma Φ_pigeon_live (hB : 1 ≤ B) (hnN : n ≤ N) (i : Fin (N + 1)) (hi : i.val ≤ n) :
    Φ (K := K) (subst (n := n) hB) (∑ x ∈ pigeonVars i, X x) =
      ∑ e ∈ edgesAt (.inl (liveRow hB i hi) : Vtx (n + B) n), xmul K e := by
  rw [Φ_pigeon_eq]
  have hA : ∑ e ∈ edgesAt (.inl (liveRow hB i hi) : Vtx (n + B) n), xmul K e =
      ∑ c : Fin n, xmul K (liveRow hB i hi, c) := by
    refine Finset.sum_nbij' (fun e => e.2) (fun c => (liveRow hB i hi, c)) ?_ ?_ ?_ ?_ ?_ <;>
      simp_all [edgesAt, At]
  rw [hA]
  have hf : ∀ a : Fin N, opT (K := K) (subst (n := n) hB) {(i, a)} =
      if h : a.val < n then xmul K (liveRow hB i hi, ⟨a.val, h⟩) else 0 := by
    intro a
    split_ifs with ha
    · rw [opT_some (subst_live hi ha), mulSet_singleton]; rfl
    · exact opT_none (Finset.mem_singleton_self _) (subst_live_ge hi ha)
  simp only [hf]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hnN)))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [c.2]
  · intro a _ ha
    rw [dif_neg]
    intro h; apply ha
    exact Finset.mem_map.mpr ⟨⟨a.val, h⟩, Finset.mem_univ _, by ext; simp⟩

/-- A reserved pigeon's clause is the identity. -/
lemma Φ_pigeon_res (hB : 1 ≤ B) (i : Fin (N + 1)) (hi : ¬ i.val ≤ n) :
    Φ (K := K) (subst (n := n) hB) (∑ x ∈ pigeonVars i, X x) = 1 := by
  rw [Φ_pigeon_eq]
  have hi0 : i.val - 1 < N := by omega
  rw [Finset.sum_eq_single ⟨i.val - 1, hi0⟩]
  · rw [opT_some (subst_res hi (by simp; omega)), mulSet_empty]; rfl
  · intro a _ ha
    refine opT_none (Finset.mem_singleton_self _) (subst_res_ne hi ?_)
    intro h; apply ha; ext; simp; omega
  · intro h; exact absurd (Finset.mem_univ _) h

end Subst

/-! ## The evaluation (paper Lemma 6.1 and Proposition 6.2) -/

structure PHPEval (p N D : ℕ) [Fact p.Prime] where
  V : Type
  [acg : AddCommGroup V]
  [mod : Module (ZMod p) V]
  [fd : FiniteDimensional (ZMod p) V]
  U : Submodule (ZMod p) V
  A : Action (Var N) U D
  nonzero : U ≠ ⊥
  dim : finrank (ZMod p) V ≤ 2 * finrank (ZMod p) U
  narrow : ∀ C ∈ holeClauses N ∪ functionalClauses N, ∀ ξ ∈ U, A.ev (violation p C) ξ = 0
  total : ∀ i : Fin (N + 1), ∀ ξ ∈ U, A.ev ((∑ x ∈ pigeonVars i, X x) - 1) ξ = 0

attribute [instance] PHPEval.acg PHPEval.mod PHPEval.fd

/-- An evaluation satisfies Proposition W's hypothesis for every CNF inside `FPHP N`. -/
theorem PHPEval.satisfiesW {p N D : ℕ} [Fact p.Prime] (E : PHPEval p N D)
    {F : CNF (Var N)} (hF : F ⊆ FPHP N) : SatisfiesW E.A F := by
  intro C hC
  rcases hF hC with (⟨i, rfl⟩ | hh) | hf
  · exact Or.inr ⟨pigeonVars i, rfl, E.total i⟩
  · refine Or.inl ⟨?_, E.narrow C (Or.inl hh)⟩
    obtain ⟨_, _, _, _, rfl⟩ := hh; exact negPair_card_le _ _
  · refine Or.inl ⟨?_, E.narrow C (Or.inr hf)⟩
    obtain ⟨_, _, _, _, rfl⟩ := hf; exact negPair_card_le _ _


section Core
variable (p : ℕ) [Fact p.Prime]

/-- `dim I_{s,M}` over a sub-board: the rank of the corrections `E_T` is at most
`dim ker ι_s` (paper §6). -/
lemma finrank_map_inf_R {m n s t : ℕ} (hst : s ≤ t) :
    finrank (ZMod p) ↥((A (ZMod p) (m := m) (n := n) s ⊓ R (ZMod p) t).map
      (R (ZMod p) s).mkQ) = kerDim p m n s t := by
  have h1 := finrank_map_mkQ_add (A (ZMod p) (m := m) (n := n) s) (R (ZMod p) s)
  have h2 := finrank_map_mkQ_add (A (ZMod p) (m := m) (n := n) s) (R (ZMod p) t)
  have h3 := finrank_map_mkQ_add (A (ZMod p) (m := m) (n := n) s ⊓ R (ZMod p) t)
    (R (ZMod p) s)
  have he : A (ZMod p) (m := m) (n := n) s ⊓ R (ZMod p) t ⊓ R (ZMod p) s =
      A (ZMod p) s ⊓ R (ZMod p) s := by
    rw [inf_assoc, inf_eq_right.mpr (R_mono hst)]
  rw [he] at h3
  have h4 : finrank (ZMod p) ↥(A (ZMod p) (m := m) (n := n) s ⊓ R (ZMod p) s) ≤
      finrank (ZMod p) ↥(A (ZMod p) (m := m) (n := n) s ⊓ R (ZMod p) t) :=
    Submodule.finrank_mono (inf_le_inf_left _ (R_mono hst))
  unfold kerDim qDim
  omega

/-- **The construction of paper §6.** Given the dimension bounds of the caps, the
operators, the corrected subspace `U` and the unary assignment form a `PHPEval`. -/
theorem core {N n B Kc D : ℕ} (hB : 1 ≤ B) (hD : 1 ≤ D) (hnN : n ≤ N) (κ : ℝ)
    (hker : ∀ s, Kc ≤ s → s ≤ Kc + D → (kerDim p (n + B) n s (Kc + D) : ℝ) ≤ κ)
    (hdim : (qDim p (n + B) n (Kc + D) (Kc + D) : ℝ) ≤
      2 * ((qDim p (n + B) n Kc (Kc + D) : ℝ) - (wordSets N D).card * κ))
    (hpos : ((wordSets N D).card : ℝ) * κ < qDim p (n + B) n Kc (Kc + D)) :
    Nonempty (PHPEval p N D) := by
  set M := Kc + D with hM
  let X := Alg (ZMod p) (n + B) n
  let π := (R (ZMod p) (m := n + B) (n := n) M).mkQ
  obtain ⟨σ, hσ1, hσ2⟩ := exists_flag_section π (fun s => A (ZMod p) (m := n + B) (n := n) s)
    (fun s t h => A_mono h) M
  let V := (A (ZMod p) (m := n + B) (n := n) M).map π
  obtain ⟨C, hC⟩ := V.exists_isCompl
  let Pr := V.projectionOnto C hC
  let σV : V →ₗ[ZMod p] X := σ ∘ₗ V.subtype
  let g := subst (N := N) (n := n) hB
  have hg : Unary g := subst_unary hB
  -- basic facts
  have hπσ : ∀ v : V, π (σV v) = v := fun v => hσ1 v.1 v.2
  have hPr : ∀ y : X, y ∈ A (ZMod p) M → (Pr (π y) : _) = π y := by
    intro y hy
    have hy' : π y ∈ V := ⟨y, hy, rfl⟩
    have := Submodule.projectionOnto_apply_left hC ⟨π y, hy'⟩
    exact congrArg Subtype.val this
  have hPrV : ∀ v : V, Pr v = v := fun v => Submodule.projectionOnto_apply_left hC v
  -- the evaluation
  let conj : Module.End (ZMod p) X →ₗ[ZMod p] Module.End (ZMod p) V :=
    { toFun := fun φ => Pr ∘ₗ π ∘ₗ φ ∘ₗ σV
      map_add' := by intro a b; ext; simp
      map_smul' := by intro c a; ext; simp }
  let ev := conj ∘ₗ (Φ (K := ZMod p) g).toLinearMap
  have hev : ∀ f v, ev f v = Pr (π (Φ g f (σV v))) := fun f v => rfl
  -- the subspace `U₀ = I_{K,M}` and the corrections
  let U0 : Submodule (ZMod p) V := ((A (ZMod p) Kc).map π).comap V.subtype
  have hU0 : ∀ v : V, v ∈ U0 → σV v ∈ A (ZMod p) Kc :=
    fun v hv => hσ2 Kc (by omega) v.1 hv
  let Lc : X →ₗ[ZMod p] X := σV ∘ₗ Pr ∘ₗ π - LinearMap.id
  let Ek : ∀ T : Finset (Var N), V →ₗ[ZMod p] X ⧸ R (ZMod p) (Kc + T.card) := fun T =>
    (R (ZMod p) (Kc + T.card)).mkQ ∘ₗ Lc ∘ₗ opT g T ∘ₗ σV
  let U : Submodule (ZMod p) V := U0 ⊓ ⨅ T ∈ wordSets N D, LinearMap.ker (Ek T)
  -- Lemma 6.1, the key step: corrections vanish for every polynomial of degree `≤ D`
  have key : ∀ v ∈ U, ∀ (b : MvPolynomial (Var N) (ZMod p)) (k : ℕ), b.totalDegree ≤ k →
      k ≤ D → Lc (Φ g b (σV v)) ∈ R (ZMod p) (Kc + k) := by
    rintro u ⟨_, hu⟩ b k hb hk
    have hT : ∀ T ∈ wordSets N D, Lc (opT g T (σV u)) ∈ R (ZMod p) (Kc + T.card) := by
      intro T hT
      have := (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hu T) hT
      rw [LinearMap.mem_ker] at this
      exact (Submodule.Quotient.mk_eq_zero _).mp this
    conv => arg 2; arg 2; arg 1; rw [b.as_sum]
    rw [map_sum, LinearMap.sum_apply, map_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    rw [Φ_monomial, LinearMap.smul_apply, map_smul]
    have hcard : d.support.card ≤ k :=
      (card_support_le_sum d).trans ((le_totalDegree hd).trans hb)
    refine Submodule.smul_mem _ _ (R_mono (by omega) (hT _ ?_))
    simp [wordSets]; omega
  -- the action
  let act : Action (Var N) U D :=
    { ev := ev
      one := by
        apply LinearMap.ext; intro v
        rw [hev, map_one, Module.End.one_apply, hπσ, hPrV]; rfl
      mul := by
        intro a b hab v hv
        rw [hev, hev, hev, map_mul, Module.End.mul_apply]
        congr 1
        have hdiff := key v hv b b.totalDegree le_rfl (by omega)
        have hR := ((Φ_raises hg a) (Kc + b.totalDegree) _).2 hdiff
        have hR' : Φ g a (Lc (Φ g b (σV v))) ∈ R (ZMod p) M := R_mono (by omega) hR
        rw [← sub_eq_zero, ← map_sub, ← map_sub]
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        have : Φ g a (Φ g b (σV v) - σV (Pr (π (Φ g b (σV v))))) =
            -Φ g a (Lc (Φ g b (σV v))) := by
          simp [Lc, map_sub]
        rw [this]; exact Submodule.neg_mem _ hR'
      cube := by
        intro a _ ha v _
        rw [hev, Φ_cube g a ha]; simp }
  -- dimensions
  have hW : (A (ZMod p) (m := n + B) (n := n) Kc).map π ≤ V :=
    Submodule.map_mono (A_mono (by omega))
  have hU0dim : finrank (ZMod p) U0 = qDim p (n + B) n Kc M := by
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_eq_right.mpr hW]
    rfl
  have hVdim : finrank (ZMod p) V = qDim p (n + B) n M M := rfl
  have hrange : ∀ T ∈ wordSets N D, finrank (ZMod p) ↥(U0.map (Ek T)) ≤
      kerDim p (n + B) n (Kc + T.card) M := by
    intro T hT
    have hTc : T.card ≤ D := by simpa [wordSets] using hT
    rw [← finrank_map_inf_R p (by omega)]
    apply Submodule.finrank_mono
    rintro _ ⟨u, hu0, rfl⟩
    have hu := hU0 u hu0
    set y := opT g T (σV u) with hy
    have hyA : y ∈ A (ZMod p) (Kc + T.card) := ((raises_opT hg T) Kc _).1 hu
    have hyM : y ∈ A (ZMod p) M := A_mono (by omega) hyA
    have hσy : σV (Pr (π y)) ∈ A (ZMod p) (Kc + T.card) := by
      have : σV (Pr (π y)) = σ (π y) := by
        show σ ((Pr (π y) : _)) = σ (π y); rw [hPr y hyM]
      rw [this]; exact hσ2 _ (by omega) _ ⟨y, hyA, rfl⟩
    refine ⟨Lc y, ⟨?_, ?_⟩, rfl⟩
    · exact Submodule.sub_mem _ hσy hyA
    · show Lc y ∈ R (ZMod p) M
      rw [← Submodule.Quotient.mk_eq_zero]
      have : π (Lc y) = 0 := by
        simp only [Lc, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, map_sub,
          hπσ, hPr y hyM, sub_self]
      exact this
  have hfin := finrank_le_inf_iInf_ker (Z := fun T : Finset (Var N) => X ⧸ R (ZMod p) (Kc + T.card)) U0 (wordSets N D) Ek
  have hsum : (∑ T ∈ wordSets N D, (finrank (ZMod p) ↥(U0.map (Ek T)) : ℝ)) ≤
      (wordSets N D).card * κ := by
    have := Finset.sum_le_sum (s := wordSets N D)
      (f := fun T => (finrank (ZMod p) ↥(U0.map (Ek T)) : ℝ)) (g := fun _ => κ)
      (fun T hT => (Nat.cast_le.mpr (hrange T hT)).trans
        (hker _ (by omega) (by have : T.card ≤ D := by simpa [wordSets] using hT
                               omega)))
    simpa using this
  have hU : (qDim p (n + B) n Kc M : ℝ) - (wordSets N D).card * κ ≤ finrank (ZMod p) U := by
    rw [← hU0dim]
    have : (finrank (ZMod p) U0 : ℝ) ≤ finrank (ZMod p) U +
        ∑ T ∈ wordSets N D, (finrank (ZMod p) ↥(U0.map (Ek T)) : ℝ) := by
      exact_mod_cast hfin
    linarith
  refine ⟨{ V := V, U := U, A := act, nonzero := ?_, dim := ?_, narrow := ?_, total := ?_ }⟩
  · intro h
    have : finrank (ZMod p) U = 0 := by rw [h]; exact finrank_bot _ _
    rw [this] at hU; push_cast at hU; linarith
  · have : (finrank (ZMod p) V : ℝ) ≤ 2 * finrank (ZMod p) U := by
      rw [hVdim]; linarith
    exact_mod_cast this
  · intro C hC ξ _
    show ev _ ξ = 0
    rw [hev, Φ_narrow hB p hC]; simp
  · intro i ξ hξ
    show ev _ ξ = 0
    have hξA : σV ξ ∈ A (ZMod p) Kc := hU0 ξ hξ.1
    rw [hev, map_sub, map_one]
    by_cases hi : i.val ≤ n
    · rw [Φ_pigeon_live hB hnN i hi]
      have hmem := sum_xmul_sub_mem_R (.inl (liveRow hB i hi)) hξA
      have h0 : π ((∑ e ∈ edgesAt (.inl (liveRow hB i hi) : Vtx (n + B) n),
          xmul (ZMod p) e - 1) (σV ξ)) = 0 := by
        rw [LinearMap.sub_apply, Module.End.one_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact R_mono (by omega) hmem
      rw [h0, map_zero]
    · rw [Φ_pigeon_res hB i hi, sub_self]; simp

end Core

/-! ## §7: the assembly -/

/-- **Paper Proposition 6.2 with §5**: the evaluation exists for large `N`. -/
theorem evaluation (H : CitedInputs) (p : ℕ) [Fact p.Prime] (γ : ℝ) (hγ : 0 < γ)
    (hγ' : γ < 1/10) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Nonempty (PHPEval p N ⌊(N : ℝ) ^ γ⌋₊) := by
  set α := γ + (1/2 - 5 * γ) / 8 with hα
  set β := (α + γ + (1/2 - 3 * α)) / 2 with hβ
  have h1 : γ < α := by rw [hα]; linarith
  have h2 : α + γ < β := by rw [hβ, hα]; linarith
  have h3 : β < 1/2 - 3 * α := by rw [hβ, hα]; linarith
  obtain ⟨c, hc, N₀, hN₀⟩ := caps_of_cited H p γ α β hγ h1 h2 h3
  obtain ⟨N₁, hN₁⟩ := eventually_numbers hγ (by linarith) h1 h2 hc
  refine ⟨max N₀ N₁, fun N hN => ?_⟩
  obtain ⟨hD1, hτD, hWδ⟩ := hN₁ N (le_of_max_le_right hN)
  have hcap := hN₀ N (le_of_max_le_left hN)
  dsimp only at hcap
  have hB : 1 ≤ capB p ⌈(N : ℝ) ^ β⌉₊ ⌊(N : ℝ) ^ γ⌋₊ :=
    Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  generalize capB p ⌈(N : ℝ) ^ β⌉₊ ⌊(N : ℝ) ^ γ⌋₊ = B at hcap hB
  obtain ⟨n, hn1, hn2, K, hKD, -, hs, hQ⟩ := hcap
  have hHpos : (1 : ℝ) ≤ HH n B K := by exact_mod_cast one_le_HH n B K
  refine core p hB hD1 (by omega)
    (Real.exp (-c * (N : ℝ) ^ (β - α)) * HH n B K) (fun s hs1 hs2 => (hs s hs1 hs2).2) ?_ ?_
  · have hK := (hs K le_rfl (by omega)).1
    have he : Real.exp ((N : ℝ) ^ (-α) * ⌊(N : ℝ) ^ γ⌋₊) < 1.8 :=
      (Real.exp_le_exp.mpr hτD).trans_lt exp_half_lt
    have hδ := Real.exp_pos (-c * (N : ℝ) ^ (β - α))
    nlinarith
  · have hK := (hs K le_rfl (by omega)).1
    have hδ := Real.exp_pos (-c * (N : ℝ) ^ (β - α))
    nlinarith

end TheoremP
