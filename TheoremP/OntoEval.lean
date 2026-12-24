module

public import TheoremP.Evaluation
public import TheoremP.ScoreSC

@[expose] public section

/-!
# Theorem B in Lean: an evaluation of onto functional pigeonhole
(notes `lines/L5-ac0p-frege/ONTO.md` §1, Lemma H)

* `ecore`: the construction of paper §6 (`core` in `Evaluation.lean`) for **any** unary
  assignment `g : σ → Option (Finset (E m n))` of a finite set of variables to the board.
  The corrections are indexed by edge sets of size `≤ D` (`eSets`) rather than by variable
  sets, so the cap bounds do not depend on `σ`.  The result (`GEval`) kills every polynomial
  that `Φ g` sends to `0`, and every polynomial that `Φ g` sends to a row or column total
  `∑_{e at w} x_e − 1`.
* `osubst`: the assignment of ONTO.md §1 for `onto-FPHP^{N+B}_N`: all `n + B` board rows are
  pigeons, the `n` board columns are holes, and the other `N − n` pigeons are matched to
  the other `N − n` holes by a fixed bijection (`x_{i,h} ↦ 1` on a matched pair).
* **Lemma H** (`osubst_hole_board`): a board hole's totality is the column total, so the
  column relations of the quotient kill it, exactly as the row relations kill a pigeon's.
* `ocore`: the cap bounds of `core` give an `OEval` (onto-FPHP evaluation).
* **Theorem B, the case `B = capB p L D`** (`ontoEvaluation`, `theoremB`): under the same
  cited inputs as Theorem P, for `γ < 1/10` and large `N` there is a power `B` of `p`
  (the `B` of the caps, `≈ N^β`) with an onto-FPHP^{N+B}_N evaluation through
  `D = ⌊N^γ⌋`; so depth-`d` refutations of onto-FPHP^{N+B}_N have size `> 2^r` once
  `16(3(r+1)(p−1))^d ≤ ⌊N^γ⌋`.  This is Theorem B at `q = B` (and Proposition S's onto case).
  General `B` with `q = p^{v_p(B)}` needs the caps for Riis's design of degree `q − 1`,
  which are not in Lean.
* `OEval.blocks` (Lemma B for onto-FPHP) and `theoremB` with block copies (surplus `mB`).
* `corollarySC_cited`: Corollary SC with this evaluation, so with the cited inputs of
  Theorem P as its only hypothesis.

Written by the Lean thread "Formalize Theorem P in Lean" (account 3), 21 Dec 2026.
-/

noncomputable section
namespace TheoremP
open ModFrege RankApprox MvPolynomial Module Classical Matching Finset

/-! ## The construction for any unary assignment -/

/-- Edge sets of size at most `D`. -/
def eSets (m n D : ℕ) : Finset (Finset (E m n)) := univ.filter (·.card ≤ D)

/-- What the construction gives for a unary assignment `g`. -/
structure GEval (p : ℕ) [Fact p.Prime] (σ : Type) {m n : ℕ}
    (g : σ → Option (Finset (E m n))) (D : ℕ) where
  V : Type
  [acg : AddCommGroup V]
  [mod : Module (ZMod p) V]
  [fd : FiniteDimensional (ZMod p) V]
  U : Submodule (ZMod p) V
  A : Action σ U D
  nonzero : U ≠ ⊥
  dim : finrank (ZMod p) V ≤ 2 * finrank (ZMod p) U
  zero : ∀ f, Φ (K := ZMod p) g f = 0 → ∀ ξ ∈ U, A.ev f ξ = 0
  line : ∀ f (w : Vtx m n), Φ (K := ZMod p) g f = (∑ e ∈ edgesAt w, xmul (ZMod p) e) - 1 →
    ∀ ξ ∈ U, A.ev f ξ = 0

attribute [instance] GEval.acg GEval.mod GEval.fd

lemma card_edgesOf_le {σ : Type*} [DecidableEq σ] {m n : ℕ} {g : σ → Option (Finset (E m n))}
    (hg : Unary g) (T : Finset σ) (h : ¬ ∃ x ∈ T, g x = none) : (edgesOf g T).card ≤ T.card := by
  refine (Finset.card_biUnion_le).trans ?_
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun x hx => ?_
  cases hgx : g x with
  | none => exact absurd ⟨x, hx, hgx⟩ h
  | some G => simpa using hg x G hgx

section ECore
variable (p : ℕ) [Fact p.Prime]

/-- **The construction of paper §6 for any unary assignment.** -/
theorem ecore {σ : Type} [Fintype σ] {m n Kc D : ℕ} (g : σ → Option (Finset (E m n)))
    (hg : Unary g) (hD : 1 ≤ D) (κ : ℝ)
    (hker : ∀ s, Kc ≤ s → s ≤ Kc + D → (kerDim p m n s (Kc + D) : ℝ) ≤ κ)
    (hdim : (qDim p m n (Kc + D) (Kc + D) : ℝ) ≤
      2 * ((qDim p m n Kc (Kc + D) : ℝ) - (eSets m n D).card * κ))
    (hpos : ((eSets m n D).card : ℝ) * κ < qDim p m n Kc (Kc + D)) :
    Nonempty (GEval p σ g D) := by
  set M := Kc + D with hM
  let X := Alg (ZMod p) m n
  let π := (R (ZMod p) (m := m) (n := n) M).mkQ
  obtain ⟨σ', hσ1, hσ2⟩ := exists_flag_section π (fun s => A (ZMod p) (m := m) (n := n) s)
    (fun s t h => A_mono h) M
  let V := (A (ZMod p) (m := m) (n := n) M).map π
  obtain ⟨C, hC⟩ := V.exists_isCompl
  let Pr := V.projectionOnto C hC
  let σV : V →ₗ[ZMod p] X := σ' ∘ₗ V.subtype
  have hπσ : ∀ v : V, π (σV v) = v := fun v => hσ1 v.1 v.2
  have hPr : ∀ y : X, y ∈ A (ZMod p) M → (Pr (π y) : _) = π y := by
    intro y hy
    have hy' : π y ∈ V := ⟨y, hy, rfl⟩
    have := Submodule.projectionOnto_apply_left hC ⟨π y, hy'⟩
    exact congrArg Subtype.val this
  have hPrV : ∀ v : V, Pr v = v := fun v => Submodule.projectionOnto_apply_left hC v
  let conj : Module.End (ZMod p) X →ₗ[ZMod p] Module.End (ZMod p) V :=
    { toFun := fun φ => Pr ∘ₗ π ∘ₗ φ ∘ₗ σV
      map_add' := by intro a b; ext; simp
      map_smul' := by intro c a; ext; simp }
  let ev := conj ∘ₗ (Φ (K := ZMod p) g).toLinearMap
  have hev : ∀ f v, ev f v = Pr (π (Φ g f (σV v))) := fun f v => rfl
  let U0 : Submodule (ZMod p) V := ((A (ZMod p) Kc).map π).comap V.subtype
  have hU0 : ∀ v : V, v ∈ U0 → σV v ∈ A (ZMod p) Kc :=
    fun v hv => hσ2 Kc (by omega) v.1 hv
  let Lc : X →ₗ[ZMod p] X := σV ∘ₗ Pr ∘ₗ π - LinearMap.id
  let Ek : ∀ G : Finset (E m n), V →ₗ[ZMod p] X ⧸ R (ZMod p) (Kc + G.card) := fun G =>
    (R (ZMod p) (Kc + G.card)).mkQ ∘ₗ Lc ∘ₗ mulSet G ∘ₗ σV
  let U : Submodule (ZMod p) V := U0 ⊓ ⨅ G ∈ eSets m n D, LinearMap.ker (Ek G)
  have key : ∀ v ∈ U, ∀ (b : MvPolynomial σ (ZMod p)) (k : ℕ), b.totalDegree ≤ k →
      k ≤ D → Lc (Φ g b (σV v)) ∈ R (ZMod p) (Kc + k) := by
    rintro u ⟨_, hu⟩ b k hb hk
    have hG : ∀ G ∈ eSets m n D, Lc (mulSet G (σV u)) ∈ R (ZMod p) (Kc + G.card) := by
      intro G hG
      have := (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hu G) hG
      rw [LinearMap.mem_ker] at this
      exact (Submodule.Quotient.mk_eq_zero _).mp this
    conv => arg 2; arg 2; arg 1; rw [b.as_sum]
    rw [map_sum, LinearMap.sum_apply, map_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    rw [Φ_monomial, LinearMap.smul_apply, map_smul]
    have hcard : d.support.card ≤ k :=
      (card_support_le_sum d).trans ((le_totalDegree hd).trans hb)
    refine Submodule.smul_mem _ _ ?_
    unfold opT
    split_ifs with hnone
    · simp
    · have hc := card_edgesOf_le hg _ hnone
      refine R_mono (by omega) (hG _ ?_)
      simp [eSets]; omega
  let act : Action σ U D :=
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
  have hW : (A (ZMod p) (m := m) (n := n) Kc).map π ≤ V :=
    Submodule.map_mono (A_mono (by omega))
  have hU0dim : finrank (ZMod p) U0 = qDim p m n Kc M := by
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_eq_right.mpr hW]
    rfl
  have hVdim : finrank (ZMod p) V = qDim p m n M M := rfl
  have hrange : ∀ G ∈ eSets m n D, finrank (ZMod p) ↥(U0.map (Ek G)) ≤
      kerDim p m n (Kc + G.card) M := by
    intro G hG
    have hGc : G.card ≤ D := by simpa [eSets] using hG
    rw [← finrank_map_inf_R p (by omega)]
    apply Submodule.finrank_mono
    rintro _ ⟨u, hu0, rfl⟩
    have hu := hU0 u hu0
    set y := mulSet G (σV u) with hy
    have hyA : y ∈ A (ZMod p) (Kc + G.card) := ((raises_mulSet G) Kc _).1 hu
    have hyM : y ∈ A (ZMod p) M := A_mono (by omega) hyA
    have hσy : σV (Pr (π y)) ∈ A (ZMod p) (Kc + G.card) := by
      have : σV (Pr (π y)) = σ' (π y) := by
        show σ' ((Pr (π y) : _)) = σ' (π y); rw [hPr y hyM]
      rw [this]; exact hσ2 _ (by omega) _ ⟨y, hyA, rfl⟩
    refine ⟨Lc y, ⟨?_, ?_⟩, rfl⟩
    · exact Submodule.sub_mem _ hσy hyA
    · show Lc y ∈ R (ZMod p) M
      rw [← Submodule.Quotient.mk_eq_zero]
      have : π (Lc y) = 0 := by
        simp only [Lc, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, map_sub,
          hπσ, hPr y hyM, sub_self]
      exact this
  have hfin := finrank_le_inf_iInf_ker
    (Z := fun G : Finset (E m n) => X ⧸ R (ZMod p) (Kc + G.card)) U0 (eSets m n D) Ek
  have hsum : (∑ G ∈ eSets m n D, (finrank (ZMod p) ↥(U0.map (Ek G)) : ℝ)) ≤
      (eSets m n D).card * κ := by
    have := Finset.sum_le_sum (s := eSets m n D)
      (f := fun G => (finrank (ZMod p) ↥(U0.map (Ek G)) : ℝ)) (g := fun _ => κ)
      (fun G hG => (Nat.cast_le.mpr (hrange G hG)).trans
        (hker _ (by omega) (by have : G.card ≤ D := by simpa [eSets] using hG
                               omega)))
    simpa using this
  have hU : (qDim p m n Kc M : ℝ) - (eSets m n D).card * κ ≤ finrank (ZMod p) U := by
    rw [← hU0dim]
    have : (finrank (ZMod p) U0 : ℝ) ≤ finrank (ZMod p) U +
        ∑ G ∈ eSets m n D, (finrank (ZMod p) ↥(U0.map (Ek G)) : ℝ) := by
      exact_mod_cast hfin
    linarith
  refine ⟨{ V := V, U := U, A := act, nonzero := ?_, dim := ?_, zero := ?_, line := ?_ }⟩
  · intro h
    have : finrank (ZMod p) U = 0 := by rw [h]; exact finrank_bot _ _
    rw [this] at hU; push_cast at hU; linarith
  · have : (finrank (ZMod p) V : ℝ) ≤ 2 * finrank (ZMod p) U := by
      rw [hVdim]; linarith
    exact_mod_cast this
  · intro f hf ξ _
    show ev _ ξ = 0
    rw [hev, hf]; simp
  · intro f w hf ξ hξ
    show ev _ ξ = 0
    have hξA : σV ξ ∈ A (ZMod p) Kc := hU0 ξ hξ.1
    rw [hev, hf]
    have hmem := sum_xmul_sub_mem_R w hξA
    have h0 : π (((∑ e ∈ edgesAt w, xmul (ZMod p) e) - 1) (σV ξ)) = 0 := by
      rw [LinearMap.sub_apply, Module.End.one_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact R_mono (by omega) hmem
    rw [h0, map_zero]

end ECore

/-! ## The assignment for onto-FPHP (ONTO.md §1) -/

section OSubst
variable {N n B : ℕ}

/-- All `n + B` board rows are pigeons and the `n` board columns are holes:
`x_{i,a} ↦ x_{(i,a)}` for `i < n + B`, `a < n`, and `0` for `a ≥ n`.  A reserved pigeon
`i ≥ n + B` is matched to the reserved hole `i − B`: `x_{i,i−B} ↦ 1`, `x_{i,a} ↦ 0`
otherwise. -/
def osubst (x : Fin (N + B) × Fin N) : Option (Finset (E (n + B) n)) :=
  if h : x.1.val < n + B then
    (if h' : x.2.val < n then some {(⟨x.1.val, h⟩, ⟨x.2.val, h'⟩)} else none)
  else (if x.2.val + B = x.1.val then some ∅ else none)

lemma osubst_unary : Unary (osubst (N := N) (n := n) (B := B)) := by
  intro x G hx
  unfold osubst at hx
  split_ifs at hx <;> (try cases hx) <;> simp

variable {K : Type*} [CommRing K]

lemma osubst_live {i : Fin (N + B)} {a : Fin N} (hi : i.val < n + B) (ha : a.val < n) :
    osubst (n := n) (i, a) = some {(⟨i.val, hi⟩, ⟨a.val, ha⟩)} := by
  simp [osubst, hi, ha]

lemma osubst_live_ge {i : Fin (N + B)} {a : Fin N} (hi : i.val < n + B) (ha : ¬ a.val < n) :
    osubst (n := n) (i, a) = none := by
  simp [osubst, hi, ha]

lemma osubst_res {i : Fin (N + B)} {a : Fin N} (hi : ¬ i.val < n + B) (ha : a.val + B = i.val) :
    osubst (n := n) (i, a) = some ∅ := by
  simp [osubst, hi, ha]

lemma osubst_res_ne {i : Fin (N + B)} {a : Fin N} (hi : ¬ i.val < n + B)
    (ha : a.val + B ≠ i.val) : osubst (n := n) (i, a) = none := by
  simp [osubst, hi, ha]

/-- Two variables whose images conflict, or one of which is killed, multiply to `0`. -/
lemma Φ_XX_zero' {σ : Type*} [DecidableEq σ] {g : σ → Option (Finset (E (n + B) n))} {x y : σ}
    (h : g x = none ∨ g y = none ∨
      ∃ e f, g x = some {e} ∧ g y = some {f} ∧ e ≠ f ∧ (e.1 = f.1 ∨ e.2 = f.2)) :
    Φ (K := K) g (X x * X y) = 0 := by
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

/-- Collisions in a hole. -/
lemma osubst_coll (i i' : Fin (N + B)) (a : Fin N) (hii : i ≠ i') :
    Φ (K := K) (osubst (n := n)) (X (i, a) * X (i', a)) = 0 := by
  apply Φ_XX_zero'
  have hv : i.val ≠ i'.val := fun h => hii (Fin.ext h)
  by_cases ha : a.val < n
  · by_cases hi : i.val < n + B
    · by_cases hi' : i'.val < n + B
      · right; right
        refine ⟨_, _, osubst_live hi ha, osubst_live hi' ha, ?_, Or.inr rfl⟩
        intro h; apply hv; simpa using congrArg (fun e => e.1.val) h
      · right; left; exact osubst_res_ne hi' (by omega)
    · left; exact osubst_res_ne hi (by omega)
  · by_cases hi : i.val < n + B
    · left; exact osubst_live_ge hi ha
    · by_cases hi' : i'.val < n + B
      · right; left; exact osubst_live_ge hi' ha
      · by_cases h1 : a.val + B = i.val
        · right; left; exact osubst_res_ne hi' (by omega)
        · left; exact osubst_res_ne hi h1

/-- A pigeon in two holes. -/
lemma osubst_func (i : Fin (N + B)) (a a' : Fin N) (haa : a ≠ a') :
    Φ (K := K) (osubst (n := n)) (X (i, a) * X (i, a')) = 0 := by
  apply Φ_XX_zero'
  have hv : a.val ≠ a'.val := fun h => haa (Fin.ext h)
  by_cases hi : i.val < n + B
  · by_cases ha : a.val < n
    · by_cases ha' : a'.val < n
      · right; right
        refine ⟨_, _, osubst_live hi ha, osubst_live hi ha', ?_, Or.inl rfl⟩
        intro h; apply hv; simpa using congrArg (fun e => e.2.val) h
      · right; left; exact osubst_live_ge hi ha'
    · left; exact osubst_live_ge hi ha
  · by_cases h1 : a.val + B = i.val
    · right; left; exact osubst_res_ne hi (by omega)
    · left; exact osubst_res_ne hi h1

/-- A board pigeon's totality is its row total. -/
lemma osubst_pigeon_board (hnN : n ≤ N) (i : Fin (N + B)) (hi : i.val < n + B) :
    Φ (K := K) (osubst (n := n)) ((∑ a : Fin N, X (i, a)) - 1) =
      (∑ e ∈ edgesAt (.inl ⟨i.val, hi⟩ : Vtx (n + B) n), xmul K e) - 1 := by
  rw [map_sub, map_one, map_sum]
  congr 1
  simp only [Φ_X]
  have hA : ∑ e ∈ edgesAt (.inl ⟨i.val, hi⟩ : Vtx (n + B) n), xmul K e =
      ∑ c : Fin n, xmul K (⟨i.val, hi⟩, c) := by
    refine Finset.sum_nbij' (fun e => e.2) (fun c => (⟨i.val, hi⟩, c)) ?_ ?_ ?_ ?_ ?_ <;>
      simp_all [edgesAt, At]
  rw [hA]
  have hf : ∀ a : Fin N, opT (K := K) (osubst (n := n)) {(i, a)} =
      if h : a.val < n then xmul K (⟨i.val, hi⟩, ⟨a.val, h⟩) else 0 := by
    intro a
    split_ifs with ha
    · rw [opT_some (osubst_live hi ha), mulSet_singleton]
    · exact opT_none (Finset.mem_singleton_self _) (osubst_live_ge hi ha)
  simp only [hf]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hnN)))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [c.2]
  · intro a _ ha
    rw [dif_neg]
    intro h; apply ha
    exact Finset.mem_map.mpr ⟨⟨a.val, h⟩, Finset.mem_univ _, by ext; simp⟩

/-- **Lemma H.**  A board hole's totality is its column total. -/
lemma osubst_hole_board (hnN : n ≤ N) (a : Fin N) (ha : a.val < n) :
    Φ (K := K) (osubst (n := n)) ((∑ i : Fin (N + B), X (i, a)) - 1) =
      (∑ e ∈ edgesAt (.inr ⟨a.val, ha⟩ : Vtx (n + B) n), xmul K e) - 1 := by
  rw [map_sub, map_one, map_sum]
  congr 1
  simp only [Φ_X]
  have hA : ∑ e ∈ edgesAt (.inr ⟨a.val, ha⟩ : Vtx (n + B) n), xmul K e =
      ∑ r : Fin (n + B), xmul K (r, ⟨a.val, ha⟩) := by
    refine Finset.sum_nbij' (fun e => e.1) (fun r => (r, ⟨a.val, ha⟩)) ?_ ?_ ?_ ?_ ?_ <;>
      simp_all [edgesAt, At]
  rw [hA]
  have hf : ∀ i : Fin (N + B), opT (K := K) (osubst (n := n)) {(i, a)} =
      if h : i.val < n + B then xmul K (⟨i.val, h⟩, ⟨a.val, ha⟩) else 0 := by
    intro i
    split_ifs with hi
    · rw [opT_some (osubst_live hi ha), mulSet_singleton]
    · exact opT_none (Finset.mem_singleton_self _) (osubst_res_ne hi (by omega))
  simp only [hf]
  have hle : n + B ≤ N + B := by omega
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hle)))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [c.2]
  · intro i _ hi
    rw [dif_neg]
    intro h; apply hi
    exact Finset.mem_map.mpr ⟨⟨i.val, h⟩, Finset.mem_univ _, by ext; simp⟩

/-- A reserved pigeon's totality acts as `0`. -/
lemma osubst_pigeon_res (i : Fin (N + B)) (hi : ¬ i.val < n + B) :
    Φ (K := K) (osubst (n := n)) ((∑ a : Fin N, X (i, a)) - 1) = 0 := by
  rw [map_sub, map_one, map_sum, sub_eq_zero]
  simp only [Φ_X]
  have hi0 : i.val - B < N := by omega
  rw [Finset.sum_eq_single ⟨i.val - B, hi0⟩]
  · rw [opT_some (osubst_res hi (by simp; omega)), mulSet_empty]; rfl
  · intro a _ ha
    refine opT_none (Finset.mem_singleton_self _) (osubst_res_ne hi ?_)
    intro h; apply ha; ext; simp; omega
  · intro h; exact absurd (Finset.mem_univ _) h

/-- A reserved hole's totality acts as `0`. -/
lemma osubst_hole_res (a : Fin N) (ha : ¬ a.val < n) :
    Φ (K := K) (osubst (n := n) (B := B)) ((∑ i : Fin (N + B), X (i, a)) - 1) = 0 := by
  rw [map_sub, map_one, map_sum, sub_eq_zero]
  simp only [Φ_X]
  have hi0 : a.val + B < N + B := by omega
  rw [Finset.sum_eq_single ⟨a.val + B, hi0⟩]
  · rw [opT_some (osubst_res (by simp; omega) rfl), mulSet_empty]; rfl
  · intro i _ hi
    by_cases hlt : i.val < n + B
    · exact opT_none (Finset.mem_singleton_self _) (osubst_live_ge hlt ha)
    · refine opT_none (Finset.mem_singleton_self _) (osubst_res_ne hlt ?_)
      intro h; apply hi; ext; simp; omega
  · intro h; exact absurd (Finset.mem_univ _) h

end OSubst

/-! ## The onto-FPHP evaluation -/

/-- A `GEval` for `osubst` is an evaluation of onto functional pigeonhole. -/
def GEval.toOEval {p : ℕ} [Fact p.Prime] {N n B D : ℕ} (hnN : n ≤ N)
    (G : GEval p (Fin (N + B) × Fin N) (osubst (n := n) (B := B)) D) :
    OEval p (Fin (N + B)) (Fin N) D where
  V := G.V
  U := G.U
  A := G.A
  nonzero := G.nonzero
  dim := G.dim
  coll i i' a h := G.zero _ (osubst_coll i i' a h)
  func i a a' h := G.zero _ (osubst_func i a a' h)
  total i := by
    by_cases hi : i.val < n + B
    · exact G.line _ _ (osubst_pigeon_board hnN i hi)
    · exact G.zero _ (osubst_pigeon_res i hi)
  onto a := by
    by_cases ha : a.val < n
    · exact G.line _ _ (osubst_hole_board hnN a ha)
    · exact G.zero _ (osubst_hole_res a ha)


/-- `ecore` for `osubst`: the cap bounds give an onto-FPHP evaluation. -/
theorem ocore (p : ℕ) [Fact p.Prime] {N n B Kc D : ℕ} (hD : 1 ≤ D) (hnN : n ≤ N) (κ : ℝ)
    (hker : ∀ s, Kc ≤ s → s ≤ Kc + D → (kerDim p (n + B) n s (Kc + D) : ℝ) ≤ κ)
    (hdim : (qDim p (n + B) n (Kc + D) (Kc + D) : ℝ) ≤
      2 * ((qDim p (n + B) n Kc (Kc + D) : ℝ) - (eSets (n + B) n D).card * κ))
    (hpos : ((eSets (n + B) n D).card : ℝ) * κ < qDim p (n + B) n Kc (Kc + D)) :
    Nonempty (OEval p (Fin (N + B)) (Fin N) D) :=
  let ⟨G⟩ := ecore p (σ := Fin (N + B) × Fin N) osubst osubst_unary hD κ hker hdim hpos
  ⟨G.toOEval hnN⟩

/-! ## The assembly -/

/-- Edge sets of a board inside `Var N` are no more than word sets. -/
lemma card_eSets_le {m n N : ℕ} (hm : m ≤ N + 1) (hn : n ≤ N) (D : ℕ) :
    (eSets m n D).card ≤ (wordSets N D).card := by
  let f : E m n ↪ Var N := ⟨fun e => (Fin.castLE hm e.1, Fin.castLE hn e.2), by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq, Fin.castLE_inj] at h
    rw [h.1, h.2]⟩
  refine card_le_card_of_injOn (fun G => G.map f) (fun G hG => ?_) (fun G _ G' _ h =>
    Finset.map_injective f h)
  simp only [eSets, wordSets, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hG ⊢
  rw [card_map]; exact hG

/-- `capB p L D` is a power of `p` in `(L + D, p (L + D)]`. -/
lemma capB_spec (p L D : ℕ) [Fact p.Prime] (h1 : 1 ≤ L + D) :
    (∃ k, capB p L D = p ^ k) ∧ L + D < capB p L D ∧ capB p L D ≤ p * (L + D) := by
  have hex : ∃ k, L + D < p ^ k := ⟨L + D, Nat.lt_pow_self (Fact.out : p.Prime).one_lt⟩
  refine ⟨⟨_, rfl⟩, Nat.find_spec hex, ?_⟩
  unfold capB
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, pow_zero]
    have := (Fact.out : p.Prime).one_lt
    nlinarith
  · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    have : p ^ Nat.find hex = p * p ^ (Nat.find hex - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this]
    exact Nat.mul_le_mul_left _ (not_lt.mp hmin)

/-- **Theorem B at `q = B`** (ONTO.md §1 with the caps of Theorem P): for `0 < γ < 1/10`
and large `N` there is a power `B = p^k` of `p` with `N^{3/16} ≤ B`, `⌊N^γ⌋ < B` and
`4B ≤ N`, and an evaluation of onto-FPHP^{N+B}_N through degree `⌊N^γ⌋`. -/
theorem ontoEvaluation (H : CitedInputs) (p : ℕ) [Fact p.Prime] (γ : ℝ) (hγ : 0 < γ)
    (hγ' : γ < 1/10) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ k : ℕ, (N : ℝ) ^ (3/16 : ℝ) ≤ p ^ k ∧ ⌊(N : ℝ) ^ γ⌋₊ < p ^ k ∧
      4 * p ^ k ≤ N ∧ Nonempty (OEval p (Fin (N + p ^ k)) (Fin N) ⌊(N : ℝ) ^ γ⌋₊) := by
  set α := γ + (1/2 - 5 * γ) / 8 with hα
  set β := (α + γ + (1/2 - 3 * α)) / 2 with hβ
  have h1 : γ < α := by rw [hα]; linarith
  have h2 : α + γ < β := by rw [hβ, hα]; linarith
  have h3 : β < 1/2 - 3 * α := by rw [hβ, hα]; linarith
  have hβ16 : β = 3/16 + γ/8 := by rw [hβ, hα]; ring
  have hp1 := (Fact.out : p.Prime).one_lt
  obtain ⟨c, hc, N₀, hN₀⟩ := caps_of_cited H p γ α β hγ h1 h2 h3
  obtain ⟨N₁, hN₁⟩ := eventually_numbers hγ (by linarith) h1 h2 hc
  refine ⟨max (max N₀ N₁) ((8 * p + 1) ^ 2), fun N hN => ?_⟩
  have hN0 : N₀ ≤ N := le_of_max_le_left (le_of_max_le_left hN)
  have hN1' : N₁ ≤ N := le_of_max_le_right (le_of_max_le_left hN)
  have hNp : (8 * p + 1) ^ 2 ≤ N := le_of_max_le_right hN
  obtain ⟨hD1, hτD, hWδ⟩ := hN₁ N hN1'
  have hcap := hN₀ N hN0
  dsimp only at hcap
  -- the numbers of `B`
  have hNr1 : (1 : ℝ) ≤ N := by
    have : 1 ≤ N := le_trans (by nlinarith) hNp
    exact_mod_cast this
  have hL1 : 1 ≤ ⌈(N : ℝ) ^ β⌉₊ + ⌊(N : ℝ) ^ γ⌋₊ := by omega
  obtain ⟨⟨k, hk⟩, hBlo, hBhi⟩ := capB_spec p ⌈(N : ℝ) ^ β⌉₊ ⌊(N : ℝ) ^ γ⌋₊ hL1
  have hsq : (N : ℝ) ^ β ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hNr1 (by linarith)
  have hsqγ : (N : ℝ) ^ γ ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hNr1 (by linarith)
  have hLr : (⌈(N : ℝ) ^ β⌉₊ : ℝ) ≤ Real.sqrt N + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  have hDr : (⌊(N : ℝ) ^ γ⌋₊ : ℝ) ≤ Real.sqrt N :=
    (Nat.floor_le (by positivity)).trans hsqγ
  have hx : (8 * p + 1 : ℝ) ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast hNp
  have hxx : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (by positivity)
  have h4B : 4 * capB p ⌈(N : ℝ) ^ β⌉₊ ⌊(N : ℝ) ^ γ⌋₊ ≤ N := by
    have : (4 * capB p ⌈(N : ℝ) ^ β⌉₊ ⌊(N : ℝ) ^ γ⌋₊ : ℝ) ≤ N := by
      have hb : (capB p ⌈(N : ℝ) ^ β⌉₊ ⌊(N : ℝ) ^ γ⌋₊ : ℝ) ≤
          p * ((⌈(N : ℝ) ^ β⌉₊ : ℝ) + ⌊(N : ℝ) ^ γ⌋₊) := by exact_mod_cast hBhi
      have hp0 : (0 : ℝ) ≤ p := by positivity
      have : (p : ℝ) * ((⌈(N : ℝ) ^ β⌉₊ : ℝ) + ⌊(N : ℝ) ^ γ⌋₊) ≤ p * (2 * Real.sqrt N + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hp0
      nlinarith
    exact_mod_cast this
  refine ⟨k, ?_, ?_, ?_, ?_⟩
  · have hk' : ((capB p ⌈(N : ℝ) ^ β⌉₊ ⌊(N : ℝ) ^ γ⌋₊ : ℕ) : ℝ) = (p : ℝ) ^ k := by
      exact_mod_cast hk
    rw [← hk']
    have : (N : ℝ) ^ (3/16 : ℝ) ≤ (N : ℝ) ^ β :=
      Real.rpow_le_rpow_of_exponent_le hNr1 (by rw [hβ16]; linarith)
    have : (N : ℝ) ^ β ≤ ⌈(N : ℝ) ^ β⌉₊ := Nat.le_ceil _
    have : ((⌈(N : ℝ) ^ β⌉₊ : ℕ) : ℝ) ≤ capB p ⌈(N : ℝ) ^ β⌉₊ ⌊(N : ℝ) ^ γ⌋₊ := by
      exact_mod_cast (by omega : ⌈(N : ℝ) ^ β⌉₊ ≤ capB p ⌈(N : ℝ) ^ β⌉₊ ⌊(N : ℝ) ^ γ⌋₊)
    linarith
  · rw [← hk]; omega
  · rw [← hk]; exact h4B
  · rw [← hk]
    generalize capB p ⌈(N : ℝ) ^ β⌉₊ ⌊(N : ℝ) ^ γ⌋₊ = B at hcap h4B
    obtain ⟨n, hn1, hn2, K, hKD, -, hs, hQ⟩ := hcap
    have hnN : n ≤ N := by omega
    have hE : ((eSets (n + B) n ⌊(N : ℝ) ^ γ⌋₊).card : ℝ) ≤
        (wordSets N ⌊(N : ℝ) ^ γ⌋₊).card := by
      exact_mod_cast card_eSets_le (by omega) hnN _
    have hHpos : (1 : ℝ) ≤ HH n B K := by exact_mod_cast one_le_HH n B K
    have hδ := Real.exp_pos (-c * (N : ℝ) ^ (β - α))
    have hκ : 0 ≤ Real.exp (-c * (N : ℝ) ^ (β - α)) * HH n B K := by positivity
    have hEκ := mul_le_mul_of_nonneg_right hE hκ
    refine ocore p hD1 hnN (Real.exp (-c * (N : ℝ) ^ (β - α)) * HH n B K)
      (fun s hs1 hs2 => (hs s hs1 hs2).2) ?_ ?_
    · have hK := (hs K le_rfl (by omega)).1
      have he : Real.exp ((N : ℝ) ^ (-α) * ⌊(N : ℝ) ^ γ⌋₊) < 1.8 :=
        (Real.exp_le_exp.mpr hτD).trans_lt exp_half_lt
      nlinarith
    · have hK := (hs K le_rfl (by omega)).1
      nlinarith


/-! ## Onto-FPHP as a formula, block copies, and the lower bounds -/

/-- Onto functional pigeonhole with pigeons `P` and holes `H`: the perfect matching
formula of the complete bipartite graph. -/
def ontoFPHP (P H : Type) [Fintype P] [Fintype H] : CNF (P × H) :=
  GOnto (fun (_ : P) (_ : H) => True)

/-- An `OEval` is a Definition W evaluation of onto-FPHP. -/
def OEval.toOnto {p : ℕ} [Fact p.Prime] {P H : Type} [Fintype P] [Fintype H] {D : ℕ}
    (E : OEval p P H D) (hD : 2 ≤ D) : WEval p (ontoFPHP P H) D :=
  E.toFEval.toWEval.gonto hD _ (fun y => {y}) (fun _ => false)
    (fun y x hx x' hx' hne => absurd ((mem_singleton.mp hx).trans (mem_singleton.mp hx').symm)
      hne)
    X (fun y => by simp)
    (fun l => by rw [Finset.filter_true]; exact E.total l)
    (fun r => by rw [Finset.filter_true]; exact E.onto r)
    (fun l r r' hne _ _ => E.func l r r' hne) (fun l l' r hne _ _ => E.coll l l' r hne)

section OBlocks
variable {p : ℕ} [Fact p.Prime] {P H : Type} [Fintype P] [Fintype H] (k : ℕ) (R : Type)
  [Fintype R]

/-- **Lemma B for onto-FPHP.**  `k` block copies of an onto evaluation, plus `R` reserved
pairs, is an onto evaluation (EVERY-SURPLUS.md §2(a)). -/
def OEval.blocks {D : ℕ} (E : OEval p P H D) (hD : 2 ≤ D) :
    OEval p (Fin k × P ⊕ R) (Fin k × H ⊕ R) D where
  toFEval := E.toFEval.blocks k R hD
  onto := by
    intro h v hv
    show E.A.ev (bind₁ (blockSubst (p := p) k R) ((∑ i, X (i, h)) - 1)) v = 0
    rcases h with ⟨g, a⟩ | r
    · convert E.onto a v hv using 3
      simp only [map_sub, map_sum, bind₁_X_right, map_one, Fintype.sum_sum_type,
        Fintype.sum_prod_type, bS_ll, bS_rr, bS_lr, bS_rl]
      simp [Finset.sum_ite_eq']
    · have : bind₁ (blockSubst (p := p) (P := P) (H := H) k R)
          ((∑ π, X (π, Sum.inr r)) - 1) = 0 := by
        simp only [map_sub, map_sum, bind₁_X_right, map_one, Fintype.sum_sum_type,
          Fintype.sum_prod_type, bS_ll, bS_rr, bS_lr, bS_rl]
        simp
      rw [this, map_zero]; rfl

end OBlocks

-- Legacy alternate theorem omitted from the endpoint-specific independent port.




























-- Legacy alternate theorem omitted from the endpoint-specific independent port.

















end TheoremP
