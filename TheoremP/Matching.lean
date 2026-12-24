module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-!
# The matching algebra and its relations (paper §3, Lemmas 3.1–3.2; notes PHP-ODD §2)

The board has rows `Fin m` and columns `Fin n` (in the paper `m = n + B`).
Elements of the algebra `𝓜` are finitely supported `K`-combinations of edge sets;
a basis vector is nonzero in the algebra only on partial matchings.
Multiplication by the one-edge matching `x_e` is the linear map `xmul e`:
`M ↦ M ∪ {e}` if that is a matching, `0` otherwise.

A *vertex* is a row (`Sum.inl v`) or a column (`Sum.inr c`).  For a matching `M`
free at a vertex `w`, the relation is `ρ_{M,w} = M − ∑_{e at w} x_e M`.
`R t` is spanned by the `ρ_{M,w}` with `|M| < t`.

* `xmul_mem_R` (Lemma 1 = paper Lemma 3.1): `x_e R_s ⊆ R_{s+1}`.
* `R_mono`: `R_s ⊆ R_t` for `s ≤ t`.
* `empty_mem_R` (Lemma O): if `m − n` is a unit of `K`, then `∅ ∈ R_t` for `t ≥ 1`,
  so the class of `∅` vanishes in every quotient `Q_t`.

Written by the Lean thread "Formalize Theorem P in Lean" (account 3), 21 Dec 2026.
-/

noncomputable section
open Classical Finset

namespace TheoremP.Matching

variable {m n : ℕ}

/-- Edges of the board. -/
abbrev E (m n : ℕ) := Fin m × Fin n

/-- A vertex of the board: a row or a column. -/
abbrev Vtx (m n : ℕ) := Fin m ⊕ Fin n

/-- The edge `e` is incident to the vertex `w`. -/
def At (w : Vtx m n) (e : E m n) : Prop :=
  match w with
  | .inl v => e.1 = v
  | .inr c => e.2 = c

/-- A partial matching: two edges share a row iff they share a column. -/
def IsMatching (M : Finset (E m n)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, (e.1 = f.1 ↔ e.2 = f.2)

/-- `w` is free in `M`. -/
def Free (M : Finset (E m n)) (w : Vtx m n) : Prop := ∀ e ∈ M, ¬ At w e

lemma IsMatching.mono {M M' : Finset (E m n)} (h : M ⊆ M') (hm : IsMatching M') :
    IsMatching M := fun e he f hf => hm e (h he) f (h hf)

/-- Two distinct edges at one vertex never lie in a common matching. -/
lemma not_matching_of_at {M : Finset (E m n)} {w : Vtx m n} {e f : E m n}
    (he : e ∈ M) (hf : f ∈ M) (hew : At w e) (hfw : At w f) (hne : e ≠ f) :
    ¬ IsMatching M := by
  intro hm
  have := hm e he f hf
  apply hne
  cases w with
  | inl v => exact Prod.ext (by simp_all [At]) (this.mp (by simp_all [At]))
  | inr c => exact Prod.ext (this.mpr (by simp_all [At])) (by simp_all [At])

variable (K : Type*) [CommRing K]

/-- The underlying module of the matching algebra. -/
abbrev Alg (m n : ℕ) := Finset (E m n) →₀ K

/-- The basis vector of an edge set. -/
abbrev bas (M : Finset (E m n)) : Alg K m n := Finsupp.single M 1

/-- Multiplication by `x_e`. -/
def xmul (e : E m n) : Alg K m n →ₗ[K] Alg K m n :=
  Finsupp.linearCombination K
    (fun M => if IsMatching (insert e M) then Finsupp.single (insert e M) 1 else 0)

variable {K}

lemma xmul_single (e : E m n) (M : Finset (E m n)) (k : K) :
    xmul K e (Finsupp.single M k) =
      if IsMatching (insert e M) then Finsupp.single (insert e M) k else 0 := by
  rw [xmul, Finsupp.linearCombination_single]
  split_ifs <;> simp

lemma xmul_comm_single (e f : E m n) (M : Finset (E m n)) :
    xmul K e (xmul K f (bas K M)) = xmul K f (xmul K e (bas K M)) := by
  have hc : insert e (insert f M) = insert f (insert e M) := Finset.insert_comm e f M
  have s1 : insert e M ⊆ insert e (insert f M) := insert_subset_insert e (subset_insert f M)
  have s2 : insert f M ⊆ insert e (insert f M) := subset_insert _ _
  by_cases h1 : IsMatching (insert f M) <;> by_cases h2 : IsMatching (insert e M) <;>
    simp only [bas, xmul_single, h1, h2, ite_true, ite_false, map_zero]
  · rw [hc]
  · rw [ite_eq_right_iff.mpr fun h => absurd (h.mono s1) h2]
  · rw [eq_comm, ite_eq_right_iff.mpr fun h => absurd (h.mono (hc ▸ s2)) h1]

/-- The edges at a vertex. -/
def edgesAt (w : Vtx m n) : Finset (E m n) := univ.filter (At w)

variable (K)

/-- The relation `ρ_{M,w} = M − ∑_{e at w} x_e M`. -/
def rho (M : Finset (E m n)) (w : Vtx m n) : Alg K m n :=
  bas K M - ∑ e ∈ edgesAt w, xmul K e (bas K M)

/-- The relation space `R_t`. -/
def R (t : ℕ) : Submodule K (Alg K m n) :=
  Submodule.span K {x | ∃ M w, IsMatching M ∧ M.card < t ∧ Free M w ∧ x = rho K M w}

/-- The span `A_t` of the matchings of size at most `t`. -/
def A (t : ℕ) : Submodule K (Alg K m n) :=
  Submodule.span K {x | ∃ M, IsMatching M ∧ M.card ≤ t ∧ x = bas K M}

variable {K}

lemma R_mono {s t : ℕ} (h : s ≤ t) : R K (m := m) (n := n) s ≤ R K t := by
  apply Submodule.span_mono
  rintro x ⟨M, w, hm, hc, hf, rfl⟩
  exact ⟨M, w, hm, by omega, hf, rfl⟩

/-- **Lemma 1 (paper Lemma 3.1).** Multiplication by an edge raises the cap by one. -/
theorem xmul_mem_R (e : E m n) {s : ℕ} {x : Alg K m n} (hx : x ∈ R K s) :
    xmul K e x ∈ R K (s + 1) := by
  suffices h : Submodule.map (xmul K e) (R K s) ≤ R K (s + 1) from h ⟨x, hx, rfl⟩
  rw [R, Submodule.map_span_le]
  rintro _ ⟨M, w, hm, hc, hfree, rfl⟩
  simp only [rho, map_sub, map_sum]
  by_cases hM : IsMatching (insert e M)
  · by_cases hew : At w e
    · -- case 2: `e` sits at `w`; the relation maps to zero
      have hsum : ∑ f ∈ edgesAt w, xmul K e (xmul K f (bas K M)) = bas K (insert e M) := by
        rw [Finset.sum_eq_single e]
        · simp [bas, xmul_single, hM]
        · intro f hf hfe
          by_cases h1 : IsMatching (insert f M)
          · simp only [bas, xmul_single, h1, ite_true]
            rw [ite_eq_right_iff.mpr fun h2 => absurd h2 (not_matching_of_at (mem_insert_self e _)
              (mem_insert_of_mem (mem_insert_self f M)) hew
              (by simpa [edgesAt] using hf) (Ne.symm hfe))]
          · simp [bas, xmul_single, h1]
        · intro he; exact absurd (by simpa [edgesAt] using hew) he
      rw [hsum]; simp [bas, xmul_single, hM]
    · -- case 3: the relation of `M ∪ e`
      have hfree' : Free (insert e M) w := by
        intro f hf; rw [mem_insert] at hf; rcases hf with rfl | hf
        · exact hew
        · exact hfree f hf
      refine Submodule.subset_span ⟨insert e M, w, hM, ?_, hfree', ?_⟩
      · have := card_insert_le e M; omega
      · simp only [rho]
        rw [show xmul K e (bas K M) = bas K (insert e M) by simp [bas, xmul_single, hM]]
        congr 1
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [xmul_comm_single]
        simp [bas, xmul_single, hM]
  · -- case 1: `e` is incompatible with `M`; everything vanishes
    have h0 : xmul K e (bas K M) = 0 := by simp [bas, xmul_single, hM]
    have h1 : ∀ f, xmul K e (xmul K f (bas K M)) = 0 := by
      intro f; rw [xmul_comm_single, h0, map_zero]
    simp [h0, h1]

/-- **Lemma O.** The row relations minus the column relations of `∅` give `(m − n) · ∅`. -/
lemma rows_sub_cols :
    ∑ v : Fin m, rho K (∅ : Finset (E m n)) (.inl v) -
      ∑ c : Fin n, rho K (∅ : Finset (E m n)) (.inr c) =
    ((m : K) - n) • bas K (∅ : Finset (E m n)) := by
  have hx : ∀ e : E m n, xmul K e (bas K ∅) = bas K {e} := by
    intro e; simp [bas, xmul_single, IsMatching]
  have hr : ∀ v : Fin m, ∑ e ∈ edgesAt (.inl v : Vtx m n), xmul K e (bas K ∅) =
      ∑ c : Fin n, bas K {(v, c)} := by
    intro v
    simp only [hx]
    refine Finset.sum_nbij' (fun e => e.2) (fun c => (v, c)) ?_ ?_ ?_ ?_ ?_ <;>
      simp_all [edgesAt, At]
  have hc : ∀ c : Fin n, ∑ e ∈ edgesAt (.inr c : Vtx m n), xmul K e (bas K ∅) =
      ∑ v : Fin m, bas K {(v, c)} := by
    intro c
    simp only [hx]
    refine Finset.sum_nbij' (fun e => e.1) (fun v => (v, c)) ?_ ?_ ?_ ?_ ?_ <;>
      simp_all [edgesAt, At]
  simp only [rho, Finset.sum_sub_distrib, hr, hc]
  rw [Finset.sum_comm (f := fun c v => bas K {(v, c)})]
  simp [sub_smul]

/-- **Lemma O.** If `m − n` is a unit in `K`, the empty matching lies in `R_t` (`t ≥ 1`). -/
theorem empty_mem_R {t : ℕ} (ht : 1 ≤ t) (hB : IsUnit ((m : K) - n)) :
    bas K (∅ : Finset (E m n)) ∈ R K t := by
  have hmem : ∀ w : Vtx m n, rho K (∅ : Finset (E m n)) w ∈ R K t := fun w =>
    Submodule.subset_span ⟨∅, w, by simp [IsMatching], by simp; omega, by simp [Free], rfl⟩
  have hsum : ((m : K) - n) • bas K (∅ : Finset (E m n)) ∈ R K t := by
    rw [← rows_sub_cols]
    exact Submodule.sub_mem _ (Submodule.sum_mem _ fun v _ => hmem _)
      (Submodule.sum_mem _ fun c _ => hmem _)
  obtain ⟨u, hu⟩ := hB
  have := Submodule.smul_mem _ (↑u⁻¹ : K) hsum
  rwa [smul_smul, ← hu, Units.inv_mul, one_smul] at this

end TheoremP.Matching
