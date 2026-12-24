module

public import TheoremP.FirstMatching

@[expose] public section

/-!
# The first matching relabelled to `Fin (m+b) × Fin m` (input `hJ` of `hLy_sampling`)

Prior art checked (23 Dec, 00:05 UTC): `Light.first_matching` (thread "Finish the formal
stronger-exponent theorem") gives, on a `(2M+b) × 2M` board with `≤ 2^r` sets, a matching `H`
leaving rows `U` (`|U| = M+b`) and columns `V` (`|V| = M`) with every unhit set having
`≤ 4096 t M` edges in `U × V`.  `hLy_sampling` (D9GoodSample) and `d9_main` take the sets on
`Fin (m+b) × Fin m` with `hJ : (J i ∩ univ ×ˢ univ).card ≤ 4096 t m`.  No relabelling exists on
main.  `FirstMatching.lean` is not edited.

The text: MixedSwitching (MS) at 31605cfd, l. 7: "Take a matching of `M` edges so that on the
remaining `M`-board each unhit forbidden set `J` has `≤ 4096tM` edges."  The remaining board is
`U × V`; it is relabelled to `Fin (M+b) × Fin M` by any bijections, so `m = M` in `hJ`.

* `finEmb`: an embedding `Fin k ↪ α` onto a finset of size `k`.
* `relab eU eV F`: the pull-back of `F` to `Fin (M+b) × Fin M`; `card_relab_le`: its size is at
  most `|F ∩ U × V|` (the map is injective into `U × V`); `mem_relab`.
* `first_matching_fin`: the first matching with the remaining board relabelled, and `hJ` for
  every unhit set, in the exact form of `hLy_sampling`/`d9_main`.

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
23 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Light
open Finset Classical

variable {α β ι : Type} [DecidableEq α] [DecidableEq β]

/-- An embedding of `Fin k` onto a finset of size `k`. -/
def finEmb (X : Finset α) {k : ℕ} (hk : X.card = k) : Fin k ↪ α :=
  ((finCongr hk.symm).trans X.equivFin.symm).toEmbedding.trans (Function.Embedding.subtype _)

lemma finEmb_mem (X : Finset α) {k : ℕ} (hk : X.card = k) (i : Fin k) : finEmb X hk i ∈ X := by
  simp [finEmb]

lemma finEmb_surj (X : Finset α) {k : ℕ} (hk : X.card = k) (x : α) (hx : x ∈ X) :
    ∃ i, finEmb X hk i = x := by
  refine ⟨(finCongr hk) (X.equivFin ⟨x, hx⟩), ?_⟩
  simp [finEmb]

/-- The pull-back of a set of edges to `Fin p × Fin q`. -/
def relab {p q : ℕ} (eU : Fin p ↪ α) (eV : Fin q ↪ β) (F : Finset (α × β)) :
    Finset (Fin p × Fin q) :=
  univ.filter fun x => (eU x.1, eV x.2) ∈ F

lemma mem_relab {p q : ℕ} (eU : Fin p ↪ α) (eV : Fin q ↪ β) (F : Finset (α × β))
    (x : Fin p × Fin q) : x ∈ relab eU eV F ↔ (eU x.1, eV x.2) ∈ F := by
  simp [relab]

/-- **The pull-back has at most `|F ∩ U × V|` edges.** -/
theorem card_relab_le {p q : ℕ} {U : Finset α} {V : Finset β} (eU : Fin p ↪ α) (eV : Fin q ↪ β)
    (hU : ∀ i, eU i ∈ U) (hV : ∀ j, eV j ∈ V) (F : Finset (α × β)) :
    (relab eU eV F ∩ univ ×ˢ univ).card ≤ (F ∩ U ×ˢ V).card := by
  rw [show relab eU eV F ∩ univ ×ˢ univ = relab eU eV F by simp]
  refine card_le_card_of_injOn (fun x => (eU x.1, eV x.2)) (fun x hx => ?_) ?_
  · rw [mem_coe, mem_relab] at hx
    exact mem_coe.2 (mem_inter.2 ⟨hx, mem_product.2 ⟨hU _, hV _⟩⟩)
  · intro x _ y _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (eU.injective h.1) (eV.injective h.2)

/-- **The first matching on `Fin (M+b) × Fin M`** (MS l. 7): `hJ` in the form of
`hLy_sampling`, for every set that the matching leaves unhit. -/
theorem first_matching_fin {F : ι → Finset (α × β)} {I : Finset ι} {X : Finset α}
    {Y : Finset β} {M t b r : ℕ} (ht : t = 6*(r+1)) (hI : I.card ≤ 2^r) (hM : 0 < M)
    (hb : b ≤ M) (hX : X.card = 2*M + b) (hY : Y.card = 2*M) :
    ∃ H U V, Restricts X Y M H U V ∧ ∃ (eU : Fin (M+b) ↪ α) (eV : Fin M ↪ β),
      (∀ i, eU i ∈ U) ∧ (∀ x ∈ U, ∃ i, eU i = x) ∧ (∀ j, eV j ∈ V) ∧ (∀ y ∈ V, ∃ j, eV j = y) ∧
      ∀ i ∈ I, Disjoint (F i) H → (relab eU eV (F i) ∩ univ ×ˢ univ).card ≤ 4096*t*M := by
  obtain ⟨H, U, V, hr, hu, hv, h⟩ := first_matching (F := F) ht hI hM hb hX hY
  refine ⟨H, U, V, hr, finEmb U hu, finEmb V hv, finEmb_mem U hu, finEmb_surj U hu,
    finEmb_mem V hv, finEmb_surj V hv, fun i hi hd => ?_⟩
  exact (card_relab_le _ _ (finEmb_mem U hu) (finEmb_mem V hv) (F i)).trans (h i hi hd)

end TheoremP.Light
