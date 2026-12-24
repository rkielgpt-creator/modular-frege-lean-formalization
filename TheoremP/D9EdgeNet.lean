module

public import TheoremP.D9Link
public import TheoremP.D9WordIdx

@[expose] public section

/-!
# The stage families of `EdgeBaseF` over `FbNet` (lead's ruling, 23 Dec)

HELD (H10). Second Lean seat, P vs NP team (account 3), 23 Dec 2026. Trust: F once built.

`EdgeBaseF` is stated over the full-board base families `FbNet r G mk Hb i` (`D9Link`), with
stages indexed by `aliveFamily ρ (FbNet … i)` (`D9Agree`). `netLists` stays unfiltered.

* `stageFamNet ρ i := aliveFamily ρ (FbNet r G mk Hb i)`.
* `stageFamNet_sublist`: it is a sublist of `FD r (netLists …) i ρ` (`FD_pull`).
* `fullScan_net`: the decoder's full-board scan of `FbNet … i` (all of it) agrees with the
  restricted scan of `stageFamNet ρ i`, with indices shifted (`firstPass_pull_all`).
* `TermTrue J x`: the term is true at the 0/1 point `x` (every dense vertex covered in `x` by an
  allowed edge, and `C` misses `x`).
* `killed_false`: a term killed by ρ is false at every matching `x ⊇ ρ.fixed`.
* `eval_stageFamNet`: **the restricted formula.** At any extension `r.extend x'` of ρ (a
  matching), the OR of the full-board family `FbNet … i` equals the OR of `stageFamNet ρ i`
  at `x'`. Killed terms are false there (text: "set to 0").

**Lead's ruling (00:19 UTC), option (a).** The H2 tree runs on `stageFamNet ρ i`. `FD_pull` stays
the syntactic link, and no `hK`/`hAlive` input is used. (`Term.pull` drops ρ-covered dense
vertices, so a killed term can pull to a passing term. That is why the unfiltered `FD` cannot
be the tree's family.)
-/

noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF

variable {a b m n : ℕ}

lemma aliveFamily_sublist (r : Restriction a b m n) (Fb : List (Term a b)) :
    (aliveFamily r Fb).Sublist (Fb.map (Term.pull r)) :=
  (List.filter_sublist).map _


/-- The term is true at the 0/1 point `x`. -/
def TermTrue {a c : ℕ} (J : Term a c) (x : Finset (E a c)) : Prop :=
  DenseOK J.H J.A x ∧ Disjoint J.C x

/-- **A killed term is false** at every matching extending ρ's fixed edges. -/
theorem killed_false (r : Restriction a b m n) (J : Term a b) (hk : ¬ Alive r J)
    {x : Finset (E a b)} (hm : IsMatching x) (hx : r.fixed ⊆ x) : ¬ TermTrue J x := by
  rintro ⟨hD, hC⟩
  apply hk
  refine ⟨fun w hw f hf hat => ?_, Finset.disjoint_of_subset_left hx (disjoint_comm.1 hC)⟩
  obtain ⟨e, he, hat', hA⟩ := hD w hw
  by_contra hfA
  exact not_matching_of_at he (hx hf) hat' hat (fun h => hfA (h ▸ hA)) hm

/-- For an alive term, truth at the extension is truth of the pull. -/
lemma termTrue_pull (r : Restriction a b m n) (J : Term a b) (hal : Alive r J)
    (x : Finset (E m n)) : TermTrue J (r.extend x) ↔ TermTrue (Term.pull r J) x := by
  unfold TermTrue
  rw [denseOK_pull r J hal, diffuse_pull r J hal]

/-- **The restricted formula**: the OR over `Fb` at `r.extend x` is the OR over
`aliveFamily r Fb` at `x`. -/
theorem eval_aliveFamily (r : Restriction a b m n) (Fb : List (Term a b)) (x : Finset (E m n))
    (hm : IsMatching (r.extend x)) :
    (∃ J ∈ Fb, TermTrue J (r.extend x)) ↔ ∃ J' ∈ aliveFamily r Fb, TermTrue J' x := by
  constructor
  · rintro ⟨J, hJ, ht⟩
    have hal : Alive r J := by
      by_contra hk
      exact killed_false r J hk hm subset_union_left ht
    exact ⟨Term.pull r J, List.mem_map.2 ⟨J, List.mem_filter.2 ⟨hJ, by simpa using hal⟩, rfl⟩,
      (termTrue_pull r J hal x).1 ht⟩
  · rintro ⟨J', hJ', ht⟩
    obtain ⟨J, hJ, rfl⟩ := List.mem_map.1 hJ'
    obtain ⟨hJ, hal⟩ := List.mem_filter.1 hJ
    have hal : Alive r J := by simpa using hal
    exact ⟨J, hJ, (termTrue_pull r J hal x).2 ht⟩

section Net
variable {p d : ℕ} {σ ι : Type} [LinearOrder ι]

/-- The stage family of `EdgeBaseF` at `(ρ, i)`. -/
def stageFamNet (r : ℕ) (G : Net p σ ι d) (mk : ι → Finset (E (m+b) m))
    (Hb : ι → Finset (Vtx (m+b) m)) (ρ : Restriction (m+b) m (n+b) n)
    (i : ι × Fin (5 * 2^r + 2)) : List (Term (n+b) n) :=
  aliveFamily ρ (FbNet r G mk Hb i)

theorem stageFamNet_sublist (r : ℕ) (G : Net p σ ι d) (mk : ι → Finset (E (m+b) m))
    (Hb : ι → Finset (Vtx (m+b) m)) (ρ : Restriction (m+b) m (n+b) n)
    (i : ι × Fin (5 * 2^r + 2)) :
    (stageFamNet r G mk Hb ρ i).Sublist (FD r (netLists n G mk Hb) i ρ) := by
  rw [FD_pull]; exact aliveFamily_sublist ρ _

/-- **The decoder's scan over `FbNet`**: the full-board scan of all of `FbNet … i` with
`passEFull` agrees with the restricted scan of `stageFamNet ρ i`. -/
theorem fullScan_net (r : ℕ) (G : Net p σ ι d) (mk : ι → Finset (E (m+b) m))
    (Hb : ι → Finset (Vtx (m+b) m)) (ρ : Restriction (m+b) m (n+b) n)
    (i : ι × Fin (5 * 2^r + 2)) (Eset U Pst seg : Finset (E (n+b) n)) (i0 : ℕ) :
    firstPass (passE Eset U Pst seg) (stageFamNet r G mk Hb ρ i) i0 =
      (firstPassB (passEFull ρ Eset U Pst seg) (FbNet r G mk Hb i) 0).map (fun q =>
        (i0 + (((FbNet r G mk Hb i).take q.1).filter fun x => decide (Alive ρ x)).length,
          Term.pull ρ q.2)) := by
  rw [stageFamNet, firstPass_pull_all ρ Eset U Pst seg _ i0 0]
  simp

/-- **`eval_stageFamNet`** (lead's step 1): at any extension of ρ, the OR of `FbNet … i` equals
the OR of the stage family `stageFamNet ρ i`. -/
theorem eval_stageFamNet (r : ℕ) (G : Net p σ ι d) (mk : ι → Finset (E (m+b) m))
    (Hb : ι → Finset (Vtx (m+b) m)) (ρ : Restriction (m+b) m (n+b) n)
    (i : ι × Fin (5 * 2^r + 2)) (x : Finset (E (n+b) n)) (hm : IsMatching (ρ.extend x)) :
    (∃ J ∈ FbNet r G mk Hb i, TermTrue J (ρ.extend x)) ↔
      ∃ J' ∈ stageFamNet r G mk Hb ρ i, TermTrue J' x :=
  eval_aliveFamily ρ _ x hm

end Net
end TheoremP.Mobius.Stage
