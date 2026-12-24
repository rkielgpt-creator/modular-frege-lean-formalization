module

public import TheoremP.D9FictDec

@[expose] public section

/-!
# `OrderOK` and `hlen` for the witness tree side (inputs of `hinj_of_split`)

Prior art checked (23 Dec, 00:00 UTC): `D9HinjSplit.hinj_of_split` takes `S.OrderOK Z` and
`hlen` as hypotheses; no proof on main.  `orderOf_length` (D9H2Top) gives the length of the
order; `transcripts_length` (D9Fict) the length of a transcript.  No other seat's file is
edited.

* `orderOK_supWit`: the order of the `supWit` tree side lists exactly the edges of `T`
  (`orderOf log T = star answers ++ rest of T`, star answers in `T` by `supWit_treeStars`).
* `hlen_supWit`: every fictitious-label list has length `flen ρ T = |slots of s₀|`.
* `hinj_supWit`: `hinj` for the `supWit` tree side from `EdgeBase` alone (`FictDecodable` by
  `fictDecodable_supWit`).

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
23 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching TheoremP.Mobius.Deferred

variable {m n b : ℕ}

/-- The order's edges are those of `T`, when the star answers lie in `T`. -/
lemma orderOf_toFinset {a c : ℕ} (log : List (Step a c)) (T : Finset (E a c))
    (hst : TreeStars log T) : (Deferred.orderOf log T).toFinset = T := by
  ext e
  rw [Deferred.orderOf, List.mem_toFinset, List.mem_append, mem_toList, mem_filter]
  constructor
  · rintro (h | h)
    · exact hst.2 e h
    · exact h.1
  · intro h
    by_cases he : e ∈ logStars log.reverse
    · exact Or.inl he
    · exact Or.inr ⟨h, he⟩

section
variable (ks kt D : ℕ)
    (fam : Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (bit : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)
    (tagRest : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Fin 4 × Bool)

/-- **`OrderOK`** for the witness tree side. -/
theorem orderOK_supWit (Z : Set (Σ _ : Restriction (m+b) m (n+b) n, Finset (E (n+b) n)))
    (hZ : ∀ x ∈ Z, x.2 ∈ supportFamily n b ks kt D (fam x.1) (query x.1) (sat x.1)) :
    (TreeSide.ofLog (fun ρ _ => fam ρ) (fun ρ T => (supWit ks kt D fam query sat ⟨ρ, T⟩).log)
      (fun ρ T => (supWit ks kt D fam query sat ⟨ρ, T⟩).used₀) bit tagRest).OrderOK Z :=
  fun x hx => orderOf_toFinset _ _ (supWit_treeStars ks kt D fam query sat x (hZ x hx))

/-- The label count of the witness tree side. -/
def flenW (ρ : Restriction (m+b) m (n+b) n) (T : Finset (E (n+b) n)) : ℕ :=
  (s₀ (fam ρ) (supWit ks kt D fam query sat ⟨ρ, T⟩).log
    (supWit ks kt D fam query sat ⟨ρ, T⟩).used₀).slots.length

/-- **`hlen`** for the witness tree side (on any `Z`). -/
theorem hlen_supWit (Z : Set (Σ _ : Restriction (m+b) m (n+b) n, Finset (E (n+b) n))) :
    ∀ y ∈ Inputs (TreeSide.ofLog (fun ρ _ => fam ρ)
        (fun ρ T => (supWit ks kt D fam query sat ⟨ρ, T⟩).log)
        (fun ρ T => (supWit ks kt D fam query sat ⟨ρ, T⟩).used₀) bit tagRest) Z,
      y.2.length = flenW ks kt D fam query sat y.1.1 y.1.2 :=
  fun y hy => transcripts_length CState.opts CState.next _ _ y.2 hy.2

/-- **`hinj` for the witness tree side from `EdgeBase` alone.** -/
theorem hinj_supWit {W : Type}
    (word : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → W)
    (hrest : ∀ ρ T e, (tagRest ρ T e).1 ≠ 0)
    (Z : Set (Σ _ : Restriction (m+b) m (n+b) n, Finset (E (n+b) n)))
    (hZ : ∀ x ∈ Z, x.2 ∈ supportFamily n b ks kt D (fam x.1) (query x.1) (sat x.1))
    (hE : EdgeBase
      (EncData.ofRestriction (fun ρ T => centersAux (supWit ks kt D fam query sat ⟨ρ, T⟩).log.reverse)
        word)
      (TreeSide.ofLog (fun ρ _ => fam ρ) (fun ρ T => (supWit ks kt D fam query sat ⟨ρ, T⟩).log)
        (fun ρ T => (supWit ks kt D fam query sat ⟨ρ, T⟩).used₀) bit tagRest) Z) :
    Set.InjOn (enc
      (EncData.ofRestriction (fun ρ T => centersAux (supWit ks kt D fam query sat ⟨ρ, T⟩).log.reverse)
        word)
      (TreeSide.ofLog (fun ρ _ => fam ρ) (fun ρ T => (supWit ks kt D fam query sat ⟨ρ, T⟩).log)
        (fun ρ T => (supWit ks kt D fam query sat ⟨ρ, T⟩).used₀) bit tagRest))
      (Inputs (TreeSide.ofLog (fun ρ _ => fam ρ)
        (fun ρ T => (supWit ks kt D fam query sat ⟨ρ, T⟩).log)
        (fun ρ T => (supWit ks kt D fam query sat ⟨ρ, T⟩).used₀) bit tagRest) Z) :=
  hinj_of_split _ _ Z (orderOK_supWit ks kt D fam query sat bit tagRest Z hZ)
    (flenW ks kt D fam query sat) (hlen_supWit ks kt D fam query sat bit tagRest Z) hE
    (fictDecodable_supWit ks kt D fam query sat bit tagRest hrest word Z hZ)
end

end TheoremP.Mobius.Stage
