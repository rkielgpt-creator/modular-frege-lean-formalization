module

public import TheoremP.D9TreeUnion
public import TheoremP.D9Labels
public import TheoremP.D9FailLeaves
public import TheoremP.D9CutFamily
public import TheoremP.D9TotSplit
public import TheoremP.D9BlockHeight

@[expose] public section

/-!
# The tree union identity for the stage trees (MixedTransfer l. 37–42, instantiated)

Prior art checked (22 Dec, 21:36 UTC): `D9TreeUnion.tree_union` (this seat) is generic in the
tree; the second Lean seat's `winner_succ_k` / `root_labels` / `root_deg` (`D9Labels`) and
`root_leaves_family` (`D9CutFamily`), and the third seat's `root_failure_zeroAt`
(`D9FailLeaves`), give its leaf hypotheses for `Stage.root`.  No file states the instantiation.

`stage_union`: for families `F`, `G` and `U ⊆ E`, the trees `root E U k F`, `root E U k G`,
`root E U k (F ++ G)` satisfy, under `X_E`,
`X_E·(f_{F++G} − (f_F + f_G − f_F f_G)) ≡ 0` at level `a + 2k`, where `f` is the
existence-of-success leaf sum (`anySuccess`) — given the decoder's tails on the three global
families (H2) and the three partitions `X_E(1 − f − n) ≡ 0` (step 1, second Lean seat).  The
certificate at a success-`j` leaf is `ℓ = en_U(J)·unhit C(J)` for its winner `J = family[j]`.

Written by the thread "Check the research companion against the repo" (account 3),
22 Dec 2026.  Trust: F once built.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Leaves
open Finset MvPolynomial Matching Classical ModFrege Stage Graded

variable {m n p : ℕ} [Fact p.Prime]

lemma AtLeaves.forall {α β : Type} {q : Poly p (E m n) → Poly p (E m n)}
    {Q : β → α → Poly p (E m n) → Prop} (t : TTree m n α) :
    ∀ {acc}, (∀ b, AtLeaves q (Q b) acc t) → AtLeaves q (fun a P => ∀ b, Q b a P) acc t := by
  induction t with
  | leaf a => intro acc h b; exact h b
  | dead => intro acc _; trivial
  | test e t0 t1 ih0 ih1 =>
    intro acc h; exact ⟨ih0 fun b => (h b).1, ih1 fun b => (h b).2⟩
  | star w c ih => intro acc h e he; exact ih e fun b => h b e he
  | force e t ih => intro acc h; exact ih h
  | absent e t ih => intro acc h; exact ih h
  | cut t ih => intro acc h; exact ih h

lemma anySuccess_ne {l : Label m n} (h : anySuccess (p := p) l ≠ 0) : ∃ j, l.1 = .success j := by
  obtain ⟨o, st⟩ := l
  cases o <;> simp [anySuccess] at h ⊢

variable {σ : Type} {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ} {v : Alg (ZMod p) m n}

/-- Leaf degrees of the stage tree after renaming. -/
lemma root_deg_rename (Eset U : Finset (E m n)) (k : ℕ) (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n)) :
    AtLeaves (TTree.mcut k) (fun (_ : Label m n) P => (rename x P).totalDegree ≤ k)
      (1 : Poly p (E m n)) (root Eset U k family query sat) :=
  AtLeaves.mono _ (fun _ _ h => (totalDegree_rename_le _ _).trans h) _ _
    (root_deg k Eset U family query sat)

/-- **Success certificates for any family**: at every success leaf the winner `J` gives
`ℓ = en_U(J)·unhit C(J)` with `X_E(1 − ℓ)·acc ≡ 0`, and `ℓ` has every property `K` that all
terms of the family give. -/
theorem succ_cert (hx : EdgeMap S x) (Eset U : Finset (E m n)) (k : ℕ)
    (family : List (Term m n)) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) {r₀ a c : ℕ}
    (hz : (rename x (mon (K := ZMod p) Eset)).totalDegree ≤ r₀)
    (hc : ∀ J ∈ family, J.C.card ≤ c) (fit : 2 * (k + c) + r₀ ≤ a)
    (hF : ∀ T ∈ globalFamily Eset U k family query sat,
      ZeroAt S v (2 * T.card) (rename x (mon (K := ZMod p) T)))
    (K : Poly p σ → Prop)
    (hK : ∀ J ∈ family, K (C (enU U J) * rename x (unhit (p := p) J.C))) :
    AtLeaves (TTree.mcut k) (fun l P => anySuccess (p := p) l = 0 ∨ ∃ ℓ : Poly p σ,
      ZeroAt S v a (rename x (mon Eset) * (1 - ℓ) * rename x P) ∧ K ℓ)
      (1 : Poly p (E m n)) (root Eset U k family query sat) := by
  have hT : ∀ j, AtLeaves (TTree.mcut k) (fun (l : Label m n) (_ : Poly p (E m n)) =>
      l.1 = .success j → ∀ T ∈ allSupports k l.2.P l.2.B,
        ZeroAt S v (2*T.card) (rename x (mon (K := ZMod p) T)))
      (1 : Poly p (E m n)) (root Eset U k family query sat) := fun j =>
    AtLeaves.mono _ (fun _ _ h _ T hT => hF T (h hT)) _ _
      (root_leaves_family Eset U k family query sat)
  have hW := AtLeaves.forall (Q := fun (jJ : ℕ × Term m n) (l : Label m n) P =>
      family[jJ.1]? = some jJ.2 → (isSuccess (p := p) jJ.1 l = 0 ∨
        ZeroAt S v a (rename x (mon Eset) * (1 - C (enU U jJ.2) * rename x (unhit jJ.2.C)) *
          rename x P))) _ (fun jJ => by
      by_cases hJ : family[jJ.1]? = some jJ.2
      · have hmem : jJ.2 ∈ family := List.mem_of_getElem? hJ
        exact AtLeaves.mono _ (fun _ _ h _ => h) _ _
          (winner_succ_k hx Eset U k family jJ.1 jJ.2 hJ query sat hz
            (le_trans (by have := hc _ hmem; omega) fit) (hT jJ.1))
      · exact AtLeaves.mono _ (fun _ _ _ h => absurd h hJ) _ _
          (root_labels (p := p) Eset U k family query sat))
  refine AtLeaves.mono _ (fun l P h => ?_) _ _
    (AtLeaves.and _ _ hW (root_labels (p := p) Eset U k family query sat))
  by_cases hs : anySuccess (p := p) l = 0
  · exact Or.inl hs
  right
  obtain ⟨j, hj⟩ := anySuccess_ne hs
  obtain ⟨J, hJ, -⟩ := h.2.1 j hj
  refine ⟨_, ?_, hK J (List.mem_of_getElem? hJ)⟩
  rcases h.1 (j, J) hJ with h0 | h1
  · exfalso; simp [isSuccess, succW, hj] at h0
  · exact h1

/-- **The tree union identity for the stage trees** of `F`, `G` and `F ++ G`, for one
`(E, U)`, under `X_E`. -/
theorem stage_union (hx : EdgeMap S x) {Eset U : Finset (E m n)} (hU : U ⊆ Eset) (k : ℕ)
    (F G : List (Term m n)) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) {r₀ a c : ℕ}
    (hz : (rename x (mon (K := ZMod p) Eset)).totalDegree ≤ r₀)
    (hc : ∀ J ∈ F ++ G, J.C.card ≤ c) (fit : 2 * (k + c) + r₀ ≤ a)
    (hFF : ∀ T ∈ globalFamily Eset U k F query sat,
      ZeroAt S v (2 * T.card) (rename x (mon (K := ZMod p) T)))
    (hFG : ∀ T ∈ globalFamily Eset U k G query sat,
      ZeroAt S v (2 * T.card) (rename x (mon (K := ZMod p) T)))
    (hFU : ∀ T ∈ globalFamily Eset U k (F ++ G) query sat,
      ZeroAt S v (2 * T.card) (rename x (mon (K := ZMod p) T)))
    (pU : ZeroAt S v a (rename x (mon Eset) *
      (1 - rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k (F ++ G) query sat)) -
        rename x (wlsum (TTree.mcut k) isFailure 1 (root Eset U k (F ++ G) query sat)))))
    (pF : ZeroAt S v a (rename x (mon Eset) *
      (1 - rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k F query sat)) -
        rename x (wlsum (TTree.mcut k) isFailure 1 (root Eset U k F query sat)))))
    (pG : ZeroAt S v a (rename x (mon Eset) *
      (1 - rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k G query sat)) -
        rename x (wlsum (TTree.mcut k) isFailure 1 (root Eset U k G query sat))))) :
    ZeroAt S v (a + 2 * k) (rename x (mon Eset) *
      (rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k (F ++ G) query sat)) -
        (rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k F query sat)) +
          rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k G query sat)) -
          rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k F query sat)) *
            rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k G query sat))))) := by
  have kill : ∀ (fam : List (Term m n)) (J : Term m n), J ∈ fam →
      AtLeaves (TTree.mcut k) (fun b P' => isFailure (p := p) b = 0 ∨
        ZeroAt S v a (rename x (mon Eset) * (C (enU U J) * rename x (unhit J.C)) *
          rename x P')) 1 (root Eset U k fam query sat) :=
    fun fam J hJ => root_failure_zeroAt hx hU k fam query sat hJ v a
  refine tree_union (TTree.mcut k) x anySuccess isFailure _ _ _
    (root_deg_rename Eset U k _ query sat) (root_deg_rename Eset U k _ query sat)
    (root_deg_rename Eset U k _ query sat) pU pF pG ?_ ?_ ?_
  · exact succ_cert hx Eset U k F query sat hz (fun J hJ => hc J (List.mem_append_left _ hJ)) fit
      hFF _ fun J hJ => kill _ J (List.mem_append_left _ hJ)
  · exact succ_cert hx Eset U k G query sat hz (fun J hJ => hc J (List.mem_append_right _ hJ)) fit
      hFG _ fun J hJ => kill _ J (List.mem_append_right _ hJ)
  · refine succ_cert hx Eset U k (F ++ G) query sat hz hc fit hFU _ fun J hJ => ?_
    rcases List.mem_append.mp hJ with h | h
    · exact Or.inl (kill F J h)
    · exact Or.inr (kill G J h)

end TheoremP.Mobius.Leaves

namespace TheoremP.Mobius.Leaves
open Finset MvPolynomial Matching Classical ModFrege Stage Graded
variable {m n p : ℕ} [Fact p.Prime]
  {σ : Type} {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ} {v : Alg (ZMod p) m n}

lemma anySucc_eq : (anySucc (p := p) : Label m n → ZMod p) = anySuccess := funext fun _ => rfl

/-- **The tree union identity for the stage trees, closed**: the partitions come from
`root_split_any` (second Lean seat) and the block heights from `root_bh`; the only
non-numeric hypothesis left is the decoder's H2 on the three global families. -/
theorem stage_union_H2 (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0)
    {Eset U : Finset (E m n)} (hU : U ⊆ Eset) (k : ℕ)
    (F G : List (Term m n)) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) {r₀ a c H : ℕ}
    (hz : (rename x (mon (K := ZMod p) Eset)).totalDegree ≤ r₀)
    (hc : ∀ J ∈ F ++ G, J.C.card ≤ c) (fit : 2 * (k + c) + r₀ ≤ a)
    (h1 : 1 ≤ H) (hE : Eset.card ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H) (fitH : r₀ + 2 * (k + H) ≤ a)
    (hFF : ∀ T ∈ globalFamily Eset U k F query sat,
      ZeroAt S v (2 * T.card) (rename x (mon (K := ZMod p) T)))
    (hFG : ∀ T ∈ globalFamily Eset U k G query sat,
      ZeroAt S v (2 * T.card) (rename x (mon (K := ZMod p) T)))
    (hFU : ∀ T ∈ globalFamily Eset U k (F ++ G) query sat,
      ZeroAt S v (2 * T.card) (rename x (mon (K := ZMod p) T))) :
    ZeroAt S v (a + 2 * k) (rename x (mon Eset) *
      (rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k (F ++ G) query sat)) -
        (rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k F query sat)) +
          rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k G query sat)) -
          rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k F query sat)) *
            rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k G query sat))))) := by
  have part : ∀ fam : List (Term m n), (∀ T ∈ globalFamily Eset U k fam query sat,
      ZeroAt S v (2 * T.card) (rename x (mon (K := ZMod p) T))) →
      ZeroAt S v a (rename x (mon Eset) *
        (1 - rename x (wlsum (TTree.mcut k) anySuccess 1 (root Eset U k fam query sat)) -
          rename x (wlsum (TTree.mcut k) isFailure 1 (root Eset U k fam query sat)))) := by
    intro fam hF
    have hb := root_bh (p := p) (Eset := Eset) (U := U) (k := k) fam query sat h1 hE hsat hquery
    rw [← anySucc_eq]
    exact root_split_any hx Bd hv Eset U k fam query sat hz hb.1 hb.2 fitH hF
  exact stage_union hx hU k F G query sat hz hc fit hFF hFG hFU (part _ hFU) (part _ hFF)
    (part _ hFG)

end TheoremP.Mobius.Leaves
