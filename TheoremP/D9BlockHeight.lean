module

public import TheoremP.D9Tot

@[expose] public section

/-!
# Block heights of the stage tree (the last tree-side hypotheses of `root_tot`)

Prior art checked (22 Dec, 21:27 UTC): no file on main or on the port branches bounds `bh` for
`Stage.root`; `D9Trunc.cut_degree` takes the bound as a hypothesis, `D9Tot.root_tot` as
`hbh0`, `hbh`.

Between two cuts the stage tree runs one block: a star block (height = number of stars), a
commit block (height ≤ |covering| ≤ |E|), or one test (height 1; each test is cut).  So with
`H ≥ 1`, `H ≥ |E|` and every `sat`/`query` list of length ≤ `H`, every block has height ≤ `H`
(`root_bh`, `root_bh_cuts`).  `root_tot_hf'` is `root_tot_hf` with these in place of
`hbh0`, `hbh`; its only remaining tree-side hypothesis is the decoder's H2 (`hF`).

Written by the thread "Check the research companion against the repo" (account 3),
22 Dec 2026.  Trust: F once built.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset MvPolynomial Matching Classical ModFrege Graded Module TTree
variable {m n p : ℕ} [Fact p.Prime]
variable (Eset U : Finset (E m n)) (k H : ℕ)

/-- Continuations of height ≤ `b` whose cuts all lead into blocks of height ≤ `H`. -/
def BH (b : ℕ) (K : State m n → TTree m n (Label m n)) : Prop :=
  ∀ st (acc : Poly p (E m n)), bh (K st) ≤ b ∧
    AtCuts (mcut k) (fun _ t' => bh t' ≤ H) acc (K st)

lemma endBlock_bh {K : State m n → TTree m n (Label m n)} (hK : BH (p := p) k H H K) :
    BH (p := p) k H 0 (endBlock k K) := by
  intro st acc
  unfold endBlock
  dsimp only
  refine ⟨le_refl _, ?_⟩
  show _ ∧ _
  split_ifs
  · exact ⟨Nat.zero_le _, trivial⟩
  · exact hK _ _

lemma starBlock_bh {K : State m n → TTree m n (Label m n)} (hK : BH (p := p) k H 0 K)
    (isSat : Bool) : ∀ (ws : List (Vtx m n)), BH (p := p) k H ws.length (starBlock Eset isSat ws · K) := by
  intro ws
  induction ws with
  | nil => intro st acc; exact hK st acc
  | cons w ws ih =>
    intro st acc
    by_cases hf : FreeV st.P w
    · simp only [starBlock, hf, ite_true]
      refine ⟨?_, ?_⟩
      · show (edgesAt w).sup _ + 1 ≤ ws.length + 1
        refine Nat.succ_le_succ (Finset.sup_le fun e _ => ?_)
        dsimp only
        split_ifs
        all_goals first
          | exact Nat.zero_le _
          | exact (ih _ (0 : Poly p (E m n))).1
      · intro e _
        dsimp only
        split_ifs
        all_goals first
          | exact ⟨Nat.zero_le _, trivial⟩
          | trivial
          | exact (ih _ _).2
    · simp only [starBlock, hf, ite_false]
      exact ⟨(ih st acc).1.trans (Nat.le_succ _), (ih st acc).2⟩

lemma commit_bh {K : State m n → TTree m n (Label m n)} (hK : BH (p := p) k H 0 K) :
    ∀ (es : List (E m n)), BH (p := p) k H es.length (commit es · K) := by
  intro es
  induction es with
  | nil => intro st acc; exact hK st acc
  | cons e es ih =>
    intro st acc
    by_cases he : e ∈ st.P
    · simp only [commit, he, ite_true]
      exact ⟨(ih st acc).1.trans (Nat.le_succ _), (ih st acc).2⟩
    · simp only [commit, he, ite_false]
      exact ⟨Nat.succ_le_succ (ih _ (0 : Poly p (E m n))).1, (ih _ _).2⟩

lemma testBlock_bh {K : State m n → TTree m n (Label m n)} (hK : BH (p := p) k H 0 K)
    (h1 : 1 ≤ H) : ∀ (es : List (E m n)), BH (p := p) k H 1 (testBlock Eset k es · K) := by
  intro es
  induction es with
  | nil => intro st acc; exact ⟨(hK st acc).1.trans (Nat.zero_le _), (hK st acc).2⟩
  | cons e es ih =>
    have hnext : ∀ (st' : State m n) (acc' : Poly p (E m n)),
        bh (TTree.cut (if k ≤ st'.P.card then .leaf (.cutoff,
            { st' with log := .cut st'.P st'.B :: st'.log })
          else testBlock Eset k es { st' with log := .cut st'.P st'.B :: st'.log } K) :
            TTree m n (Label m n)) = 0 ∧
        AtCuts (mcut k) (fun _ t' => bh t' ≤ H) acc'
          (TTree.cut (if k ≤ st'.P.card then .leaf (.cutoff,
            { st' with log := .cut st'.P st'.B :: st'.log })
          else testBlock Eset k es { st' with log := .cut st'.P st'.B :: st'.log } K)) := by
      intro st' acc'
      refine ⟨rfl, ?_⟩
      show _ ∧ _
      split_ifs
      · exact ⟨Nat.zero_le _, trivial⟩
      · exact ⟨(ih _ acc').1.trans h1, (ih _ _).2⟩
    intro st acc
    by_cases h1' : e ∈ st.P ∨ e ∈ st.B
    · simp only [testBlock, h1', ite_true]; exact ih st acc
    by_cases h2 : e ∈ Eset
    · simp only [testBlock, h1', h2, ite_true, ite_false]
      have := hnext { st with P := insert e st.P, log := .force e :: st.log } (X e * acc)
      exact ⟨by show bh _ + 1 ≤ 1; rw [this.1], this.2⟩
    by_cases h3 : Conflicts e (st.P ∪ Eset)
    · simp only [testBlock, h1', h2, h3, ite_true, ite_false]
      have := hnext { st with B := insert e st.B, log := .absent e :: st.log } ((1 - X e) * acc)
      exact ⟨by show bh _ + 1 ≤ 1; rw [this.1], this.2⟩
    · simp only [testBlock, h1', h2, h3, ite_false]
      have h0 := hnext { st with B := insert e st.B, log := .absent e :: st.log } ((1 - X e) * acc)
      have h1'' := hnext { st with P := insert e st.P, log := .present e :: st.log } (X e * acc)
      exact ⟨by show max _ _ + 1 ≤ 1; rw [h0.1, h1''.1]; simp, h0.2, h1''.2⟩

variable {Eset U k H}

lemma weaken {t : TTree m n (Label m n)} {A : Prop} {b : ℕ} (h : bh t ≤ b ∧ A) (hb : b ≤ H) :
    bh t ≤ H ∧ A := ⟨h.1.trans hb, h.2⟩

lemma tree_bh (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (h1 : 1 ≤ H) (hE : Eset.card ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H) :
    ∀ fuel, BH (p := p) k H H (tree Eset U k family query sat fuel) := by
  intro fuel
  induction fuel with
  | zero => intro st acc; exact ⟨Nat.zero_le _, ⟨Nat.zero_le _, trivial⟩⟩
  | succ fuel ih =>
    intro st acc
    simp only [tree]
    refine weaken (starBlock_bh Eset k H (endBlock_bh k H ?_) true (sat st) st acc) (hsat st)
    intro st1 acc1
    beta_reduce
    split
    · exact ⟨Nat.zero_le _, ⟨Nat.zero_le _, trivial⟩⟩
    · next i J _ =>
      refine weaken (commit_bh k H (endBlock_bh k H ?_) ((covering Eset J).toList)
        { st1 with log := .stage i :: st1.log } acc1) ?_
      swap
      · rw [length_toList]; exact (card_le_card (filter_subset _ _)).trans hE
      intro st2 acc2
      refine weaken (starBlock_bh Eset k H (endBlock_bh k H ?_) false (query st2 J) st2 acc2)
        (hquery _ _)
      intro st3 acc3
      refine weaken (testBlock_bh Eset k H (endBlock_bh k H ?_) h1 (J.C.toList) st3 acc3) h1
      intro st4 acc4
      beta_reduce
      split_ifs
      · exact ⟨Nat.zero_le _, ⟨Nat.zero_le _, trivial⟩⟩
      · exact ih _ _

/-- **Block heights of the stage tree**: at most `H` at the root and after every cut. -/
theorem root_bh (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (h1 : 1 ≤ H) (hE : Eset.card ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H) :
    bh (root Eset U k family query sat) ≤ H ∧
      AtCuts (mcut k) (fun _ t' => bh t' ≤ H) (1 : Poly p (E m n))
        (root Eset U k family query sat) :=
  tree_bh (p := p) family query sat h1 hE hsat hquery (k+1) _ 1

end TheoremP.Mobius.Stage

namespace TheoremP.Mobius
open Finset MvPolynomial Matching Classical ModFrege Graded Module Stage
variable {m n p : ℕ} [Fact p.Prime] {σ : Type}
  {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ} {v : Alg (ZMod p) m n}

/-- **`tot` of `hf_of_leaves`**, with the block heights discharged: the only tree-side
hypothesis left is the decoder's H2 (`hF`). -/
theorem root_tot_hf' (hx : EdgeMap S x) (Bd : Board S x) (hv : v ∈ S.A 0)
    (Eset U : Finset (E m n)) (kt : ℕ) (family : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (en : ZMod p) (ℓ : Poly p σ) {r₀ H a : ℕ}
    (hz : (rename x (mon (K := ZMod p) Eset) * (C en * ℓ)).totalDegree ≤ r₀)
    (h1 : 1 ≤ H) (hE : Eset.card ≤ H) (hsat : ∀ st, (sat st).length ≤ H)
    (hquery : ∀ st J, (query st J).length ≤ H)
    (fit : r₀ + 2 * (kt + H) ≤ a)
    (hF : ∀ T ∈ globalFamily Eset U kt family query sat,
      ZeroAt S v (2 * T.card) (rename x (mon (K := ZMod p) T))) :
    ZeroAt S v a (rename x (mon Eset) * (C en * ℓ) *
      (1 - rename x (TTree.lsum (TTree.mcut kt) 1 (root Eset U kt family query sat)))) :=
  have hb := root_bh (p := p) (Eset := Eset) (U := U) (k := kt) family query sat
    h1 hE hsat hquery
  root_tot_hf hx Bd hv Eset U kt family query sat en ℓ hz hb.1 hb.2 fit hF

end TheoremP.Mobius
