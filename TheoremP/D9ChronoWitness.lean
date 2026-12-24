module

public import TheoremP.D9ChronoCut
public import TheoremP.D9ChronoRoles

@[expose] public section

/-!
# The per-event controls on the actual selected cut

Only the log, the chosen seed and activation sets, and the support enter
the role encoder. The Boolean delimiter is left to the stage layout.
-/
noncomputable section
namespace TheoremP.Mobius.Stage.Chrono
open Finset Classical Matching Deferred

variable {m n b j : ℕ}

/-- The total definition uses an irrelevant fallback outside the chosen size. -/
def controls (Eset U T : Finset (E m n)) (l : List (Step m n))
    (endsGroup : Fin j → Bool) (i : Fin j) : ChronoField :=
  (endsGroup i,match (sequence T l)[i.val]? with
    | some e => role Eset U ⟨logP l,∅,0,[],l⟩ e
    | none => .inl 0)

theorem controls_tree (Eset U : Finset (E m n)) (hU : U ⊆ Eset) (k : ℕ)
    (fam : List (Term m n)) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) {x : State m n}
    (hx : x ∈ treeSt Eset U k fam query sat (k+1) ⟨∅,∅,0,[],[]⟩)
    {T : Finset (E m n)} (ht : T ∈ allSupports k x.P x.B)
    (hj : T.card = j) (bit seed : E m n → Bool) (endsGroup : Fin j → Bool) :
    let xs := sequence T x.log
    let recs := controls Eset U T x.log endsGroup
    xs.Nodup ∧ xs.toFinset = T ∧ xs.length = j ∧
    ∀ i : Fin j, ∃ e, xs[i.val]? = some e ∧
      (recs i).1 = endsGroup i ∧
      chronoTag (recs i).2 = (tagOf x.log bit (tagRestOf x.log seed) e).1 ∧
      answerFlags (recs i).2 = (decide (e ∈ logP x.log),decide (e ∈ Eset),decide (e ∈ U)) := by
  intro xs recs
  obtain ⟨hn,hm,hl⟩ := sequence_tree _ _ _ _ _ _ hx ht
  have hlen : xs.length = j := hl.trans hj
  refine ⟨hn,hm,hlen,?_⟩
  intro i
  have hi : i.val < xs.length := by rw [hlen]; exact i.isLt
  let e := xs[i.val]
  have he : e ∈ T := by
    rw [← hm,List.mem_toFinset]
    exact List.getElem_mem hi
  have hget : xs[i.val]? = some e := List.getElem?_eq_getElem hi
  have hP := (root_inv _ _ _ _ _ _ _ hx).1.1
  have hr : (recs i).2 = role Eset U x e := by
    simp only [recs,controls,show (sequence T x.log)[i.val]? = some e from hget]
    simp only [role,hP]
  refine ⟨e,hget,rfl,?_,?_⟩
  · rw [hr,role_tag Eset U x e bit seed]
  · rw [hr,role_tree _ _ hU _ _ _ _ hx ht he,hP]

variable {γ : Type} {r : ℕ} (ks k D : ℕ)
    (F : γ × Fin (5 * 2^r + 2) → Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (i : γ × Fin (5 * 2^r + 2)) (ρ : Restriction (m+b) m (n+b) n) (T : Finset (E (n+b) n))

set_option maxHeartbeats 1200000 in
theorem controls_supWit (ht : T ∈ supportFamily n b ks k D (F i ρ) (query ρ) (sat ρ))
    (hj : T.card = j) (bit : E (n+b) n → Bool) (endsGroup : Fin j → Bool) :
    let Eset := witnessSeed ks k D F query sat i ρ T
    let U := witnessActive ks k D F query sat i ρ T
    let l := (supWit ks k D (F i) query sat ⟨ρ,T⟩).log
    let xs := sequence T l
    let recs := controls Eset U T l endsGroup
    xs.Nodup ∧ xs.toFinset = T ∧ xs.length = j ∧
    ∀ u : Fin j, ∃ e, xs[u.val]? = some e ∧
      (recs u).1 = endsGroup u ∧
      chronoTag (recs u).2 = (tagOf l bit (commitTagF ks k D F query sat i ρ T) e).1 ∧
      answerFlags (recs u).2 = (decide (e ∈ logP l),decide (e ∈ Eset),decide (e ∈ U)) := by
  obtain ⟨hidx,x,hx,hT,hl⟩ := commitTagF_witness ks k D F query sat i ρ T ht
  have hu := mem_powerset.1 (mem_sigma.1 hidx).2
  have h := controls_tree _ _ hu k _ _ _ hx hT hj bit (witnessSeedBit ks k D F query sat i ρ T) endsGroup
  rw [hl] at h
  exact h

end TheoremP.Mobius.Stage.Chrono
