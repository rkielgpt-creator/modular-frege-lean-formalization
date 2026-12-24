module

public import TheoremP.D9ResidualRoles
public import TheoremP.D9ChronoMeta

@[expose] public section

/-!
# Meaning of the chronological record

The record contains the tag, whether the edge is a true answer rather
than a retained absence, and its seed and active membership. Commits
always belong to the seed. An absence outside the final P never does.
-/

noncomputable section
namespace TheoremP.Mobius.Stage.Chrono
open Finset Classical Matching Deferred
variable {m n : ℕ}

def triple (Eset U : Finset (E m n)) (e : E m n) : Fin 3 :=
  if e ∈ Eset then if e ∈ U then 2 else 1 else 0

def role (Eset U : Finset (E m n)) (st : State m n) (e : E m n) : ChronoRole :=
  if e ∈ logStars st.log.reverse then .inl (triple Eset U e)
  else if e ∈ logCommits st.log then .inr (.inl (decide (e ∈ U)))
  else if e ∈ logSats st.log then .inr (.inr (.inl (triple Eset U e)))
  else .inr (.inr (.inr (if e ∈ st.P then
    if e ∈ Eset then if e ∈ U then 2 else 1 else 0
    else 3)))

def answerFlags : ChronoRole → Bool × Bool × Bool
  | .inl q | .inr (.inr (.inl q)) => (true,decide (q ≠ 0),decide (q = 2))
  | .inr (.inl u) => (true,true,u)
  | .inr (.inr (.inr q)) =>
      (decide (q ≠ 3),decide (q ≠ 0 ∧ q ≠ 3),decide (q = 2))

theorem role_tag (Eset U : Finset (E m n)) (st : State m n) (e : E m n)
    (bit seed : E m n → Bool) :
    chronoTag (role Eset U st e) = (tagOf st.log bit (tagRestOf st.log seed) e).1 := by
  unfold role tagOf tagRestOf
  split_ifs <;> rfl

theorem role_tree (Eset U : Finset (E m n)) (hU : U ⊆ Eset) (k : ℕ)
    (fam : List (Term m n)) (query : State m n → Term m n → List (Vtx m n))
    (sat : State m n → List (Vtx m n)) {x : State m n}
    (hx : x ∈ treeSt Eset U k fam query sat (k+1) ⟨∅,∅,0,[],[]⟩)
    {T : Finset (E m n)} (ht : T ∈ allSupports k x.P x.B) {e : E m n} (he : e ∈ T) :
    answerFlags (role Eset U x e) =
      (decide (e ∈ x.P),decide (e ∈ Eset),decide (e ∈ U)) := by
  have ha := Actual.treeSt_ind Eset U k fam query sat _ _ (by simp [actualOK]) x hx
  have hi := root_inv _ _ _ _ _ _ _ hx
  have hp : ∀ s ∈ x.log, actualEdge s = some e → e ∈ x.P := by
    intro s hs heq
    rw [← ha.1,List.mem_toFinset]
    exact List.mem_filterMap.2 ⟨s,hs,heq⟩
  have hact : e ∈ U → e ∈ Eset := fun h => hU h
  by_cases hstar : e ∈ logStars x.log.reverse
  · obtain ⟨w,hw⟩ := (mem_logStars_iff _ _).1 hstar
    have hP := hp _ (List.mem_reverse.1 hw) rfl
    by_cases hE : e ∈ Eset
    · by_cases hu : e ∈ U <;> simp [role,hstar,answerFlags,triple,hP,hE,hu]
    · simp [role,hstar,answerFlags,triple,hP,hE,mt hact hE]
  by_cases hc : e ∈ logCommits x.log
  · have hc' := (Tested.mem_commits _ _).1 hc
    have hP := hp _ hc' rfl
    obtain ⟨a,b,hab⟩ := List.append_of_mem hc'
    have hE := (hi.1.2.2.1 a e b hab).2
    simp [role,hstar,hc,answerFlags,hP,hE]
  by_cases hs : e ∈ logSats x.log
  · obtain ⟨w,hw⟩ := (Tested.mem_sats _ _).1 hs
    have hP := hp _ hw rfl
    by_cases hE : e ∈ Eset
    · by_cases hu : e ∈ U <;> simp [role,hstar,hc,hs,answerFlags,triple,hP,hE,hu]
    · simp [role,hstar,hc,hs,answerFlags,triple,hP,hE,mt hact hE]
  by_cases hP : e ∈ x.P
  · by_cases hE : e ∈ Eset
    · by_cases hu : e ∈ U <;> simp [role,hstar,hc,hs,answerFlags,hP,hE,hu]
    · simp [role,hstar,hc,hs,answerFlags,hP,hE,mt hact hE]
  · obtain ⟨B,hB,rfl⟩ := mem_image.1 (mem_filter.1 ht).1
    have hE := hi.1.2.1 e (mem_filter.1 (mem_powerset.1 hB
      ((mem_union.1 he).resolve_left hP))).1
    simp [role,hstar,hc,hs,answerFlags,hP,hE,mt hact hE]

end TheoremP.Mobius.Stage.Chrono
