module

public import TheoremP.D9CommitTag
public import TheoremP.D9OrderLen
public import TheoremP.D9CommitBridge
public import TheoremP.D9SatSweep
public import TheoremP.D9Lift

@[expose] public section

/-!
# Peeling the image of a selected cut witness

The tag-1 commitments and fictitious answers are precisely the new edges
of the encoded matching. At any split of the history, remove the images
of earlier commitments and delete the edges incident to earlier centers.
After reinserting the decoded positive edges, the resulting augmentation
is valid for the first-saturated-center decoder.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Deferred
set_option maxHeartbeats 1600000

variable {m n b : ℕ} {γ W : Type} {r : ℕ}

local notation "Ed" => E (n+b) n

variable (ks k D : ℕ)
    (F : γ × Fin (5 * 2^r + 2) → Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (i : γ × Fin (5 * 2^r + 2))
    (word : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → W)
    (bit : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)
    (y : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n))

local notation "wit" => supWit ks k D (F i) query sat
local notation "wl" => UnionWitness.log (wit (Sigma.fst y))
local notation "tags" => commitTagF ks k D F query sat i
local notation "baseSide" => TreeSide.ofLog (fun ρ _ => F i ρ)
    (fun ρ T => UnionWitness.log (wit (Sigma.mk ρ T))) (fun ρ T => UnionWitness.used₀ (wit (Sigma.mk ρ T))) bit tags
local notation "dt" => EncData.ofRestriction (fun ρ T => centersAux (List.reverse (UnionWitness.log (wit (Sigma.mk ρ T))))) word

variable (hy : y.1.2 ∈ supportFamily n b ks k D (F i y.1.1) (query y.1.1) (sat y.1.1))
    (hl : y.2 ∈ transcripts CState.opts CState.next
      (s₀U (F i) (supWit ks k D (F i) query sat) y.1).slots.length
      (s₀U (F i) (supWit ks k D (F i) query sat) y.1))

include hy in
theorem commit_image :
    (enc dt baseSide y).1 =
      y.1.1.extend (cmts wl ∪ fictSet (centersAux (List.reverse wl)) y.2 0) := by
  obtain ⟨-,x,hx,ht,he⟩ := commitTagF_witness ks k D F query sat i y.1.1 y.1.2 hy
  change x.log = wl at he
  have ho := orderOf_toFinset _ _ (supWit_treeStars ks k D (F i) query sat y.1 hy)
  refine (enc_commit_tree (fun ρ T => centersAux (List.reverse (UnionWitness.log (wit (Sigma.mk ρ T))))) word baseSide y _ _ _ k _ _ _ hx ht ho
    (by rw [he]) (bit y.1.1 y.1.2) (witnessSeedBit ks k D F query sat i y.1.1 y.1.2) (by rw [he]; rfl)).trans ?_
  rw [he]

include hy hl in
theorem peel_supWit {newer older : List (Step (n+b) n)} (hs : wl = newer ++ older) :
    peel (enc dt baseSide y).1 ((cmts older).map y.1.1.edge)
      ((centersAux older.reverse).map y.1.1.vertex) =
    y.1.1.extend (cmts newer ∪
      fictSet (centersAux (List.reverse wl)) y.2 (centersAux older.reverse).length) := by
  rw [commit_image ks k D F query sat i word bit y hy]
  obtain ⟨-,x,hx,ht,he⟩ := commitTagF_witness ks k D F query sat i y.1.1 y.1.2 hy
  change x.log = wl at he
  have he' : (wit y.1).used₀ = ends y.1.2 := by rw [supWit, dite_eq_left hy]
  unfold s₀U at hl
  rw [he', ← he] at hl
  rw [← he]
  exact peel_tree y.1.1 _ _ _ _ _ _ hx ht hl (he.trans hs)

private lemma logged_center {a d : ℕ} (w : Vtx a d) :
    ∀ l : List (Step a d), w ∈ centersAux l → ∃ e, Step.star w e ∈ l
  | [], h => by simp [centersAux] at h
  | x :: l, h => by
    cases x with
    | star z e =>
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨e, List.mem_cons_self⟩
      · obtain ⟨g,hg⟩ := logged_center w l h
        exact ⟨g, List.mem_cons_of_mem _ hg⟩
    | _ =>
      obtain ⟨g,hg⟩ := logged_center w l h
      exact ⟨g, List.mem_cons_of_mem _ hg⟩

include hy hl in
theorem peel_sat_center {newer older : List (Step (n+b) n)} {w : Vtx (n+b) n} {e : Ed}
    {xs : List (Term (m+b) m)} (hcheck : SweepLog y.1.1 xs wl)
    (hs : wl = newer ++ .sat w e :: older) :
    satCenter originalSat (scanOrder vkey vkey_injective univ) (stageOrig xs older)
      (peel (enc dt baseSide y).1 ((cmts older).map y.1.1.edge)
        ((centersAux older.reverse).map y.1.1.vertex) ∪ (logP older).map y.1.1.edge) =
      some (y.1.1.vertex w) := by
  let a : List (Step (n+b) n) := newer ++ [.sat w e]
  have hsplit : wl = a ++ older := by simpa only [a, List.append_assoc, List.singleton_append] using hs
  rw [peel_supWit ks k D F query sat i word bit y hy hl hsplit]
  let extras := cmts a ∪ fictSet (centersAux (List.reverse wl)) y.2 (centersAux older.reverse).length
  have hu : y.1.1.extend extras ∪ (logP older).map y.1.1.edge =
      y.1.1.extend (logP older ∪ extras) := by
    rw [union_comm (logP older) extras, y.1.1.extend_union extras (logP older)]
  rw [hu]
  obtain ⟨-,x,hx,ht,he⟩ := commitTagF_witness ks k D F query sat i y.1.1 y.1.2 hy
  change x.log = wl at he
  have hp : logP wl ⊆ y.1.2 := by
    have hi := root_inv _ _ _ _ _ _ _ hx
    rw [← he, ← hi.1.1]
    exact (mem_allSupports_iff ht).2.2
  refine hcheck.center_augmented hs (mem_allSupports_iff ht).1 hp extras ?_
  intro f hf
  rcases mem_union.1 hf with hc | hf
  · obtain ⟨u,v,hc⟩ := mem_cmts hc
    left
    rw [hsplit,hc]; simp
  · obtain ⟨j,hj,hj',-,hjf⟩ := (mem_filter.1 hf).2
    obtain ⟨g,hg⟩ := logged_center _ _ (List.getElem_mem hj')
    have he' : (wit y.1).used₀ = ends y.1.2 := by rw [supWit, dite_eq_left hy]
    have hfresh := (cstate_fresh _ _ _ hl).2.1 _ (List.getElem_mem hj)
    right
    refine ⟨_,_,g,List.mem_reverse.1 hg,?_,hjf⟩
    rw [← he']
    exact hfresh

/- For replay the full-board union suffices. The decoder can use its own list
of original terms if that list gives the same processed union. -/
include hy hl in
theorem peel_sat_replay {newer older : List (Step (n+b) n)} {w : Vtx (n+b) n} {e : Ed}
    {xs : List (Term (m+b) m)} (hcheck : SweepLog y.1.1 xs wl)
    (hs : wl = newer ++ .sat w e :: older)
    (processed : List (Term (m+b) m)) (hu : unionC processed = unionC (stageOrig xs older))
    (image : Finset (E (m+b) m)) (hi : image = (enc dt baseSide y).1)
    (commits positives : Finset (E (m+b) m))
    (hc : commits = (cmts older).map y.1.1.edge)
    (hp : positives = (logP older).map y.1.1.edge)
    (centers : List (Vtx (m+b) m)) (ha : centers = (centersAux older.reverse).map y.1.1.vertex) :
    satCenter originalSat (scanOrder vkey vkey_injective univ) processed
      (peel image commits centers ∪ positives) = some (y.1.1.vertex w) := by
  have he : originalSat processed = originalSat (stageOrig xs older) := by
    apply Finset.filter_congr
    intro v _
    unfold SatOrig origDeg
    rw [hu]
  rw [hi,hc,hp,ha]
  have h := peel_sat_center ks k D F query sat i word bit y hy hl hcheck hs
  unfold satCenter at h ⊢
  rw [he]
  exact h

end TheoremP.Mobius.Stage
