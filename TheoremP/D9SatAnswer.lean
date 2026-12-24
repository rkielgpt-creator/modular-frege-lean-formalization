module

public import TheoremP.D9Uninserted
public import TheoremP.D9WitnessPeel
public import TheoremP.D9ResidualRoles

@[expose] public section

/-!
# Full answer at a saturation position

A replay with the same processed union, positive edges, commitments and
centers uses the first eligible center after peeling. It then reads the
opposite label using the original augmented matching. No hidden labels,
seed or restriction are arguments to the reader.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Deferred
set_option maxHeartbeats 1800000

def readSatAt {M N d : ℕ} (R : Finset (E M N))
    (processed : List (Term M N)) (positives commits : Finset (E M N))
    (centers : List (Vtx M N)) (idx : Fin d) : Option (Vtx M N × E M N) :=
  (satCenter originalSat (scanOrder vkey vkey_injective univ) processed
    (peel R commits centers ∪ positives)).bind fun w =>
      ((partnerField.read R w idx).bind (pairEdge w)).map fun e => (w,e)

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

include hy hl in
theorem readSatAt_supWit [NeZero (2*n)] (hb : b ≤ n)
    {newer older : List (Step (n+b) n)} {w : Vtx (n+b) n} {e : Ed}
    {xs : List (Term (m+b) m)} (hcheck : SweepLog y.1.1 xs wl)
    (hs : wl = newer ++ .sat w e :: older)
    (processed : List (Term (m+b) m)) (hu : unionC processed = unionC (stageOrig xs older)) :
    let R := (enc dt baseSide y).1
    let v := y.1.1.vertex w
    let f := y.1.1.edge e
    let idx := partnerField.idx (2*n) R v (mate v f)
    ((baseSide).tag y.1.1 y.1.2 e).1 = 2 ∧
      readSatAt R processed ((logP older).map y.1.1.edge)
        ((cmts older).map y.1.1.edge) ((centersAux older.reverse).map y.1.1.vertex)
        idx = some (v,f) := by
  intro R v f idx
  obtain ⟨_,x,hx,ht,he⟩ := commitTagF_witness ks k D F query sat i y.1.1 y.1.2 hy
  change x.log = wl at he
  have hm : Step.sat w e ∈ x.log := by rw [he,hs]; simp
  have ha := Actual.treeSt_ind _ _ _ _ _ _ _ _ (by simp [actualOK]) x hx
  have het : e ∈ y.1.2 := by
    apply (mem_allSupports_iff ht).2.2
    rw [← ha.1,List.mem_toFinset,List.mem_filterMap]
    exact ⟨_,hm,rfl⟩
  have hn : e ∉ logStars (List.reverse wl) := by
    intro h
    obtain ⟨u,hs'⟩ := (mem_logStars_iff _ _).1 h
    rw [← he] at hs'
    cases actual_unique _ ha.2 hm (List.mem_reverse.1 hs') (e := e) rfl rfl
  have hc : e ∉ logCommits wl := by
    intro h
    have hc' := (Tested.mem_commits _ _).1 h
    rw [← he] at hc'
    cases actual_unique _ ha.2 hm hc' (e := e) rfl rfl
  have ht' : e ∈ logSats wl :=
    (Tested.mem_sats _ _).2 ⟨w,by rw [← he]; exact hm⟩
  have htag : ((baseSide).tag y.1.1 y.1.2 e).1 = 2 := by
    change (tagOf wl (bit y.1.1 y.1.2)
      (tagRestOf wl (witnessSeedBit ks k D F query sat i y.1.1 y.1.2)) e).1 = 2
    rw [tagOf,ite_eq_right hn,tagRestOf,ite_eq_right hc,ite_eq_left ht']
  refine ⟨htag,?_⟩
  have hf := noninserted_supWit ks k D (F i) query sat bit tags word y hy hl het
    (by rw [htag]; decide) (by rw [htag]; decide) ∅ (empty_subset _) (by simp)
  have hw := hcheck _ _ _ hs
  rw [SweepCheck] at hw
  have hv : At v f := (y.1.1.incident e w).2 hw.1
  have hsub : y.1.1.fixed ⊆ R := fun _ h => mem_union_left _ (mem_union_left _ h)
  have hd := sat_read_uninserted y.1.1 hsub hb hv hf
  have hs' := peel_sat_replay ks k D F query sat i word bit y hy hl hcheck hs
    processed hu R rfl _ _ rfl rfl _ rfl
  unfold readSatAt
  rw [hs']
  change ((partnerField.read R v idx).bind (pairEdge v)).map (fun g => (v,g)) = some (v,f)
  dsimp only [idx]
  rw [hd] <;> rfl

end TheoremP.Mobius.Stage
