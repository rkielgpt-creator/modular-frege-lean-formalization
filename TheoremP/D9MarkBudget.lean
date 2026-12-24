module

public import TheoremP.D9OrdinaryTiming

@[expose] public section

/-!
# Size of the common correction budget

On the actual counted domain the full budget has one edge per ordinary
star and exactly as many edges as the number of tag-zero word positions.
-/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary
open Finset Classical Matching Deferred
set_option maxHeartbeats 1600000

variable {m n b : ℕ} {γ : Type} {r : ℕ}

variable (ks k D : ℕ) (c : MaskCode m n b) (Lb : γ → List (Term (m+b) m))
    (i : γ × Fin (5 * 2^r + 2))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (bit : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)

local notation "F" => c.family r Lb
local notation "wit" => supWit ks k D (F i) query sat
local notation "tags" => commitTagF ks k D F query sat i
local notation "baseSide" => TreeSide.ofLog (fun ρ _ => F i ρ)
    (fun ρ T => UnionWitness.log (wit (Sigma.mk ρ T))) (fun ρ T => UnionWitness.used₀ (wit (Sigma.mk ρ T))) bit tags
local notation "Y" => Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n)

local notation "Orig" => Vtx (m+b) m
local notation "Full" => E (m+b) m
local notation "Loc" => Vtx (n+b) n
local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "cs" => fun (y : Y) => centersAux (List.reverse (UnionWitness.log (wit (Sigma.fst y))))
local notation "pool" => budget ks k D c Lb i query sat
local notation "eligible" => Counted ks k D c Lb i query sat

theorem budget_nodup (y : Y) (hy : eligible y) : ((cs) y ++ y.2).Nodup :=
  f2_of (F i y.1.1) (wit y.1).log (wit y.1).used₀ _ hy.2
    (supWit_centers_nodup ks k D (F i) query sat y.1 hy.1)
    (supWit_centers_used ks k D (F i) query sat y.1 hy.1)

lemma zip_card {a d : ℕ} (xs ys : List (Vtx a d)) (h : (xs ++ ys).Nodup)
    (hlen : ys.length = xs.length)
    (hop : ∀ p ∈ xs.zip ys, (pairEdge p.1 p.2).isSome) :
    (fictSet xs ys 0).card = xs.length := by
  have hnd : ((xs.zip ys).filterMap fun p => pairEdge p.1 p.2).Nodup := by
    have hf := fresh_fict _ _ h
    unfold Deferred.Fresh at hf
    exact hf.imp fun {e z} h he => h.1 (congrArg Prod.fst he)
  rw [fictSet_eq_zip,List.toFinset_card_of_nodup hnd,fictEdges_length _ _ hop,
    List.length_zip,hlen,min_self]

theorem budget_card (y : Y) (hy : eligible y) :
    (pool y).card = ((cs) y).length := by
  unfold budget
  rw [card_map]
  refine zip_card _ _ (budget_nodup ks k D c Lb i query sat y hy) ?_ ?_
  · exact (transcripts_length CState.opts CState.next _ _ y.2 hy.2).trans
      (slots_length (F i y.1.1) (wit y.1).log.reverse ∅ ∅)
  · exact z3_ofLog (fun ρ _ => F i ρ) (fun ρ T => (wit ⟨ρ,T⟩).log)
      (fun ρ T => (wit ⟨ρ,T⟩).used₀) (fun _ _ _ => false) tags y hy.2

theorem budget_tagCount (y : Y) (hy : eligible y) {j : ℕ} (hj : y.1.2.card = j) :
    (pool y).card = tagCount (tagAt baseSide y (j := j)) 0 := by
  have hst := supWit_treeStars ks k D (F i) query sat y.1 hy.1
  have hnd := (f1_ofLog (fun ρ _ => F i ρ) (fun ρ T => (wit ⟨ρ,T⟩).log)
    (fun ρ T => (wit ⟨ρ,T⟩).used₀) bit tags y hst).1
  have hlen : ((baseSide).order y.1.1 y.1.2).length = j := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact (congrArg Finset.card (orderOf_toFinset _ _ hst)).trans hj
  rw [tagCount_tagAt baseSide y hlen 0,budget_card ks k D c Lb i query sat y hy]
  exact z1_ofLog (fun ρ _ => F i ρ) (fun ρ T => (wit ⟨ρ,T⟩).log)
    (fun ρ T => (wit ⟨ρ,T⟩).used₀) bit tags y (commitTagF_ne_zero ks k D F query sat i _ _)

end TheoremP.Mobius.Stage.Ordinary
