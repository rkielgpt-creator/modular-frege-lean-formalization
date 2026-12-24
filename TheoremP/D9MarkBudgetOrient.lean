module

public import TheoremP.D9MarkBudget
public import TheoremP.D9SourceTraceTiming
public import TheoremP.D9Orient

@[expose] public section

/-!
# Orienting correction edges to their original star centers

There is one bit per disclosed edge. Its value specifies which endpoint
was a center of the original zip. This works for any subset of the
correction budget, with one common orientation for all stages.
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

lemma at_pickEnd {a d : ℕ} (e : E a d) (row : Bool) : At (pickEnd e row) e := by
  cases row <;> rfl

/-- Only the encoder uses the set of all centers. -/
def sideOf {a d : ℕ} (s : Finset (Vtx a d)) (e : E a d) :=
  decide (Sum.inl e.1 ∈ s)

lemma sideOf_zip (ρ : Rs) (xs ys : List Loc) (h : (xs ++ ys).Nodup)
    {x z : Loc} (hx : x ∈ xs) (hz : z ∈ ys)
    {e : E (n+b) n} (he : pairEdge x z = some e) :
    pickEnd (ρ.edge e) (sideOf (xs.map ρ.vertex).toFinset (ρ.edge e)) = ρ.vertex x := by
  have hmem : ρ.vertex x ∈ (xs.map ρ.vertex).toFinset :=
    List.mem_toFinset.mpr (List.mem_map_of_mem hx)
  have hnot : ρ.vertex z ∉ (xs.map ρ.vertex).toFinset := by
    intro hm
    obtain ⟨v,hv,hv'⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    exact (List.nodup_append.mp h).2.2 _ hv _ hz (ρ.vertex.injective hv')
  rcases x with v | v <;> rcases z with u | u <;> simp [pairEdge] at he
  · subst e
    have hb : sideOf (xs.map ρ.vertex).toFinset (ρ.edge (v,u)) = true := by
      apply decide_eq_true
      exact hmem
    rw [hb]
    rfl
  · subst e
    have hb : sideOf (xs.map ρ.vertex).toFinset (ρ.edge (u,v)) = false := by
      apply decide_eq_false
      exact hnot
    rw [hb]
    rfl

def markBit (y : Y) : Full → Bool :=
  sideOf (((cs) y).map y.1.1.vertex).toFinset

def markCenter (y : Y) (e : Full) :=
  pickEnd e (markBit ks k D c Lb i query sat y e)

local notation "oriented" => markCenter ks k D c Lb i query sat

theorem markCenter_zip (y : Y) (hy : eligible y) {x z : Loc}
    (hx : x ∈ (cs) y) (hz : z ∈ y.2)
    {e : E (n+b) n} (he : pairEdge x z = some e) :
    oriented y (y.1.1.edge e) = y.1.1.vertex x :=
  sideOf_zip y.1.1 _ _ (budget_nodup ks k D c Lb i query sat y hy) hx hz he

theorem markCenter_at (y : Y) (e : Full) : At (oriented y e) e :=
  at_pickEnd e _

theorem markCenter_inj (y : Y) (hy : eligible y) :
    Set.InjOn (oriented y) ↑(pool y) := by
  have hmatch : IsMatching (pool y) :=
    IsMatching.mono (budget_subset ks k D c Lb i query sat (fun _ => ()) (fun _ _ _ => false) y hy)
      (image_matching ks k D c Lb i query sat (fun _ => ()) (fun _ _ _ => false) y hy)
  intro e he f hf hef
  have hat : At (oriented y e) f := by rw [hef]; exact at_pickEnd _ _
  by_contra hne
  exact not_matching_of_at he hf (at_pickEnd e _) hat hne hmatch

theorem marked_card (y : Y) (hy : eligible y) (C : Finset Full) (hC : C ⊆ pool y) :
    (C.image (oriented y)).card = C.card :=
  card_image_of_injOn ((markCenter_inj ks k D c Lb i query sat y hy).mono hC)

theorem marked_mem (y : Y) (hy : eligible y) (C : Finset Full) (hC : C ⊆ pool y) :
    C.image (oriented y) ⊆ (((cs) y).map y.1.1.vertex).toFinset := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨e,he,rfl⟩ := mem_map.mp (hC ha)
  obtain ⟨idx,hz,hw,_,hp⟩ := (mem_filter.mp he).2
  rw [markCenter_zip ks k D c Lb i query sat y hy (List.getElem_mem hw) (List.getElem_mem hz) hp]
  exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hw))

end TheoremP.Mobius.Stage.Ordinary
