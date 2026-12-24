module

public import TheoremP.D9ChronoWitness
public import TheoremP.D9OrderLen

@[expose] public section

/-!
# Routing nonstar fields by chronological position

The physical order of support edges can depend on the restriction.
For every tag we have as many physical places as chronological places.
Choose a routing using only the two tag vectors, never the names of
the edges. The reader therefore knows the routing at a word collision.
Star tape and star partners retain their existing placement throughout.
-/
noncomputable section
namespace TheoremP.Mobius.Deferred.ChronoLane
open Finset Classical Matching TheoremP.Mobius.Stage
variable {j a c N₂ L Q : ℕ} {γ : Type}

def route (τ κ : Fin j → Fin 4) : Fin j ≃ Fin j :=
  if h : ∃ p : Fin j ≃ Fin j, ∀ i, τ (p i) = κ i then h.choose else Equiv.refl _

def Valid (τ κ : Fin j → Fin 4) : Prop := ∀ i, τ (route τ κ i) = κ i

theorem valid_of_lists (S : TreeSide γ a c (Vtx a c)) (y : Input γ a c (Vtx a c))
    (κ : Fin j → Fin 4) (xs : List (E a c))
    (hx : xs.Nodup) (hj : xs.length = j) (he : xs.toFinset = (S.order y.1.1 y.1.2).toFinset)
    (hl : (S.order y.1.1 y.1.2).length = j)
    (hk : ∀ i : Fin j, ∃ e, xs[i.val]? = some e ∧ κ i = (S.tag y.1.1 y.1.2 e).1) :
    Valid (tagAt S y) κ := by
  have hmatch : ∀ i : Fin j, ∃ u : Fin j, ∃ e,
      xs[i.val]? = some e ∧
      (S.order y.1.1 y.1.2)[u.val]? = some e ∧ tagAt S y u = κ i := by
    intro i
    obtain ⟨e,hie,hk'⟩ := hk i
    have hm := List.mem_toFinset.2 (List.mem_of_getElem? hie)
    rw [he,List.mem_toFinset] at hm
    obtain ⟨u,hu,heu⟩ := List.getElem_of_mem hm
    have hget : (S.order y.1.1 y.1.2)[u]? = some e := by
      rw [List.getElem?_eq_getElem hu,heu]
    refine ⟨⟨u,by rw [← hl]; exact hu⟩,e,hie,hget,?_⟩
    simp only [tagAt,hget,hk']
  choose p e hp hy ht using hmatch
  have pinj : Function.Injective p := by
    intro i u hi
    have hg := hy i
    rw [hi,hy u] at hg
    have heq : xs[i.val]? = xs[u.val]? := (hp i).trans (hg.symm.trans (hp u).symm)
    rw [List.getElem?_eq_getElem (show i.val < xs.length by rw [hj]; exact i.isLt),
        List.getElem?_eq_getElem (show u.val < xs.length by rw [hj]; exact u.isLt)] at heq
    exact Fin.ext (hx.getElem_inj_iff.mp (Option.some.inj heq))
  have hb : Function.Bijective p := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨pinj,rfl⟩
  have h : ∃ q : Fin j ≃ Fin j, ∀ i, tagAt S y (q i) = κ i :=
    ⟨Equiv.ofBijective p hb,ht⟩
  intro i
  rw [route,dite_eq_left h]
  exact h.choose_spec i

variable (S : TreeSide γ a c (Vtx a c)) (W : WordParamsX γ a c j N₂ L Q)
    (κ : Input γ a c (Vtx a c) → Fin j → Fin 4)

def place : WordParamsX γ a c j N₂ L Q :=
  { W with
    ex := fun y i => W.ex y ((route (tagAt S y) (κ y)).symm i)
    res := fun y i => W.res y ((route (tagAt S y) (κ y)).symm i)
    cidx := fun y i => if tagAt S y i = 1 then
      W.cidx y ((route (tagAt S y) (κ y)).symm i) else W.cidx y i }

def readSat (w : WordX j N₂ L Q) (v : Fin j → Fin 4) (i : Fin j) : Option (Fin N₂) :=
  if h : w.1 (route w.1 v i) = 2 then some (w.2.1.2.1 ⟨_,h⟩) else none

def readRes (w : WordX j N₂ L Q) (v : Fin j → Fin 4) (i : Fin j) : Option (Fin L) :=
  if h : w.1 (route w.1 v i) = 3 then some (w.2.1.2.2 ⟨_,h⟩) else none

def readCommit (w : WordX j N₂ L Q) (v : Fin j → Fin 4) (i : Fin j) : Option (Fin Q) :=
  if h : w.1 (route w.1 v i) = 1 then some (w.2.2.2 ⟨_,Or.inr h⟩) else none

theorem read_place (y : Input γ a c (Vtx a c)) (hv : Valid (tagAt S y) (κ y)) (i : Fin j) :
    let w := mkWordX S (place S W κ) y
    (κ y i = 1 → readCommit w (κ y) i = some (W.cidx y i)) ∧
    (κ y i = 2 → readSat w (κ y) i = some (W.ex y i)) ∧
    (κ y i = 3 → readRes w (κ y) i = some (W.res y i)) := by
  intro w
  refine ⟨?_,?_,?_⟩ <;> intro hi <;>
    simp only [readCommit,readSat,readRes,w,mkWordX,mkWord,place,
      dite_eq_left ((hv i).trans hi),ite_eq_left ((hv i).trans hi),Equiv.symm_apply_apply]

theorem preserve_star (y : Input γ a c (Vtx a c)) (i : Fin j) (hi : tagAt S y i = 0) :
    (place S W κ).cidx y i = W.cidx y i ∧ (place S W κ).partner y i = W.partner y i :=
  ⟨ite_eq_right (by rw [hi]; decide),rfl⟩


section Witness

variable {m n b r : ℕ} {δ : Type} (ks k D : ℕ)
    (F : δ × Fin (5 * 2^r + 2) → Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (i : δ × Fin (5 * 2^r + 2))
    (bit : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)
    (y : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n))

local notation "wit" => supWit ks k D (F i) query sat
local notation "K" => TreeSide.ofLog (fun ρ _ => F i ρ)
    (fun ρ T => UnionWitness.log (wit (Sigma.mk ρ T)))
    (fun ρ T => UnionWitness.used₀ (wit (Sigma.mk ρ T))) bit (commitTagF ks k D F query sat i)

set_option maxHeartbeats 1400000 in
theorem valid_supWit (h : y.1.2 ∈ supportFamily n b ks k D (F i y.1.1) (query y.1.1) (sat y.1.1))
    (hj : y.1.2.card = j) (endsGroup : Fin j → Bool) :
    let recs := Chrono.controls (witnessSeed ks k D F query sat i y.1.1 y.1.2)
      (witnessActive ks k D F query sat i y.1.1 y.1.2)
      y.1.2 (wit y.1).log endsGroup
    Valid (tagAt K y) (fun u => chronoTag (recs u).2) := by
  intro recs
  obtain ⟨hn,hm,hl,hk⟩ := Chrono.controls_supWit ks k D F query sat i _ _ h hj
    (bit y.1.1 y.1.2) endsGroup
  have hst := supWit_treeStars ks k D (F i) query sat y.1 h
  have hd : ((K).order y.1.1 y.1.2).Nodup :=
    (f1_ofLog (fun ρ _ => F i ρ) (fun ρ T => (wit ⟨ρ,T⟩).log)
      (fun ρ T => (wit ⟨ρ,T⟩).used₀) bit (commitTagF ks k D F query sat i) y hst).1
  have hset : ((K).order y.1.1 y.1.2).toFinset = y.1.2 := orderOf_toFinset _ _ hst
  refine valid_of_lists K y _ _ hn hl (hm.trans hset.symm) ?_ ?_
  · rw [← List.toFinset_card_of_nodup hd,hset,hj]
  · intro u
    obtain ⟨e,he,_,hv,_⟩ := hk u
    exact ⟨e,he,hv⟩

end Witness
end TheoremP.Mobius.Deferred.ChronoLane
