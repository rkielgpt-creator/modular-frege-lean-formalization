module

public import TheoremP.D9ClassActual
public import TheoremP.D9ClassTrace

@[expose] public section

/-!
# Placing the partner digits in the extended word

The chronological block lengths determine all offsets. Within one block
the original center set determines the order of its partner fields. This
lets the reader obtain all actual answers before knowing the restriction.
-/
noncomputable section
namespace TheoremP.Mobius.Stage.ClassFrame
open Finset Classical Matching Deferred

variable {m b n t j N₂ L Q : ℕ} {ι γ : Type} {Jt : ι → Finset (E (m+b) m)} {θ : ℝ}
local notation "Frm" => ClassFrame Jt θ t
local notation "Y" => Input γ (n+b) n (Vtx (n+b) n)
local notation "Board" => Finset (E (m+b) m)

variable [NeZero N₂]

def partnerTape (N₂ : ℕ) [NeZero N₂] (R T : Board) (fs : List Frm) : List (Fin N₂) :=
  fs.flatMap fun f => List.ofFn (classPartners (a := f.cs.length) N₂ R T f.cs.toFinset)

lemma partnerTape_length (R T : Board) (fs : List Frm) :
    (partnerTape N₂ R T fs).length = (collect fs).length := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [partnerTape, collect, List.flatMap_cons, List.length_append, List.length_ofFn]
    exact congrArg (f.cs.length + ·) ih

lemma partnerTape_get (R T : Board) (pre fs : List Frm) (f : Frm) (i : Fin f.cs.length) :
    (partnerTape N₂ R T (pre ++ f::fs))[(collect pre).length+i.val]? =
      some (classPartners N₂ R T f.cs.toFinset i) := by
  rw [partnerTape,List.flatMap_append]
  change (partnerTape N₂ R T pre ++ partnerTape N₂ R T (f::fs))[_]? = _
  rw [List.getElem?_append_right (by rw [partnerTape_length]; omega),
    partnerTape_length,Nat.add_sub_cancel_left,partnerTape,List.flatMap_cons,
    List.getElem?_append_left (by rw [List.length_ofFn];omega),
    List.getElem?_eq_getElem (by rw [List.length_ofFn];omega),List.getElem_ofFn]

def installPartners (W : WordParamsX γ (n+b) n j N₂ L Q)
    (R T : Y → Board) (layout : Y → List Frm) :=
  { W with partner := fun y i => (partnerTape N₂ (R y) (T y) (layout y))[i.val]?.getD 0 }

def partnerAt (w : WordX j N₂ L Q) (i : ℕ) : Fin N₂ :=
  if h : i < j then if g : w.1 ⟨i,h⟩ = 0 then w.2.2.1 ⟨⟨i,h⟩,g⟩ else 0 else 0

def readFrameEdges (w : WordX j N₂ L Q) (R : Board) (o a : ℕ) (C : Finset (Vtx (m+b) m)) :=
  readClassAnswers R C (fun i : Fin a => partnerAt w (o+i.val))

theorem framePartners_read (S : TreeSide γ (n+b) n (Vtx (n+b) n))
    (W : WordParamsX γ (n+b) n j N₂ L Q) (y : Y)
    (R T : Y → Board) (layout : Y → List Frm) (pre fs : List Frm) (f : Frm)
    (hl : layout y = pre ++ f::fs)
    (hs : (collect (layout y)).length ≤ j)
    (htag : ∀ i : Fin j, i.val < (collect (layout y)).length → tagAt S y i = 0)
    (hread : ∀ a, ∀ C ⊆ (collect (layout y)).toFinset,
      C.card = a → readClassAnswers (R y) C (classPartners (a := a) N₂ (R y) (T y) C) =
        classAnswers (T y) C) :
    let w := mkWordX S (installPartners W R T layout) y
    readFrameEdges w (R y) (collect pre).length f.cs.length f.cs.toFinset =
      classAnswers (T y) f.cs.toFinset := by
  intro w
  have he : collect (layout y) = collect pre ++ (f.cs ++ collect fs) := by
    rw [hl,collect,List.flatMap_append,List.flatMap_cons]; rfl
  have hsub : f.cs.toFinset ⊆ (collect (layout y)).toFinset := by
    rw [he,List.toFinset_append,List.toFinset_append]
    exact fun _ h => mem_union_right _ (mem_union_left _ h)
  unfold readFrameEdges
  rw [← hread _ _ hsub (List.toFinset_card_of_nodup f.nd)]
  apply congrArg (readClassAnswers (R y) f.cs.toFinset)
  funext i
  have hi : (collect pre).length + i.val < (collect (layout y)).length := by
    rw [he,List.length_append,List.length_append]
    omega
  have hj := hi.trans_le hs
  have hz : w.1 ⟨_,hj⟩ = 0 := htag _ hi
  rw [partnerAt,dite_eq_left hj,dite_eq_left hz]
  change (partnerTape N₂ (R y) (T y) (layout y))[(collect pre).length+i.val]?.getD 0 = _
  rw [hl,partnerTape_get]
  rfl

set_option maxHeartbeats 1200000 in
/-- The actual partner channel on the counted support. The code uses the
observed first component, which is independent of the word fields. -/
theorem framePartners_supWit {ks kt D : ℕ} [NeZero (2*n)] (hb : b ≤ n)
    (fam : Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (bit : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)
    (tagRest : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Fin 4 × Bool)
    (W : WordParamsX (Restriction (m+b) m (n+b) n) (n+b) n j (2*n) L Q)
    (layout : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → List Frm)
    (y : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n))
    (hx : y.1.2 ∈ supportFamily n b ks kt D (fam y.1.1) (query y.1.1) (sat y.1.1))
    (pre fs : List Frm) (f : Frm) (hl : layout y = pre ++ f::fs) :
    let wlog := fun ρ T => (supWit ks kt D fam query sat ⟨ρ, T⟩).log
    let used := fun ρ T => (supWit ks kt D fam query sat ⟨ρ, T⟩).used₀
    let S := TreeSide.ofLog (fun ρ _ => fam ρ) wlog used bit tagRest
    let Dt := EncData.ofRestriction (fun ρ T => centersAux (wlog ρ T).reverse) (mkWordX S W)
    let R := fun z => (enc Dt S z).1
    let T := fun z : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) =>
      z.1.2.map z.1.1.edge
    let w := mkWordX S (installPartners W R T layout) y
    y.2 ∈ S.fictSet y.1.1 y.1.2 → (S.order y.1.1 y.1.2).length = j →
    collect (layout y) = (centersAux (wlog y.1.1 y.1.2).reverse).map y.1.1.vertex →
    readFrameEdges w (R y) (collect pre).length f.cs.length f.cs.toFinset =
      classAnswers (T y) f.cs.toFinset := by
  intro wlog used S Dt R T w hy hj hd
  have hsize : (collect (layout y)).length = (logStars (wlog y.1.1 y.1.2).reverse).length := by
    rw [hd,List.length_map,logStars_length]
  apply framePartners_read S W y R T layout pre fs f hl
  · rw [hsize,← hj]
    simp [S,TreeSide.ofLog,TreeSide.ofCState,Deferred.orderOf]
  · intro i hi
    rw [hsize] at hi
    unfold tagAt
    simp only [S,TreeSide.ofLog,TreeSide.ofCState,Deferred.orderOf,List.getElem?_append_left hi,
      List.getElem?_eq_getElem hi,tagOf,ite_eq_left (List.getElem_mem hi)]
  · rw [hd]
    exact partners_supWit hb fam query sat bit tagRest (mkWordX S W) y hx hy

end TheoremP.Mobius.Stage.ClassFrame
