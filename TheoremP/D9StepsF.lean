module

public import TheoremP.D9HinjSplit

@[expose] public section

/-!
# The step list on full-board edges (option 2)

HELD (H10). Second Lean seat, P vs NP team (account 3), 23 Dec 2026. Trust: F once built.

The decoder of option 2 (`D9Agree`) works on the full board and gets `ρ` only at the `base`
step. Its edge steps therefore carry the **full-board** edge `emb ρ e` (`ρ.edge e` for a
`Restriction`), not the restricted edge `e`. This file restates `stepList`, the decoder frame
and the reduction for that:

* `DStepF`, `stepListF S emb y`: the full-board edges of `T` in order with their tags, then
  `base ρ`, then the fictitious labels.
* `stepListF_injOn`: the step list determines the input, given `OrderOK` and injective `emb ρ`.
* `EdgeBaseF` (second seat, the edge-step lemma, replacing `EdgeBase`): a decoder recovers
  positions `0..|order|` of `stepListF` (full-board edge steps, then `base`) from `enc y` and
  the decoded prefix.
* `hinj_of_splitF`: `EdgeBaseF` + `FictDecodable` + `OrderOK` + `hlen` + injective `emb` ⇒
  `Set.InjOn (enc Dt S) (Inputs S Z)`. After `base`, the decoder reads T as the `emb ρ`
  preimage of the decoded full-board edges.
-/

noncomputable section
namespace TheoremP.Mobius.Deferred
open Finset Classical Matching TheoremP.Mobius.Stage

variable {γ W : Type} {a c M N : ℕ}

/-- One decoder step, with edges on the full board `E M N`. -/
inductive DStepF (γ : Type) (M N : ℕ) (β : Type) where
  | edge (e : E M N) (t : Fin 4 × Bool)
  | base (ρ : γ)
  | fict (l : β)

def DStepF.edgeOf {β : Type} : DStepF γ M N β → Option (E M N)
  | .edge e _ => some e
  | _ => none
def DStepF.baseOf {β : Type} : DStepF γ M N β → Option γ
  | .base ρ => some ρ
  | _ => none
def DStepF.fictOf {β : Type} : DStepF γ M N β → Option β
  | .fict l => some l
  | _ => none

/-- **The step list on full-board edges.** -/
def stepListF (S : TreeSide γ a c (Vtx a c)) (emb : γ → E a c → E M N)
    (y : Input γ a c (Vtx a c)) : List (DStepF γ M N (Vtx a c)) :=
  ((S.order y.1.1 y.1.2).map (fun e => DStepF.edge (emb y.1.1 e) (S.tag y.1.1 y.1.2 e)) ++
    [DStepF.base y.1.1]) ++ y.2.map DStepF.fict

section Lemmas
variable (S : TreeSide γ a c (Vtx a c)) (emb : γ → E a c → E M N)

lemma fmF_fict_base (l : List (Vtx a c)) :
    (l.map (DStepF.fict (γ := γ) (M := M) (N := N))).filterMap DStepF.baseOf = [] := by
  induction l with
  | nil => rfl
  | cons x l ih => simpa [List.filterMap_cons, DStepF.baseOf] using ih
lemma fmF_fict_edge (l : List (Vtx a c)) :
    (l.map (DStepF.fict (γ := γ) (M := M) (N := N))).filterMap DStepF.edgeOf = [] := by
  induction l with
  | nil => rfl
  | cons x l ih => simpa [List.filterMap_cons, DStepF.edgeOf] using ih
lemma fmF_fict_fict (l : List (Vtx a c)) :
    (l.map (DStepF.fict (γ := γ) (M := M) (N := N))).filterMap DStepF.fictOf = l := by
  induction l with
  | nil => rfl
  | cons x l ih => simpa [List.filterMap_cons, DStepF.fictOf] using ih
lemma fmF_edge_base (l : List (E a c)) (f : E a c → E M N) (t : E a c → Fin 4 × Bool) :
    (l.map fun e => (DStepF.edge (f e) (t e) : DStepF γ M N (Vtx a c))).filterMap
      DStepF.baseOf = [] := by
  induction l with
  | nil => rfl
  | cons x l ih => simpa [List.filterMap_cons, DStepF.baseOf] using ih
lemma fmF_edge_edge (l : List (E a c)) (f : E a c → E M N) (t : E a c → Fin 4 × Bool) :
    (l.map fun e => (DStepF.edge (f e) (t e) : DStepF γ M N (Vtx a c))).filterMap
      DStepF.edgeOf = l.map f := by
  induction l with
  | nil => rfl
  | cons x l ih => simpa [List.filterMap_cons, DStepF.edgeOf] using ih
lemma fmF_edge_fict (l : List (E a c)) (f : E a c → E M N) (t : E a c → Fin 4 × Bool) :
    (l.map fun e => (DStepF.edge (f e) (t e) : DStepF γ M N (Vtx a c))).filterMap
      DStepF.fictOf = [] := by
  induction l with
  | nil => rfl
  | cons x l ih => simpa [List.filterMap_cons, DStepF.fictOf] using ih

lemma stepListF_base (y : Input γ a c (Vtx a c)) :
    (stepListF S emb y).filterMap DStepF.baseOf = [y.1.1] := by
  rw [stepListF, List.filterMap_append, List.filterMap_append, fmF_edge_base, fmF_fict_base]
  rfl
lemma stepListF_edges (y : Input γ a c (Vtx a c)) :
    (stepListF S emb y).filterMap DStepF.edgeOf = (S.order y.1.1 y.1.2).map (emb y.1.1) := by
  rw [stepListF, List.filterMap_append, List.filterMap_append, fmF_edge_edge, fmF_fict_edge]
  simp [DStepF.edgeOf, List.filterMap_cons]
lemma stepListF_ficts (y : Input γ a c (Vtx a c)) :
    (stepListF S emb y).filterMap DStepF.fictOf = y.2 := by
  rw [stepListF, List.filterMap_append, List.filterMap_append, fmF_edge_fict, fmF_fict_fict]
  simp [DStepF.fictOf, List.filterMap_cons]

/-- The restricted `T` from the decoded full-board edges. -/
def pullEdges (f : E a c → E M N) (L : List (E M N)) : Finset (E a c) :=
  univ.filter fun e => f e ∈ L

lemma pullEdges_map {f : E a c → E M N} (hf : Function.Injective f) (L : List (E a c)) :
    pullEdges f (L.map f) = L.toFinset := by
  ext e; simp [pullEdges, hf.eq_iff]

/-- **The step list determines the input.** -/
theorem stepListF_injOn (Z : Set (Σ _ : γ, Finset (E a c))) (hO : S.OrderOK Z)
    (hemb : ∀ ρ, Function.Injective (emb ρ)) : Set.InjOn (stepListF S emb) (Inputs S Z) := by
  rintro ⟨⟨ρ, T⟩, l⟩ ⟨hZ, -⟩ ⟨⟨ρ', T'⟩, l'⟩ ⟨hZ', -⟩ h
  have hb := congrArg (List.filterMap DStepF.baseOf) h
  have he := congrArg (List.filterMap DStepF.edgeOf) h
  have hf := congrArg (List.filterMap DStepF.fictOf) h
  rw [stepListF_base, stepListF_base, List.cons.injEq] at hb
  rw [stepListF_edges, stepListF_edges] at he
  rw [stepListF_ficts, stepListF_ficts] at hf
  simp only at hb he hf
  obtain rfl := hb.1
  have h1 := hO _ hZ
  have h2 := hO _ hZ'
  simp only at h1 h2
  have hT : T = T' := by
    rw [← h1, ← h2, ← pullEdges_map (hemb ρ), ← pullEdges_map (hemb ρ), he]
  subst hT; subst hf
  rfl

end Lemmas

/-- **`EdgeBaseF` (second seat, the edge-step lemma on full-board edges).** -/
def EdgeBaseF [DecidableEq (E M N)] (Dt : EncData γ a c M N W) (S : TreeSide γ a c (Vtx a c))
    (Z : Set (Σ _ : γ, Finset (E a c))) : Prop :=
  ∃ edec : Finset (E M N) × W → List (DStepF γ M N (Vtx a c)) → Option (DStepF γ M N (Vtx a c)),
    ∀ y ∈ Inputs S Z, ∀ i (hi : i ≤ (S.order y.1.1 y.1.2).length),
      edec (enc Dt S y) ((stepListF S Dt.emb y).take i) =
        some ((stepListF S Dt.emb y)[i]'(by simp [stepListF]; omega))

section Reduction
variable [DecidableEq (E M N)] (Dt : EncData γ a c M N W) (S : TreeSide γ a c (Vtx a c))

lemma takeF_edges (y : Input γ a c (Vtx a c)) {i : ℕ} (hi : i ≤ (S.order y.1.1 y.1.2).length) :
    ((stepListF S Dt.emb y).take i).filterMap DStepF.baseOf = [] := by
  rw [stepListF, List.append_assoc, List.take_append_of_le_length (by simpa using hi)]
  rw [List.filterMap_eq_nil_iff]
  intro s hs
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take hs)
  rfl

lemma takeF_ficts (y : Input γ a c (Vtx a c)) (k : ℕ) :
    (stepListF S Dt.emb y).take ((S.order y.1.1 y.1.2).length + 1 + k) =
      ((S.order y.1.1 y.1.2).map
          (fun e => DStepF.edge (Dt.emb y.1.1 e) (S.tag y.1.1 y.1.2 e)) ++
        [DStepF.base y.1.1]) ++ (y.2.take k).map DStepF.fict := by
  rw [stepListF, List.take_append, List.take_of_length_le (by simp)]
  simp [List.map_take]

/-- The decoder: `edec` until `base`, then the fictitious labels by `FictHit`. -/
def fullDecF (edec : Finset (E M N) × W → List (DStepF γ M N (Vtx a c)) →
      Option (DStepF γ M N (Vtx a c))) (flen : γ → Finset (E a c) → ℕ)
    (o : Finset (E M N) × W) (pre : List (DStepF γ M N (Vtx a c))) :
    Option (DStepF γ M N (Vtx a c)) :=
  match (pre.filterMap DStepF.baseOf).head? with
  | none => edec o pre
  | some ρ =>
    let T := pullEdges (Dt.emb ρ) (pre.filterMap DStepF.edgeOf)
    let k := (pre.filterMap DStepF.fictOf).length
    if k < flen ρ T then
      if h : ∃ lab, FictHit Dt ρ T o.1 k lab then some (DStepF.fict h.choose) else none
    else none

/-- `hinj_of_steps'` for `stepListF`. -/
theorem hinj_of_stepsF {O : Type} (Z : Set (Σ _ : γ, Finset (E a c))) (hO : S.OrderOK Z)
    (emb : γ → E a c → E M N) (hemb : ∀ ρ, Function.Injective (emb ρ))
    (enc' : Input γ a c (Vtx a c) → O)
    (dec : O → List (DStepF γ M N (Vtx a c)) → Option (DStepF γ M N (Vtx a c)))
    (hdec : ∀ y ∈ Inputs S Z, ∀ i (h : i < (stepListF S emb y).length),
      dec (enc' y) ((stepListF S emb y).take i) = some (stepListF S emb y)[i])
    (hend : ∀ y ∈ Inputs S Z, dec (enc' y) (stepListF S emb y) = none) :
    Set.InjOn enc' (Inputs S Z) := by
  intro y hy y' hy' he
  apply stepListF_injOn S emb Z hO hemb hy hy'
  exact prefix_decoder_aux (fun _ => enc' y) dec (hdec y hy) (hend y hy)
    (fun i h => by simpa [he] using hdec y' hy' i h) (by simpa [he] using hend y' hy') rfl
    (stepListF S emb y) [] (stepListF S emb y') rfl rfl

/-- **`hinj` from `EdgeBaseF` and `FictDecodable`.** -/
theorem hinj_of_splitF (Z : Set (Σ _ : γ, Finset (E a c))) (hO : S.OrderOK Z)
    (hemb : ∀ ρ, Function.Injective (Dt.emb ρ)) (flen : γ → Finset (E a c) → ℕ)
    (hlen : ∀ y ∈ Inputs S Z, y.2.length = flen y.1.1 y.1.2)
    (hE : EdgeBaseF Dt S Z) (hF : FictDecodable Dt S Z) :
    Set.InjOn (enc Dt S) (Inputs S Z) := by
  obtain ⟨edec, hed⟩ := hE
  have key : ∀ y ∈ Inputs S Z, ∀ k, k ≤ y.2.length →
      fullDecF Dt edec flen (enc Dt S y)
        ((stepListF S Dt.emb y).take ((S.order y.1.1 y.1.2).length + 1 + k)) =
      if hk : k < y.2.length then some (DStepF.fict y.2[k]) else none := by
    intro y hy k hk
    rw [takeF_ficts]
    have hb : (((S.order y.1.1 y.1.2).map
          (fun e => DStepF.edge (Dt.emb y.1.1 e) (S.tag y.1.1 y.1.2 e)) ++
        [DStepF.base y.1.1]) ++ (y.2.take k).map DStepF.fict).filterMap DStepF.baseOf =
        [y.1.1] := by
      rw [List.filterMap_append, List.filterMap_append, fmF_edge_base, fmF_fict_base]; rfl
    have he : pullEdges (Dt.emb y.1.1) ((((S.order y.1.1 y.1.2).map
          (fun e => DStepF.edge (Dt.emb y.1.1 e) (S.tag y.1.1 y.1.2 e)) ++
        [DStepF.base y.1.1]) ++ (y.2.take k).map DStepF.fict).filterMap DStepF.edgeOf) =
        y.1.2 := by
      rw [List.filterMap_append, List.filterMap_append, fmF_edge_edge, fmF_fict_edge]
      have h2 : List.filterMap DStepF.edgeOf
          [(DStepF.base y.1.1 : DStepF γ M N (Vtx a c))] = [] := rfl
      rw [h2, List.append_nil, List.append_nil, pullEdges_map (hemb _)]
      exact hO _ hy.1
    have hf : ((((S.order y.1.1 y.1.2).map
          (fun e => DStepF.edge (Dt.emb y.1.1 e) (S.tag y.1.1 y.1.2 e)) ++
        [DStepF.base y.1.1]) ++ (y.2.take k).map DStepF.fict).filterMap
          DStepF.fictOf).length = k := by
      rw [List.filterMap_append, List.filterMap_append, fmF_edge_fict, fmF_fict_fict]
      simp [DStepF.fictOf, List.filterMap_cons]; omega
    unfold fullDecF
    rw [hb]
    simp only [List.head?_cons]
    rw [he, hf, ← hlen y hy]
    by_cases hk' : k < y.2.length
    · have hex : ∃ lab, FictHit Dt y.1.1 y.1.2 (enc Dt S y).1 k lab :=
        ⟨_, (hF y hy k hk' _).2 rfl⟩
      rw [dif_pos hk', if_pos hk', dif_pos hex]
      rw [(hF y hy k hk' _).1 hex.choose_spec]
    · rw [dif_neg hk', if_neg hk']
  refine hinj_of_stepsF S Z hO Dt.emb hemb (enc Dt S) (fullDecF Dt edec flen) ?_ ?_
  · intro y hy i hi
    by_cases hie : i ≤ (S.order y.1.1 y.1.2).length
    · unfold fullDecF
      rw [takeF_edges Dt S y hie]
      exact hed y hy i hie
    · obtain ⟨k, rfl⟩ : ∃ k, i = (S.order y.1.1 y.1.2).length + 1 + k :=
        ⟨i - (S.order y.1.1 y.1.2).length - 1, by omega⟩
      have hlt : k < y.2.length := by simp [stepListF] at hi; omega
      rw [key y hy k hlt.le, dif_pos hlt]
      congr 1
      simp only [stepListF]
      rw [List.getElem_append_right (by simp)]
      simp
  · intro y hy
    have h := key y hy y.2.length le_rfl
    rw [dif_neg (lt_irrefl _)] at h
    rw [← h]
    congr 1
    rw [List.take_of_length_le (by simp [stepListF]; omega)]

end Reduction

end TheoremP.Mobius.Deferred
