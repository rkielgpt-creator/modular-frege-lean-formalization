module

public import TheoremP.D9PairReplay

@[expose] public section
/-! HELD H10. Recover the fixed matching directly from the full support image.
No orientation, commitment list, or center images are required at decode time. -/
noncomputable section
namespace TheoremP.Mobius.Deferred
open Finset Classical Matching TheoremP.Mobius.Stage
variable {M N a c : ℕ} {W : Type}

def eraseIncident (R P : Finset (E M N)) : Finset (E M N) :=
  R.filter fun e => ∀ f ∈ P, e.1 ≠ f.1 ∧ e.2 ≠ f.2

theorem eraseIncident_correct (r : Restriction M N a c)
    (P : Finset (E a c)) (X Y : Finset (E M N))
    (hX : ∀ e ∈ X, ∃ f ∈ P, e.1 = (r.edge f).1 ∨ e.2 = (r.edge f).2)
    (hY : ∀ e ∈ Y, ∀ f ∈ P, e.1 ≠ (r.edge f).1 ∧ e.2 ≠ (r.edge f).2) :
    eraseIncident (r.fixed ∪ X ∪ Y) (P.map r.edge) = r.fixed ∪ Y := by
  ext e
  simp only [eraseIncident, mem_filter, mem_union, mem_map]
  constructor
  · rintro ⟨(hf | hx) | hy, hs⟩
    · exact Or.inl hf
    · obtain ⟨f, hf, he⟩ := hX e hx
      have h := hs (r.edge f) ⟨f, hf, rfl⟩
      exact False.elim (he.elim h.1 h.2)
    · exact Or.inr hy
  · rintro (hf | hy)
    · refine ⟨Or.inl (Or.inl hf), ?_⟩
      rintro _ ⟨f, _, rfl⟩
      exact r.separate hf f
    · refine ⟨Or.inr hy, ?_⟩
      rintro _ ⟨f, h, rfl⟩
      exact hY e hy f h

theorem eraseIncident_enc
    (centers : Restriction M N a c → Finset (E a c) → List (Vtx a c))
    (word : Input (Restriction M N a c) a c (Vtx a c) → W)
    (S : TreeSide (Restriction M N a c) a c (Vtx a c))
    (y : Input (Restriction M N a c) a c (Vtx a c))
    (ho : (S.order y.1.1 y.1.2).toFinset = y.1.2)
    (hc : ∀ w ∈ centers y.1.1 y.1.2, ∃ f ∈ y.1.2, At w f) :
    eraseIncident (enc (EncData.ofRestriction centers word) S y).1
      (y.1.2.map y.1.1.edge) = y.1.1.fixed := by
  let r := y.1.1
  let Dt := EncData.ofRestriction centers word
  let X := ((newCommits S y).map r.edge).toFinset ∪ ((fictEdges Dt y).map r.edge).toFinset
  have hx : ∀ e ∈ X, ∃ f ∈ y.1.2, e.1 = (r.edge f).1 ∨ e.2 = (r.edge f).2 := by
    intro e he
    simp only [X, mem_union, List.mem_toFinset, List.mem_map] at he
    rcases he with ⟨f,hf,rfl⟩ | ⟨f,hf,rfl⟩
    · exact ⟨f, ho ▸ List.mem_toFinset.mpr (List.mem_filter.mp hf).1, Or.inl rfl⟩
    · obtain ⟨p,hp,he⟩ := List.mem_filterMap.mp hf
      obtain ⟨g,hg,hat⟩ := hc p.1 (List.of_mem_zip hp).1
      have hat' := pairEdge_at he
      refine ⟨g,hg,?_⟩
      have h1 := (r.incident f p.1).mpr hat'
      have h2 := (r.incident g p.1).mpr hat
      generalize r.vertex p.1 = w at h1 h2
      cases w <;> simp [At] at h1 h2 <;> grind
  have h := eraseIncident_correct r y.1.2 X ∅ hx (by simp)
  simp only [Finset.union_empty] at h
  change eraseIncident (r.fixed ∪ ((newCommits S y).map r.edge).toFinset ∪ ((fictEdges Dt y).map r.edge).toFinset) (y.1.2.map r.edge) = r.fixed
  rw [union_assoc]
  exact h

#print axioms eraseIncident_correct
#print axioms eraseIncident_enc

/-- Variant of D9PairReplay.pairDecodable_of_replay needing only the final support image. -/
theorem pairDecodable_of_image_replay {m n b : ℕ} {hn : n ≤ m}
    {Bad : Finset (Fin (m+b)) × Finset (Fin m) → Prop}
    (centers : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → List (Vtx (n+b) n))
    (word : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → W)
    (S : TreeSide (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n))
    (Z : Set (Σ _ : Restriction (m+b) m (n+b) n, Finset (E (n+b) n)))
    (hZ : ∀ x ∈ Z, x.1 ∈ goodΩ hn Bad)
    {D : Type} (init : D) (stepD : Finset (E (m+b) m) × W → ℕ → D → D)
    (nstD : Finset (E (m+b) m) × W → ℕ)
    (tImgOf : D → Finset (E (m+b) m))
    (tr : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → ℕ → D)
    (nst : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → ℕ)
    (hinit : ∀ y ∈ Inputs S Z, tr y 0 = init)
    (hstep : ∀ y ∈ Inputs S Z, ∀ s < nst y,
      stepD (enc (EncData.ofRestriction centers word) S y) s (tr y s) = tr y (s+1))
    (hnst : ∀ y ∈ Inputs S Z, nstD (enc (EncData.ofRestriction centers word) S y) = nst y)
    (hfinT : ∀ y ∈ Inputs S Z, tImgOf (tr y (nst y)) = y.1.2.map y.1.1.edge)
    (ho : S.OrderOK Z)
    (hc : ∀ x ∈ Z, ∀ w ∈ centers x.1 x.2, ∃ f ∈ x.2, At w f) :
    PairDecodable (EncData.ofRestriction centers word) S Z := by
  refine ⟨fun o =>
    let d := runD stepD o init (nstD o)
    match canonOf hn (eraseIncident o.1 (tImgOf d)) with
    | none => none
    | some ρ => some ⟨ρ, univ.filter fun e => ρ.edge e ∈ tImgOf d⟩, ?_⟩
  intro y hy
  have hrun : runD stepD (enc (EncData.ofRestriction centers word) S y) init
      (nstD (enc (EncData.ofRestriction centers word) S y)) = tr y (nst y) := by
    rw [hnst y hy, ← hinit y hy]
    exact runD_eq stepD _ (tr y) (nst y) rfl (hstep y hy) _ le_rfl
  simp only [hrun, hfinT y hy]
  rw [eraseIncident_enc centers word S y (ho _ hy.1) (hc _ hy.1), canonOf_fixed (hZ _ hy.1)]
  ext e
  simp

#print axioms pairDecodable_of_image_replay
end TheoremP.Mobius.Deferred

