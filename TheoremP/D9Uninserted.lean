module

public import TheoremP.D9FreshWit
public import TheoremP.D9Potential
public import TheoremP.D9OrderLen
public import TheoremP.D9ClassActual

@[expose] public section

/-!
# Freeness of noninserted answers and retained absences

Both endpoints of any support edge of tag 2 or 3 are free even in the
initial augmented matching. This remains true after reinserting any other
support edges. To use the cross-disjointness lemma of D9FreshWit we first
tag every nonstar as a commitment in an auxiliary tree side. This leaves
the actual transcript set and every center unchanged.
-/
noncomputable section
namespace TheoremP.Mobius.Deferred
open Finset Classical Matching TheoremP.Mobius.Stage

variable {m n b : ℕ} {W : Type}
local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "Ed" => E (n+b) n
local notation "Y" => Input Rs (n+b) n (Vtx (n+b) n)

variable (ks k D : ℕ)
    (fam : Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (bit : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)
    (rest : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Fin 4 × Bool)
    (word : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → W)
    (y : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n))

local notation "wit" => supWit ks k D fam query sat
local notation "logF" => (fun ρ T => UnionWitness.log (wit (Sigma.mk ρ T)))
local notation "initF" => (fun ρ T => UnionWitness.used₀ (wit (Sigma.mk ρ T)))
local notation "side" => TreeSide.ofLog (fun ρ _ => fam ρ) logF initF bit rest
local notation "dt" => EncData.ofRestriction (fun ρ T => centersAux (List.reverse (logF ρ T))) word

set_option maxHeartbeats 1500000 in
theorem noninserted_supWit
    (hx : y.1.2 ∈ supportFamily n b ks k D (fam y.1.1) (query y.1.1) (sat y.1.1))
    (hy : y.2 ∈ transcripts CState.opts CState.next
      (s₀U fam wit y.1).slots.length (s₀U fam wit y.1))
    {e : Ed} (he : e ∈ y.1.2)
    (hn : ((side).tag y.1.1 y.1.2 e).1 ≠ 0) (hc : ((side).tag y.1.1 y.1.2 e).1 ≠ 1)
    (P : Finset Ed) (hp : P ⊆ y.1.2) (hpe : e ∉ P) :
    freeE ((enc dt side y).1 ∪ P.map y.1.1.edge) (y.1.1.edge e) := by
  have hst := supWit_treeStars ks k D fam query sat y.1 hx
  have hat := supWit_star_at ks k D fam query sat y.1 hx
  have hT := (mem_supportFamily hx).1
  have hlog : e ∉ logStars (wit y.1).log.reverse := by
    intro h
    apply hn
    change (tagOf (wit y.1).log (bit y.1.1 y.1.2) (rest y.1.1 y.1.2) e).1 = 0
    rw [tagOf,ite_eq_left h]
  let allC := fun (_ : Rs) (_ : Finset Ed) (_ : Ed) => ((1 : Fin 4),false)
  have hx' : e ∈ newCommits (TreeSide.ofLog (fun ρ _ => fam ρ) logF initF bit allC) y := by
    refine List.mem_filter.2 ⟨?_,?_⟩
    · apply List.mem_toFinset.1
      change e ∈ (orderOf (wit y.1).log y.1.2).toFinset
      rw [orderOf_toFinset _ _ hst]
      exact he
    · change decide ((tagOf (wit y.1).log (bit y.1.1 y.1.2) (allC y.1.1 y.1.2) e).1 = 1) = true
      simp [tagOf,allC,hlog]
  have hends : ∀ f ∈ y.1.2, Sum.inl f.1 ∈ (wit y.1).used₀ ∧ Sum.inr f.2 ∈ (wit y.1).used₀ := by
    intro f hf
    rw [supWit,dite_eq_left hx]
    exact ends_mem hf
  have hd := f3_ofLog (fun ρ _ => fam ρ) logF initF bit allC y hy hT hst hat hends e hx'
  have hf := f1_ofLog (fun ρ _ => fam ρ) logF initF bit rest y hst
  have hu : ∀ w : Vtx (n+b) n, At w e →
      Free ((enc dt side y).1 ∪ P.map y.1.1.edge) (y.1.1.vertex w) := by
    intro w hw f hfm hfw
    rcases mem_union.1 hfm with hfm | hfm
    · change f ∈ y.1.1.fixed ∪ ((newCommits side y).map y.1.1.edge).toFinset ∪
        ((fictEdges dt y).map y.1.1.edge).toFinset at hfm
      rcases mem_union.1 hfm with hfm | hfm
      · rcases mem_union.1 hfm with hfm | hfm
        · exact y.1.1.free w f hfm hfw
        · obtain ⟨g,hg,rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hfm)
          obtain ⟨ho,hg⟩ := List.mem_filter.1 hg
          have heq := at_unique' hT (hf.2 g ho) he ((y.1.1.incident _ _).1 hfw) hw
          subst g
          exact hc (of_decide_eq_true hg)
      · obtain ⟨g,hg,rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hfm)
        have hgw := (y.1.1.incident _ _).1 hfw
        have hfg := fict_ends (centersAux (wit y.1).log.reverse) y.2 g hg
        cases w with
        | inl i =>
          have heq : g.1 = e.1 := (show g.1 = i from hgw).trans (show e.1 = i from hw).symm
          have hw' := hfg.1
          rw [heq] at hw'
          exact hd.1 hw'
        | inr i =>
          have heq : g.2 = e.2 := (show g.2 = i from hgw).trans (show e.2 = i from hw).symm
          have hw' := hfg.2
          rw [heq] at hw'
          exact hd.2 hw'
    · obtain ⟨g,hg,rfl⟩ := mem_map.1 hfm
      have heq := at_unique' hT (hp hg) he ((y.1.1.incident _ _).1 hfw) hw
      exact hpe (heq ▸ hg)
  exact ⟨hu (.inl e.1) rfl,hu (.inr e.2) rfl⟩

/-- Once the class center or saturation center is read, an ordinary
opposite-side index in the initial augmented matching suffices. -/
theorem sat_read_uninserted [NeZero (2*n)] (ρ : Restriction (m+b) m (n+b) n)
    {R A : Finset (E (m+b) m)} (hr : ρ.fixed ⊆ R) (hb : b ≤ n)
    {w : Vtx (m+b) m} {e : E (m+b) m} (ha : At w e) (hf : freeE (R ∪ A) e) :
    (partnerField.read R w (partnerField.idx (2*n) R w (mate w e))).bind (pairEdge w) = some e := by
  have hfree : Free R (mate w e) := by
    cases w with
    | inl _ => exact free_mono subset_union_left hf.2
    | inr _ => exact free_mono subset_union_left hf.1
  have he := mate_pair ha
  rw [partnerField.read_idx (N := 2*n) (o := R) (p := w) (x := mate w e)
    (freeOpp_mem he hfree) (freeOpp_of_fixed ρ R hr hb w)]
  exact he

/-- No matching assumption on the decoder's enlarged set is needed. -/
theorem residual_read_uninserted {u : ℕ} [NeZero u] {R C : Finset (E (m+b) m)}
    {e : E (m+b) m} (he : e ∈ C) (hf : freeE R e) (hb : (resCands R C).length ≤ u) :
    resField.read R C (resField.idx u R C e) = some e := by
  apply IdxField.read_idx
  · change e ∈ resCands R C
    exact mem_toList.2 (mem_filter.2 ⟨he,hf⟩)
  · exact hb

end TheoremP.Mobius.Deferred
