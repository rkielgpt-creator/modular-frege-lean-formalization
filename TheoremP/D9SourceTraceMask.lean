module

public import TheoremP.D9SourceTrace
public import TheoremP.D9MaskTrace

@[expose] public section

/-!
# Indexed class trace for the tagged mask policy

Each frame remembers the original diffuse set read from its own
occurrence in the filtered family. This assertion is pointwise on the
same good event and the same selected cut as the slot estimate.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching TheoremP.Light Deferred ModFrege TheoremP.Mobius.NetData

variable {m n b p d a : ℕ} {ι σ : Type} [Fintype ι] [LinearOrder ι]
    (G : Net p σ ι d) (g : σ → Bool → NetData.Mark (a+b) a)
    (τ : Restriction (a+b) a (m+b) m)
    (c : MaskCode m n b)
    (hdata : SweepData c (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col))
      (fun j => relab τ.row τ.col (lightO G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col) j)))
    {hnm : n ≤ m} (hn : 0 < n) (r t : ℕ) (𝒰 : Finset (Finset (E (m+b) m)))
    (i : ι × Fin (5 * 2^r + 2))

include hdata hn in
theorem sweep_source_trace (ks k D : ℕ)
    (x : Σ _ : Restriction (m+b) m (n+b) n, Finset (E (n+b) n)) :
    let Hb := HbR G (mkG G g) τ.fixed τ.row τ.col
    let Is := unhit G (mkG G g) τ.fixed
    let Jt := CtR G (mkG G g) τ.fixed τ.row τ.col
    let θ := (m:ℝ)/(2^51*t)
    let Lt := fun s => relab τ.row τ.col (lowO G g τ Hb θ s)
    let Ω := goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 t)
    let indices := (id : Finset (E (m+b) m) → Finset (E (m+b) m))
    let F := c.family r (netBaseD G g τ Hb) i
    x.1 ∈ Ω → ∃ fs : List (ClassFrame indices θ t), ClassFrame.Ordered fs ∧
      (centersAux (supWit ks k D F (c.query t) (c.policy k) x).log).reverse.map
        x.1.vertex = ClassFrame.collect fs ∧
      ClassFrame.Source.Aligned c.read (F x.1)
        (ClassFrame.Source.events x.1 (supWit ks k D F (c.query t) (c.policy k) x).log) fs := by
  intro Hb Is Jt θ Lt Ω indices F hρ
  exact ClassFrame.Source.trace_supWit (fun _ => c.read) ks k D F (c.query t) (c.policy k) x
    (sweep_query_exact G g τ c hdata (hnm := hnm) hn r t 𝒰 i x.1 hρ)

include hdata hn in
theorem sweep_source_index (ρ : Restriction (m+b) m (n+b) n) (k : ℕ)
    (J : Term (n+b) n) (M : Finset (E (m+b) m)) :
    let Hb := HbR G (mkG G g) τ.fixed τ.row τ.col
    let Is := unhit G (mkG G g) τ.fixed
    let Jt := CtR G (mkG G g) τ.fixed τ.row τ.col
    let Lb := netBaseD G g τ Hb
    (c.family r Lb i ρ)[k]? = some J → c.read J = M →
      ∃ X, (c.originals r Lb i ρ)[k]? = some X ∧ Term.pull ρ X = J ∧
        X.C = M ∧ (M = ∅ ∨ ∃ s ∈ Is, M = Jt s) := by
  intro Hb Is Jt Lb hJ hM
  change ((c.originals r Lb i ρ).map (Term.pull ρ))[k]? = some J at hJ
  rw [List.getElem?_map] at hJ
  cases hX : (c.originals r Lb i ρ)[k]? with
  | none => simp [hX] at hJ
  | some X =>
    rw [hX,Option.map_some,Option.some.injEq] at hJ
    obtain ⟨hm,hx⟩ := sweep_original G g τ c hdata hn r i ρ X (List.mem_of_getElem? hX)
    rw [hJ,hM] at hm
    exact ⟨X,rfl,hJ,hm.symm,hm.symm ▸ hx⟩

end TheoremP.Mobius.Stage
