module

public import TheoremP.D9MaskQuery
public import TheoremP.D9ClassTrace

@[expose] public section

/-!
# Class trace for a tagged support witness

The single source map is the mask reader. The chronological list comes
from the same witness used by the word and the saturation sweep. The
source theorem is stated pointwise on reached terms, so it does not
impose a class length bound on an arbitrary off-family mask.

HELD H10. Proof research.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching TheoremP.Light Deferred ModFrege TheoremP.Mobius.NetData

open TheoremP.D9Classes in
private theorem query_congr {S T V : Type} [Fintype V]
    (free : S → V → Prop) (cls cls' : T → V → Option ℕ)
    (pop pop' : T → ℕ → ℝ) (c C t : ℝ) (st : S) (J : T)
    (hc : cls J = cls' J) (hp : pop J = pop' J) :
    classQuery free cls pop c C t st J = classQuery free cls' pop' c C t st J := by
  unfold classQuery
  apply congrArg Finset.toList
  apply Finset.filter_congr
  intro w _
  simp only [TheoremP.D9Classes.Selected, freeCount, hc, hp]

private theorem classQueryMS_apply {m n b : ℕ} {α : Type}
    (Jt : α → Finset (E (m+b) m)) (src : Term (n+b) n → α) (θ : ℝ) (t : ℕ)
    (ρ : Restriction (m+b) m (n+b) n) (st : State (n+b) n) (J : Term (n+b) n) :
    classQueryMS Jt (fun _ _ => src J) θ t ρ st J =
    classQueryMS Jt (fun _ => src) θ t ρ st J := by
  unfold classQueryMS
  exact query_congr _ _ _ _ _ _ _ _ _ _ rfl rfl

variable {m n b p d a : ℕ} {ι σ : Type} [Fintype ι] [LinearOrder ι]
    (G : Net p σ ι d) (g : σ → Bool → NetData.Mark (a+b) a)
    (τ : Restriction (a+b) a (m+b) m)
    (c : MaskCode m n b)
    (hdata : SweepData c (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col))
      (fun j => relab τ.row τ.col (lightO G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col) j)))
    {hnm : n ≤ m} (hn : 0 < n) (r t : ℕ) (𝒰 : Finset (Finset (E (m+b) m)))
    (i : ι × Fin (5 * 2^r + 2))

include hdata hn in
theorem sweep_query_exact (ρ : Restriction (m+b) m (n+b) n) :
    let Hb := HbR G (mkG G g) τ.fixed τ.row τ.col
    let Is := unhit G (mkG G g) τ.fixed
    let Jt := CtR G (mkG G g) τ.fixed τ.row τ.col
    let θ := (m:ℝ)/(2^51*t)
    let Lt := fun s => relab τ.row τ.col (lowO G g τ Hb θ s)
    let Ω := goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 t)
    let indices := (id : Finset (E (m+b) m) → Finset (E (m+b) m))
    ρ ∈ Ω → ∀ st J, J ∈ c.family r (netBaseD G g τ Hb) i ρ →
      c.query t ρ st J = classQueryMS indices (fun _ => c.read) θ t ρ st J ∧
      (c.query t ρ st J).length ≤ 100*t := by
  intro Hb Is Jt θ Lt Ω indices hρ st J hJ
  obtain ⟨X,hX,rfl⟩ := List.mem_map.mp hJ
  obtain ⟨he,hs⟩ := sweep_original G g τ c hdata hn r i ρ X hX
  refine ⟨?_,c.query_length _ _ _ _⟩
  have hsrc : c.read (Term.pull ρ X) = ∅ ∨ ∃ s ∈ Is, c.read (Term.pull ρ X) = Jt s := by
    rw [he]; exact hs
  have he' := c.query_original hρ st (Term.pull ρ X) (c.read (Term.pull ρ X)) rfl hsrc
  exact he'.trans (classQueryMS_apply indices c.read θ t ρ st _)

include hdata hn in
theorem sweep_mask_trace (ks k D : ℕ)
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
        x.1.vertex = ClassFrame.collect fs := by
  intro Hb Is Jt θ Lt Ω indices F hρ
  exact ClassFrame.trace_supWit (fun _ => c.read) ks k D F (c.query t) (c.policy k) x
    (sweep_query_exact G g τ c hdata (hnm := hnm) hn r t 𝒰 i x.1 hρ)

end TheoremP.Mobius.Stage
