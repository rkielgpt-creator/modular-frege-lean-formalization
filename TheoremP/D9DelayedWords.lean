module

public import TheoremP.D9DelayedTree
public import TheoremP.D9HwordsSD

@[expose] public section

/-!
# A word-count certificate with delayed charging

The two theorems here adapt D9HwordsSD to D9Delayed. Saturation cost is unchanged.
The stage charge uses a cap on free terms only when a later saturation occurs.
All hypotheses are local to the good event Ω. This separates the remaining
class-query and saturation-eligibility obligations from the counting argument.

HELD H10. Proof research.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching TheoremP.Mobius.Deferred

variable {m n b : ℕ}

/-- **`hwords_of_potential` on the good event.** -/
theorem hwords_of_delayedΩ {ι : Type} (I : Finset ι)
    (Ω : Finset (Restriction (m+b) m (n+b) n)) (k ks D : ℕ)
    (F : ι → Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (N₂ L Qw : ℕ)
    (bit : ι → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)
    (tagRest : ι → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Fin 4 × Bool)
    (Wp : ι → ∀ j, WordParamsX (Restriction (m+b) m (n+b) n) (n+b) n j N₂ L Qw)
    (htag : ∀ i ρ T e, (tagRest i ρ T e).1 = 2 →
      e ∈ satEdges (supWit ks k D (F i) query sat ⟨ρ, T⟩).log)
    (δ A : ℕ) (hA0 : 0 < A) (hδA : 256 * A ≤ δ)
    (hD : ∀ i, ∀ ρ ∈ Ω, ∀ T, T ∈ supportFamily n b ks k D (F i ρ) (query ρ) (sat ρ) →
      ∀ pre s suf, pre ++ s :: suf = (supWit ks k D (F i) query sat ⟨ρ, T⟩).log.reverse →
      isSatStep s = true → Φex (F i ρ) (pre ++ [s]) + δ ≤ Φex (F i ρ) pre)
    (hC : ∀ i, ∀ ρ ∈ Ω, ∀ T, T ∈ supportFamily n b ks k D (F i ρ) (query ρ) (sat ρ) →
      DelayedCap (F i ρ) A (supWit ks k D (F i) query sat ⟨ρ, T⟩).log.reverse) :
    ∀ i ∈ I, ∀ j, ∀ y ∈
      (Ω.sigma fun ρ => (supportFamily n b ks k D (F i ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        (fun x => transcripts CState.opts CState.next
          (s₀U (F i) (supWit ks k D (F i) query sat) x).slots.length
          (s₀U (F i) (supWit ks k D (F i) query sat) x)),
      mkWordX (TreeSide.ofLog (fun ρ _ => F i ρ)
          (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).log)
          (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).used₀) (bit i) (tagRest i))
        (Wp i j) y ∈ wordsX j N₂ L Qw := by
  intro i _ j y hy
  obtain ⟨hy1, -⟩ := mem_sigma.mp hy
  obtain ⟨hyΩ, hyT⟩ := mem_sigma.mp hy1
  obtain ⟨hyF, hcard⟩ := mem_filter.mp hyT
  have hst := supWit_treeStars ks k D (F i) query sat y.1 hyF
  have hj : ((TreeSide.ofLog (fun ρ _ => F i ρ)
        (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).log)
        (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ, T⟩).used₀) (bit i)
        (tagRest i)).order y.1.1 y.1.2).length = j := by
    rw [← hcard]
    exact orderOf_length _ _ hst
  refine mkWordX_mem_wordsX _ _ _ _ _ (Wp i j) y hst hj (htag i y.1.1 y.1.2) ?_
  have hsat := sat_le_stage_delayed (F i y.1.1) δ A _ hA0 hδA
    (hD i y.1.1 hyΩ y.1.2 hyF) (hC i y.1.1 hyΩ y.1.2 hyF)
  rw [List.countP_reverse, List.countP_reverse] at hsat
  have := hstage_witness ks k D F query sat i y.1.1 y.1.2 hyF
  rw [hcard] at this
  omega

open Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF TheoremP.Graded.D9Assembly
  TheoremP.Mobius.NetData TheoremP.Graded.LocalGate MvPolynomial

/-- **`hwords` of `d9_phpSD`, for every `Wp`**, from post-class deletion and saturation degree on
`Ω`. -/
theorem hwords_php_delayed {p d a M : ℕ} {σ ι : Type} [Fintype ι] [LinearOrder ι] (r : ℕ)
    (G : Net p σ ι d) (g : σ → Bool → NetData.Mark (a+b) a) (τ : Restriction (a+b) a (M+b) M)
    (Hb : ι → Finset (Vtx (M+b) M)) (Ω : Finset (Restriction (M+b) M (n+b) n)) (k ks D : ℕ)
    (query : Restriction (M+b) M (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (M+b) M (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (N₂ L Qw : ℕ)
    (bit : ι × Fin (5 * 2^r + 2) → Restriction (M+b) M (n+b) n → Finset (E (n+b) n) →
      E (n+b) n → Bool)
    (Wp : ι × Fin (5 * 2^r + 2) → ∀ j,
      WordParamsX (Restriction (M+b) M (n+b) n) (n+b) n j N₂ L Qw)
    (δ A : ℕ) (hA0 : 0 < A) (hδA : 256 * A ≤ δ)
    (hClass : ∀ i, ∀ ρ ∈ Ω,
      ClassRemainder (stageFamL r (netBaseD G g τ Hb) ρ i) A (query ρ))
    (hdeg : ∀ i, ∀ ρ ∈ Ω, ∀ T, T ∈ supportFamily n b ks k D
        (stageFamL r (netBaseD G g τ Hb) ρ i) (query ρ) (sat ρ) →
      ∀ pre w e suf, pre ++ .sat w e :: suf = (supWit ks k D
        (fun ρ => stageFamL r (netBaseD G g τ Hb) ρ i) query sat ⟨ρ, T⟩).log.reverse →
      δ ≤ satDeg (stageFamL r (netBaseD G g τ Hb) ρ i) pre w) :
    ∀ i ∈ (univ : Finset (ι × Fin (5 * 2^r + 2))), ∀ j, ∀ y ∈
      (Ω.sigma fun ρ => (supportFamily n b ks k D (stageFamL r (netBaseD G g τ Hb) ρ i)
          (query ρ) (sat ρ)).filter fun T => T.card = j).sigma
        (fun x => transcripts CState.opts CState.next
          (s₀U (fun ρ => stageFamL r (netBaseD G g τ Hb) ρ i)
            (supWit ks k D (fun ρ => stageFamL r (netBaseD G g τ Hb) ρ i) query sat) x).slots.length
          (s₀U (fun ρ => stageFamL r (netBaseD G g τ Hb) ρ i)
            (supWit ks k D (fun ρ => stageFamL r (netBaseD G g τ Hb) ρ i) query sat) x)),
      mkWordX (TreeSide.ofLog (fun ρ _ => stageFamL r (netBaseD G g τ Hb) ρ i)
          (fun ρ T => (supWit ks k D (fun ρ => stageFamL r (netBaseD G g τ Hb) ρ i) query sat
            ⟨ρ, T⟩).log)
          (fun ρ T => (supWit ks k D (fun ρ => stageFamL r (netBaseD G g τ Hb) ρ i) query sat
            ⟨ρ, T⟩).used₀) (bit i)
          (tagF ks k D (fun i ρ => stageFamL r (netBaseD G g τ Hb) ρ i) query sat i))
        (Wp i j) y ∈ wordsX j N₂ L Qw := by
  refine hwords_of_delayedΩ univ Ω k ks D (fun i ρ => stageFamL r (netBaseD G g τ Hb) ρ i)
    query sat N₂ L Qw bit _ Wp (fun i ρ T e h => tagSat_two _ e h) δ A hA0 hδA ?_ ?_
  · intro i ρ hρ T hT pre s suf hl hs
    cases s with
    | sat w e =>
      have hat := sat_at_witness ks k D (fun i ρ => stageFamL r (netBaseD G g τ Hb) ρ i) query
        sat i ρ T hT pre w e suf hl
      have := phi_sat (stageFamL r (netBaseD G g τ Hb) ρ i) pre w e hat
      have := hdeg i ρ hρ T hT pre w e suf hl
      omega
    | _ => simp [isSatStep] at hs
  · intro i ρ hρ T _
    exact delayedCap_supWit ks k D (fun ρ => stageFamL r (netBaseD G g τ Hb) ρ i)
      query sat ⟨ρ,T⟩ (hClass i ρ hρ)

end TheoremP.Mobius.Stage
