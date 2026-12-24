module

public import TheoremP.D9CommitTag
public import TheoremP.D9MaskQuery
public import TheoremP.D9DelayedWords

@[expose] public section

/-!
# Word membership for the common sweep and tagged class policy

At each good restriction the class-query part of the `hwords` estimate
is discharged. The input `hJ` comes from `d9_phpSD`. The remaining input
for this count is the saturation-degree guarantee along the witness log.
This result applies to membership in the word set and does not imply
injectivity of the encoding.

HELD H10. Proof research.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF
  TheoremP.Graded.D9Assembly TheoremP.Mobius.NetData TheoremP.Graded.LocalGate MvPolynomial
  TheoremP.Light

/-- The query has the required global length, and a saturation loss of
`n/16` suffices on the good event for membership of every extended word. -/
theorem sweep_query_words {p d a M n b : ℕ} {σ ι : Type} [Fintype ι] [LinearOrder ι]
    (G : Net p σ ι d) (g : σ → Bool → NetData.Mark (a+b) a)
    (τ : Restriction (a+b) a (M+b) M)
    (hnm : n ≤ M) (r t : ℕ) (hn : 4096 ≤ n) (hb : b ≤ n)
    (ht : 0 < t) (𝒰 : Finset (Finset (E (M+b) M)))
    (hJ : ∀ s ∈ unhit G (mkG G g) τ.fixed,
      (JtR G τ.row τ.col (mkG G g) s ∩ univ ×ˢ univ).card ≤ 4096*t*M)
    (k ks D : ℕ) (c : MaskCode M n b)
    (hdata : SweepData c (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col))
      (fun j => relab τ.row τ.col (lightO G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col) j)))
    (N₂ L Qw : ℕ)
    (bit : ι × Fin (5 * 2^r + 2) → Restriction (M+b) M (n+b) n → Finset (E (n+b) n) →
      E (n+b) n → Bool)
    (Wp : ι × Fin (5 * 2^r + 2) → ∀ j,
      WordParamsX (Restriction (M+b) M (n+b) n) (n+b) n j N₂ L Qw) :
    let Hb := HbR G (mkG G g) τ.fixed τ.row τ.col
    let Is := unhit G (mkG G g) τ.fixed
    let Jt := CtR G (mkG G g) τ.fixed τ.row τ.col
    let Lt := fun s => relab τ.row τ.col (lowO G g τ Hb ((M:ℝ)/(2^51*t)) s)
    let Ω := goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 t)
    let query := c.query t
    let sat := c.policy k
    let F := c.family r (netBaseD G g τ Hb)
    (∀ ρ st J, (query ρ st J).length ≤ 2 * (2^20 * t)) ∧
    ((∀ i, ∀ ρ ∈ Ω, ∀ T, T ∈ supportFamily n b ks k D
        (F i ρ) (query ρ) (sat ρ) →
      ∀ pre w e suf, pre ++ .sat w e :: suf = (supWit ks k D
        (F i) query sat ⟨ρ, T⟩).log.reverse →
      n/16 ≤ satDeg (F i ρ) pre w) →
    ∀ i ∈ (univ : Finset (ι × Fin (5 * 2^r + 2))), ∀ j, ∀ y ∈
      (Ω.sigma fun ρ => (supportFamily n b ks k D (F i ρ)
          (query ρ) (sat ρ)).filter fun T => T.card = j).sigma
        (fun x => transcripts CState.opts CState.next
          (s₀U (F i)
            (supWit ks k D (F i) query sat) x).slots.length
          (s₀U (F i)
            (supWit ks k D (F i) query sat) x)),
      mkWordX (TreeSide.ofLog (fun ρ _ => F i ρ)
          (fun ρ T => (supWit ks k D (F i) query sat
            ⟨ρ, T⟩).log)
          (fun ρ T => (supWit ks k D (F i) query sat
            ⟨ρ, T⟩).used₀) (bit i)
          (commitTagF ks k D F query sat i))
        (Wp i j) y ∈ wordsX j N₂ L Qw) := by
  intro Hb Is Jt Lt Ω query sat F
  refine ⟨fun ρ st J => (c.query_length t ρ st J).trans (by omega), ?_⟩
  intro hdeg
  refine hwords_of_delayedΩ univ Ω k ks D F query sat N₂ L Qw bit _ Wp
    (fun i ρ T e h => commitTagF_two ks k D F query sat i ρ T e h) (n/16) (n/4096) (by omega) (by omega) ?_ ?_
  · intro i ρ hρ T hT pre s suf hl hs
    cases s with
    | sat w e =>
      have hat := sat_at_witness ks k D F query sat i ρ T hT pre w e suf hl
      have := phi_sat (F i ρ) pre w e hat
      have := hdeg i ρ hρ T hT pre w e suf hl
      omega
    | _ => simp [isSatStep] at hs
  · intro i ρ hρ T _
    have hc := sweep_remainder G g τ c hdata (hnm := hnm) r t (by omega) hb ht 𝒰 hJ i ρ hρ
    exact delayedCap_supWit ks k D (F i) query sat ⟨ρ,T⟩ hc

end TheoremP.Mobius.Stage
