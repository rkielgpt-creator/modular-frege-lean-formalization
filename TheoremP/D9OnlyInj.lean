module

public import TheoremP.D9MaskPHP
public import TheoremP.D9SweepWords
public import TheoremP.D9Script

@[expose] public section

/-!
# The written D9 bound from injectivity alone

The word bound holds on the same event used for the slot estimates.
The remaining input, InjectionReady, is a combinatorial existence
statement for the extra fields in the augmented encoding. It does not
mention refutations, lower bounds or gate simulation. No construction
of those fields for injectivity is assumed outside the theorem types.

Private H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF
  TheoremP.Graded.D9Assembly TheoremP.Mobius.NetData TheoremP.Graded.LocalGate MvPolynomial
  TheoremP.Light TheoremP.Light.Classes

set_option maxHeartbeats 8000000
set_option exponentiation.threshold 512

variable {m n b : ℕ}

/-- With the policies already chosen, the remaining fields must distinguish
the restriction, support and transcript together, at each fixed index and size. -/
def MaskCode.Separates {γ : Type} [Fintype γ] (code : MaskCode m n b)
    (r k Δ : ℕ) (Lb : γ → List (Term (m+b) m))
    (Ω : Finset (Restriction (m+b) m (n+b) n)) : Prop :=
  let F := code.family r Lb
  let sat := code.policy k
  let query := code.query (6*(r+1))
  ∃ bit : γ × Fin (5 * 2^r + 2) → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool,
  ∃ Wp : γ × Fin (5 * 2^r + 2) → ∀ j, WordParamsX (Restriction (m+b) m (n+b) n) (n+b) n j (2*n)
      (n/4096) (21 * 2^141 * (6*(r+1))),
  let tagRest := commitTagF (2*k) k (16*Δ) F query sat;
    (∀ i ∈ (univ : Finset (γ × Fin (5 * 2^r + 2))), ∀ j, Set.InjOn
      (fun y => enc (EncData.ofRestriction
          (fun ρ T => centersAux (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).log.reverse)
          (mkWordX (TreeSide.ofLog (fun ρ _ => F i ρ)
            (fun ρ T => (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).used₀) (bit i) (tagRest i))
            (Wp i j)))
        (TreeSide.ofLog (fun ρ _ => F i ρ)
            (fun ρ T => (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).used₀) (bit i) (tagRest i)) y)
      ↑((Ω.sigma fun ρ => (supportFamily n b (2*k) k (16*Δ) (F i ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        fun x => transcripts CState.opts CState.next
          (s₀U (F i) (supWit (2*k) k (16*Δ) (F i) query sat) x).slots.length
          (s₀U (F i) (supWit (2*k) k (16*Δ) (F i) query sat) x)))

/-- The decoder is required only on the small unhit terms supplied by
the first matching. The whole family is chosen before the second one. -/
def InjectionReady (r p d K : ℕ) (hK : 2^162 ≤ K) : Prop :=
  ∀ {P Q ι : Type} [Fintype P] [Fintype Q] [Fintype ι] [LinearOrder ι]
    (G : Net p (P × Q) ι d), Fintype.card ι ≤ 2^r →
    ∀ (g : P × Q → Bool → NetData.Mark (2*d9m r p d K+d9b r p d) (2*d9m r p d K))
      (τ : Restriction (2*d9m r p d K+d9b r p d) (2*d9m r p d K)
        (d9m r p d K+d9b r p d) (d9m r p d K)),
      let Hb := HbR G (mkG G g) τ.fixed τ.row τ.col
      let L := fun i => TheoremP.Light.relab τ.row τ.col (lightO G g τ Hb i)
      let L₀ := fun i => TheoremP.Light.relab τ.row τ.col
        (lowO G g τ Hb ((d9m r p d K : ℝ)/(2^51*(6*(r+1) : ℕ))) i)
      let Ω := goodΩ (d9_nm r p d K hK) (SBad (n := d9n r p d)
        (unhit G (mkG G g) τ.fixed) (CtR G (mkG G g) τ.fixed τ.row τ.col) L₀
        (TheoremP.Light.padU L (d9k r)) (6*(r+1)))
      ∀ code : MaskCode (d9m r p d K) (d9n r p d) (d9b r p d),
        SweepData code (netBaseD G g τ Hb) L →
        (∀ i ∈ unhit G (mkG G g) τ.fixed,
          (JtR G τ.row τ.col (mkG G g) i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*(d9m r p d K)) →
        code.Separates r (d9k r) (d9Δ r p d) (netBaseD G g τ Hb) Ω

variable {r p d K N B : ℕ} [Fact p.Prime]

theorem tileBarrier_of_injection (hd : 2 ≤ d) (hK : 2^162 ≤ K) (hK' : K ≤ 2^230)
    (dc : InjectionReady r p d K hK) : TileBarrier r p d K := by
  intro P Q ι _ _ _ _ G hs kt hkt hq hl hp
  obtain ⟨g, τ, c, hdata, hJ, h⟩ := d9_phpMask r p K d hd hK hK' G hs hkt hq hl hp
  refine h ?_ (fun _ hm => hm)
  obtain ⟨bit, Wp, hinj⟩ := dc G hs g τ c hdata hJ
  have hp₂ := (Fact.out : p.Prime).two_le
  have hkn := d9_3k_le_3n64 r p d hp₂ hd
  have hbn := d9b_lt_d9n r p d hp₂
  have hk : 1 ≤ d9k r := by unfold d9k; omega
  have hn : 4096 ≤ d9n r p d := by unfold d9k at hkn; omega
  let L := fun i => relab τ.row τ.col (lightO G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col) i)
  obtain ⟨hql, hw⟩ := sweep_query_words G g τ (d9_nm r p d K hK) r (6*(r+1)) hn
    (by omega) (by omega) (padU L (d9k r)) hJ (d9k r) (2*d9k r) (16*d9Δ r p d)
    c hdata _ _ _ bit Wp
  refine ⟨c.query (6*(r+1)), hql, bit, Wp, hw ?_, hinj⟩
  intro i ρ hρ T _
  exact MaskCode.sat_degree hdata r _ _ _ le_rfl hk hkn _ hql i ρ hρ T

/-- From the outstanding combinatorics to the two-power surplus bound. -/
theorem d9_surplus_of_injection (hd : 2 ≤ d) (hK : 2^162 ≤ K) (hK' : K ≤ 2^230)
    {F : CNF (Fin (N+B) × Fin N)} (hF : F ⊆ FPHPT (Fin (N+B)) (Fin N))
    {l : ModTree.Script p (Fin (N+B) × Fin N)}
    (ref : ModTree.Refutes F l) (limit : ModTree.depth l ≤ d)
    (dc : InjectionReady (Nat.clog 2 (ModTree.size l)) p d K hK) :
    let t := 6*(Nat.clog 2 (ModTree.size l)+1)
    N < A9 p d K * t^(6*d-9) + (B-1) * (U9 p d K * t^(5*d-8)) :=
  d9_two_term hd hF ref limit (tileBarrier_of_injection hd hK hK' dc)

/-- Conditional endpoint on functional PHP and all subfamilies. -/
theorem d9_fphp_of_injection (hd : 2 ≤ d) (hK : 2^162 ≤ K) (hK' : K ≤ 2^230)
    {F : CNF (Var N)} (hF : F ⊆ FPHP N)
    {l : ModTree.Script p (Var N)} (ref : ModTree.Refutes F l)
    (limit : ModTree.depth l ≤ d)
    (dc : InjectionReady (Nat.clog 2 (ModTree.size l)) p d K hK) :
    ((N:ℝ) / (A9 p d K : ℝ))^(((6*d-9 : ℕ) : ℝ)⁻¹) / 6 - 2 <
      Real.logb 2 (ModTree.size l) :=
  d9_limit hd (lt_of_lt_of_le (by positivity) hK) hF ref limit
    (tileBarrier_of_injection hd hK hK' dc)

/-- Conditional endpoint on ordinary PHP in the actual script syntax. -/
theorem d9_php_of_injection (hd : 2 ≤ d) (hK : 2^162 ≤ K) (hK' : K ≤ 2^230)
    {l : ModTree.Script p (Var N)} (ref : ModTree.Refutes (PHP N) l)
    (limit : ModTree.depth l ≤ d)
    (dc : InjectionReady (Nat.clog 2 (ModTree.size l)) p d K hK) :
    ((N:ℝ) / (A9 p d K : ℝ))^(((6*d-9 : ℕ) : ℝ)⁻¹) / 6 - 2 <
      Real.logb 2 (ModTree.size l) :=
  d9_fphp_of_injection hd hK hK' (PHP_subset_FPHP N) ref limit dc

end TheoremP.Mobius.Stage
