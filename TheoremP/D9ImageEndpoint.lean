module

public import TheoremP.D9SupportImage
public import TheoremP.D9OnlyInj

@[expose] public section

/-!
# Image recovery on a single word fiber suffices

The encoding supplies its own augmented matching. Two valid outputs that
agree must determine the same set of full-board support edges. The reader
need not recover the order of residual answers. The new premise is
stated solely on the support families used in the counting theorem.

Private H10.
-/

noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Deferred Switch.DNF

set_option maxHeartbeats 4000000

variable {m n b : ℕ}
local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "Ed" => E (n+b) n

/-- Image equality is the only collision property requested here. -/
def MaskCode.ReadsImage {γ : Type} (c : MaskCode m n b)
    (r k Δ : ℕ) (Lb : γ → List (Term (m+b) m)) (Ω : Finset Rs) : Prop :=
  let F := c.family r Lb
  let sat := c.policy k
  let query := c.query (6*(r+1))
  ∃ bit : γ × Fin (5 * 2^r + 2) → Rs → Finset Ed → Ed → Bool,
  ∃ Wp : γ × Fin (5 * 2^r + 2) → ∀ j, WordParamsX Rs (n+b) n j (2*n)
      (n/4096) (21 * 2^141 * (6*(r+1))),
    ∀ i j,
      let S := witnessSide (2*k) k (16*Δ) (F i) query sat (bit i)
        (commitTagF (2*k) k (16*Δ) F query sat i)
      let Z := Ω.sigma fun ρ => (supportFamily n b (2*k) k (16*Δ)
        (F i ρ) (query ρ) (sat ρ)).filter fun T => T.card = j
      let D := EncData.ofRestriction (witnessCenters (2*k) k (16*Δ) (F i) query sat)
        (mkWordX S (Wp i j))
      ∀ y ∈ Inputs S ↑Z, ∀ z ∈ Inputs S ↑Z, enc D S y = enc D S z →
        y.1.2.map y.1.1.edge = z.1.2.map z.1.1.edge

theorem MaskCode.separates_of_image {γ : Type} [Fintype γ] {c : MaskCode m n b}
    {r k Δ : ℕ} {Lb : γ → List (Term (m+b) m)}
    {hn : n ≤ m} {Bad : Finset (Fin (m+b)) × Finset (Fin m) → Prop}
    (h : c.ReadsImage r k Δ Lb (goodΩ hn Bad)) :
    c.Separates r k Δ Lb (goodΩ hn Bad) := by
  obtain ⟨bit,Wp,h⟩ := h
  refine ⟨bit, Wp, ?_⟩
  intro _ i _ j
  let F := c.family r Lb
  let sat := c.policy k
  let query := c.query (6*(r+1))
  let tag := commitTagF (2*k) k (16*Δ) F query sat i
  let S := witnessSide (2*k) k (16*Δ) (F i) query sat (bit i) tag
  let Z := (goodΩ hn Bad).sigma fun ρ => (supportFamily n b (2*k) k (16*Δ)
    (F i ρ) (query ρ) (sat ρ)).filter fun T => T.card = j
  let Dt := EncData.ofRestriction (witnessCenters (2*k) k (16*Δ) (F i) query sat)
    (mkWordX S (Wp i j))
  change Set.InjOn (enc Dt S) ↑(Z.sigma fun x => S.fictSet x.1 x.2)
  rw [inputs_eq]
  exact hinj_image_supWit (hn := hn) (Bad := Bad) (2*k) k (16*Δ) (F i)
    query sat (bit i) tag (mkWordX S (Wp i j))
    (commitTagF_ne_zero _ _ _ _ _ _ i) ↑Z
    (fun x hx => (mem_sigma.mp hx).1)
    (fun x hx => (mem_filter.mp (mem_sigma.mp hx).2).1) (h i j)


open Finset Classical Matching Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF
  TheoremP.Graded.D9Assembly TheoremP.Mobius.NetData TheoremP.Graded.LocalGate MvPolynomial
  TheoremP.Light TheoremP.Light.Classes

set_option maxHeartbeats 8000000
set_option exponentiation.threshold 512

def ImageReady (r p d K : ℕ) (hK : 2^162 ≤ K) : Prop :=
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
        code.ReadsImage r (d9k r) (d9Δ r p d) (netBaseD G g τ Hb) Ω

variable {r p d K N : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem injection_of_image {hK : 2^162 ≤ K} (dc : ImageReady r p d K hK) :
    InjectionReady r p d K hK := by
  intro P Q ι _ _ _ _ G hs g τ Hb L L₀ Ω c hc hJ
  exact MaskCode.separates_of_image (dc G hs g τ c hc hJ)

/-- Conditional endpoint on ordinary PHP in the actual script syntax. -/
theorem d9_php_of_image (hd : 2 ≤ d) (hK : 2^162 ≤ K) (hK' : K ≤ 2^230)
    {l : ModTree.Script p (Var N)} (ref : ModTree.Refutes (PHP N) l)
    (limit : ModTree.depth l ≤ d)
    (dc : ImageReady (Nat.clog 2 (ModTree.size l)) p d K hK) :
    ((N:ℝ) / (A9 p d K : ℝ))^(((6*d-9 : ℕ) : ℝ)⁻¹) / 6 - 2 <
      Real.logb 2 (ModTree.size l) :=
  d9_php_of_injection hd hK hK' ref limit (injection_of_image (hK := hK) dc)

end TheoremP.Mobius.Stage
