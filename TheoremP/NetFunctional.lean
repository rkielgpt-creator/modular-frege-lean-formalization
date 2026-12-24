module

public import TheoremP.NetRealize

@[expose] public section
/-! Direct functional PHP endpoint with no interpretation hypothesis. -/
noncomputable section
namespace TheoremP.Mobius.NetData
open Finset Classical ModFrege Graded Matching Common Light
variable {p d n b r t η Δ L k : ℕ} {P Q ι : Type}
  [Fact p.Prime] [Fintype ι] [LinearOrder ι] [Fintype P] [Fintype Q]
set_option exponentiation.threshold 512

/-- One complete copy supplies labels for every edge, including after restriction. -/
theorem functional_tiles (G : Net p (P × Q) ι d)
    (hk : 1 ≤ k) (hq : k*(2*outer t n) ≤ Fintype.card Q)
    (hl : 2*outer t n+b ≤ Fintype.card P)
    (hp : Fintype.card P ≤ Fintype.card Q + k*b)
    (hd : 2 ≤ d) (ht : t = 6*(r+1)) (hL : L = 2^30*(p-1))
    (hη : η = L*(rate p t)^(d-2)) (hΔ : Δ = L*(rate p t)^(d-1))
    (hs : Fintype.card ι ≤ 2^r)
    (e : ℕ) (hB : 65536*(16*Δ) ≤ p^e)
    (hlog : 65536*(η:ℝ)*Real.log (2*((p^e : ℕ) : ℝ)) ≤ ((p^e : ℕ) : ℝ))
    (hS : 65536*(η:ℝ)*Real.log (2*(((2^r:ℕ):ℝ)+1)) ≤ ((p^e : ℕ) : ℝ))
    (hb : b = p^e) (hn : n = 2*(16384*b*η^2)^2) (hlarge : 2^260*t^2 ≤ n)
    {F : CNF (P × Q)} (hF : F ⊆ FPHPT P Q) : ¬ Refutation G F := by
  obtain ⟨g,realize⟩ := realize_tiles p n b t Δ hk hq hl hp
  exact functional_net G g realize hd ht hL hη hΔ hs e hB hlog hS hb hn hlarge hF

end TheoremP.Mobius.NetData
