module

public import TheoremP.NetLow

@[expose] public section
/-! Conditional endpoint for a genuine functional pigeonhole net. -/
noncomputable section
namespace TheoremP.Mobius.NetData
open Finset Classical ModFrege Graded Graded.LocalGate Matching RankApprox Common Light
variable {p d n b r t η Δ L : ℕ} {P Q ι : Type}
  [Fact p.Prime] [Fintype ι] [LinearOrder ι] [Fintype Q]
set_option exponentiation.threshold 512

/-- The original alphabet is kept. This condition concerns only the encoding
of its variables and the row laws, independently of the gate structure. -/
def Realizes (p n b t Δ : ℕ) [Fact p.Prime]
    (g : P × Q → Bool → Mark (2*outer t n+b) (2*outer t n)) :=
  ∀ (K : ℕ), K+16*Δ ≤ n →
    ∀ (τ : Last (2*outer t n) (inner t n) b) (ρ : Last (inner t n) n b),
    ∃ (S : System p (P × Q) (Space p n b)) (x : E (n+b) n → P × Q),
      EdgeMap S x ∧ (∀ s, S.A s = A (ZMod p) (K+s)) ∧
      (∀ s, S.R s = R (ZMod p) (K+s)) ∧ Atoms g τ ρ S x ∧ RowLaws S

/-- Common.from_initial selects one pair of restrictions before instantiating
the interpretation. No tail, gate-level or Low hypothesis. -/
theorem functional_net (G : Net p (P × Q) ι d)
    (g : P × Q → Bool → Mark (2*outer t n+b) (2*outer t n))
    (realize : Realizes p n b t Δ g)
    (hd : 2 ≤ d) (ht : t = 6*(r+1)) (hL : L = 2^30*(p-1))
    (hη : η = L*(rate p t)^(d-2)) (hΔ : Δ = L*(rate p t)^(d-1))
    (hs : Fintype.card ι ≤ 2^r)
    (e : ℕ) (hB : 65536*(16*Δ) ≤ p^e)
    (hlog : 65536*(η:ℝ)*Real.log (2*((p^e : ℕ) : ℝ)) ≤ ((p^e : ℕ) : ℝ))
    (hS : 65536*(η:ℝ)*Real.log (2*(((2^r:ℕ):ℝ)+1)) ≤ ((p^e : ℕ) : ℝ))
    (hb : b = p^e) (hn : n = 2*(16384*b*η^2)^2) (hlarge : 2^260*t^2 ≤ n)
    {F : CNF (P × Q)} (hF : F ⊆ FPHPT P Q) :
    ¬ Refutation G F := by
  have hp := primePred p
  have ht1 : 1 ≤ t := by omega
  have hR := positive ht1 p
  have ha : p-1 ≤ η := by
    rw [hη]
    exact le_trans (by omega : p-1 ≤ L) (Nat.le_mul_of_pos_right _ (pow_pos hR _))
  have hD : η ≤ Δ := by
    rw [hη,hΔ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hR (by omega))
  have hstep : L * rate p t ≤ Δ := by
    rw [hΔ]
    exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
  have hmu : mu p (2^20*t) = 2^20 * rate p t := by unfold mu rate; ring
  have hx : L * rate p t = 2^30 * (rate p t*(p-1)) := by rw [hL]; ring
  have hz := Nat.le_mul_of_pos_right (rate p t) hp
  have hroom : t*(p-1)*(p-1)+(p-1)+η ≤ 16*Δ := by
    change rate p t*(p-1)+(p-1)+η ≤ 16*Δ
    omega
  obtain ⟨K,h,κ,τ,ρ,H,f,hK,hκ,_,sel,shared⟩ := from_initial p e (16*Δ) η
    (by omega) (by omega) hB hlog hS hb hn ht hlarge (by omega)
    (initial G g) (forbid G g) hs (odd G) (base G)
  obtain ⟨S,x,edge,hA,hRel,atom,row⟩ := realize K hK τ ρ
  obtain ⟨hc,W,Y,T,win,sh⟩ := shared S x edge hA hRel
  have hm : (p-1)*mu p (2^20*t) ≤ L * rate p t := by
    rw [hmu,hx,mul_left_comm,mul_comm (p-1) (rate p t)]
    omega
  obtain ⟨B,low⟩ := make_low (M:=L * rate p t) (Δ:=Δ) (G:=G)
    atom (H:=H) sel sh hc win hs ht ha hroom (by omega) (by omega) (by omega) hm
  exact depth_two_suffices G hd (by omega) ht hη hΔ hs hc win hκ sh.cost B low
    (fun C h => row.input C (hF h))

end TheoremP.Mobius.NetData
