module

public import TheoremP.GradedData
public import TheoremP.GradedMod
public import TheoremP.GradedWitness
public import TheoremP.GradedBit
public import TheoremP.GradedScale
public import TheoremP.GradedInversion

@[expose] public section

noncomputable section
namespace TheoremP.Graded
open ModFrege RankApprox Matching BitPHP

variable {p d r N B m : ℕ} [Fact p.Prime]

def tightCost (p d r : ℕ) := 2^89*(d+1)^2*p^2*(rate p (6*(r+1)))^(6*d-4)
def unitCost (p d r : ℕ) := 2^59*(d+1)*p*(rate p (6*(r+1)))^(5*d-4)
def threshold (p d r : ℕ) := 2^30*(d+1)*budget p (6*(r+1)) d

theorem script_lower {κ H : ℕ} {σ V : Type} [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] {E : System p σ V} {F : CNF σ}
    (hd : 1 ≤ d)
    (hc : Control E (16*budget p (6*(r+1)) d) (budget p (6*(r+1)) (d-1)) H κ)
    (hκ : 100000*(2^r+1)^6*κ ≤ H)
    (input : E.Input F) (l : ModTree.Script p σ) (hdepth : ModTree.depth l ≤ d)
    (href : ModTree.Refutes F l) : 2^r < ModTree.size l := by
  obtain ⟨G,ref,card⟩ := href.compile hdepth
  by_contra! bad
  obtain ⟨M,v,hw⟩ := witness_of_small G hd r (card.trans bad) hc hκ
  exact hw.sound input ref

theorem cert (p d r : ℕ) [Fact p.Prime] (hd : 1 ≤ d) :
    ∃ b n K : ℕ, 1 ≤ b ∧ n ≤ tightCost p d r ∧ n ≤ b * unitCost p d r ∧
      (∀ j : ℕ, threshold p d r ≤ p^j → b ∣ p^j) ∧
      ∀ {σ : Type} {F : CNF σ},
        (∃ E : System p σ (Alg (ZMod p) (n+b) n), (∀ s, E.A s = A (ZMod p) (K+s)) ∧
           (∀ s, E.R s = R (ZMod p) (K+s)) ∧ E.Input F) →
        ∀ l : ModTree.Script p σ, ModTree.depth l ≤ d → ModTree.Refutes F l →
          2^r < ModTree.size l := by
  let η := budget p (6*(r+1)) (d-1)
  let Δ := budget p (6*(r+1)) d
  let R₀ := rate p (6*(r+1))
  obtain ⟨a,_,hb,hl,hs,hup,hn,hmin⟩ := graded_scale p d r hd
  let b := p^a
  let n := 2*(16384*b*η^2)^2
  obtain ⟨K,H,κ,hκ,hc⟩ := graded_data p a (16*Δ) η (2^r) (budget_one (by omega) p _)
    (Nat.mul_le_mul_left _ (budget_mono (by omega) p (Nat.sub_le _ _))) hb hl hs
  refine ⟨b,n,K,pow_pos (Fact.out : p.Prime).pos a,hn,?_,
    fun j hj => pow_dvd_pow p (hmin j hj),?_⟩
  · calc
      n = b * (2^29*b*η^4) := by unfold n; ring
      _ ≤ b * (2^29*(2^30*(d+1)*p*R₀^d)*(R₀^(d-1))^4) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hup))
      _ = b * unitCost p d r := by
        unfold unitCost R₀
        rw [show 5*d-4=d+(d-1)*4 by omega,pow_add,pow_mul]
        ring
  · rintro σ F ⟨E,hA,hR,hi⟩
    exact script_lower hd (hc E hA hR) hκ hi

theorem unary (hd : 1 ≤ d) (hN : tightCost p d r ≤ N)
    {F : CNF (Var N)} (hF : F ⊆ FPHP N)
    (l : ModTree.Script p (Var N)) (hdep : ModTree.depth l ≤ d)
    (href : ModTree.Refutes F l) : 2^r < ModTree.size l := by
  obtain ⟨b,n,K,hb,hn,_,_,hl⟩ := cert p d r hd
  have he : FPHP N = FPHPT (Fin (N+1)) (Fin N) := by
    unfold FPHP PHP FPHPT pigeonClauses holeClauses functionalClauses pigeonVars negPair negPairT
    congr!
  exact hl (board_fphp p n b K 1 N 1 (by omega) (by omega) (hF.trans he.subset)) l hdep href

theorem binary (hd : 1 ≤ d) (hN : tightCost p d r ≤ 2^m)
    (l : ModTree.Script p (BVar m)) (hdep : ModTree.depth l ≤ d)
    (href : ModTree.Refutes (bitPHP m) l) : 2^r < ModTree.size l := by
  obtain ⟨b,n,K,hb,hn,_,_,hl⟩ := cert p d r hd
  exact hl (board_bit p n b K 1 m (by omega) (by omega)) l hdep href

theorem surplus (hd : 1 ≤ d) (hN : tightCost p d r + B*unitCost p d r ≤ N)
    {F : CNF (Fin (N+B) × Fin N)} (hF : F ⊆ FPHPT (Fin (N+B)) (Fin N))
    (l : ModTree.Script p (Fin (N+B) × Fin N)) (hdep : ModTree.depth l ≤ d)
    (href : ModTree.Refutes F l) : 2^r < ModTree.size l := by
  obtain ⟨b,n,K,hb,hn,hu,_,hl⟩ := cert p d r hd
  let k := B / b + 1
  have hk : B ≤ k*b := by
    have := Nat.mod_lt B (show 0 < b from hb)
    have := Nat.div_add_mod B b
    unfold k
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (B/b)]
    omega
  have hf : k*n ≤ N := by
    calc
      k*n = n + B/b*n := by unfold k; ring
      _ ≤ tightCost p d r + B/b*(b*unitCost p d r) :=
        Nat.add_le_add hn (Nat.mul_le_mul_left _ hu)
      _ ≤ tightCost p d r + B*unitCost p d r := by
        rw [← Nat.mul_assoc]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.div_mul_le_self B b)) _
      _ ≤ N := hN
  exact hl (board_fphp p n b K k N B hf hk hF) l hdep href

theorem onto (hd : 1 ≤ d) (hN : B*unitCost p d r ≤ N)
    (hq : threshold p d r ≤ p^(padicValNat p B))
    {F : CNF (Fin (N+B) × Fin N)} (hF : F ⊆ ontoFPHP (Fin (N+B)) (Fin N))
    (l : ModTree.Script p (Fin (N+B) × Fin N)) (hdep : ModTree.depth l ≤ d)
    (href : ModTree.Refutes F l) : 2^r < ModTree.size l := by
  obtain ⟨b,n,K,_,_,hu,hmin,hl⟩ := cert p d r hd
  have hdv : b ∣ B := (hmin _ hq).trans (pow_padicValNat_dvd)
  have he := Nat.div_mul_cancel hdv
  have hf : B/b*n ≤ N := by
    refine (Nat.mul_le_mul_left (B/b) hu).trans ?_
    rw [← Nat.mul_assoc, he]
    exact hN
  exact hl (board_onto p n b K (B/b) N B hf he.symm hF) l hdep href

end TheoremP.Graded
