module

public import TheoremP.NetJoin

@[expose] public section
/-! Construct the entire initial segment of the local gate table. -/
noncomputable section
namespace TheoremP.Mobius.NetData
open Finset Classical ModFrege MvPolynomial Graded Graded.LocalGate Matching RankApprox Common
variable {p d a c m l n b k r M t h κ Δ η D : ℕ} {σ ι : Type} {G : Net p σ ι d}
  [Fact p.Prime] {B : ι → Poly p σ} {S : System p σ (Space p n b)}
  {x : E (n+b) n → σ} {f : ι → Fn p (n+b) n}
  {W Y T : Submodule (ZMod p) (Space p n b)}
  {g : σ → Bool → Mark a c} {τ : Restriction a c m l} {ρ : Restriction m l (n+b) n}
  {H : ι → Finset (Vtx (n+b) n)}

variable [Fintype ι] [LinearOrder ι]

lemma low_charge (v : Values G (first G x k f) B)
    (atom : Atoms g τ ρ S x) (sel : Selected G g τ ρ k H f)
    (sh : Shared S x W T k h f (odd G) (base G))
    (hΔ : 2*mu p k ≤ Δ)
    {i : ι} {s : Finset ι} (e : G.atGate i = .dis s) (hi : G.depth i ≤ 1) :
    Charge S W T t M Δ s B (first G x k f i) := by
  refine ⟨⊤,?_,by rw [gap,inf_top_eq,Nat.sub_self,Nat.mul_zero]; exact Nat.zero_le _⟩
  intro u hu _
  rw [first]
  split
  · next hi0 =>
    constructor
    · intro j hj
      have := G.lowerOr e _ hj
      omega
    · intro r z _ _
      simp [ZeroAt]
  · exact (name_join v first_zero atom sel sh.board (sh.start hu) e hi
      (sh.individual _ hu _)).weaken hΔ

/-- The argument takes only signed input semantics, the selector output of
Common.from_initial, its window, and scalar inequalities. -/
theorem make_low (atom : Atoms g τ ρ S x) (sel : Selected G g τ ρ k H f)
    (sh : Shared S x W T k h f (odd G) (base G))
    (hc : Control S D η h κ) (win : GoodWindow S D η h W Y)
    (hs : Fintype.card ι ≤ 2^r) (ht : t = 6*(r+1)) (ha : p-1 ≤ η)
    (hroom : t*(p-1)*(p-1)+(p-1)+η ≤ D)
    (fit : 8*mu p k+2*(rate p t*(p-1)) ≤ Δ)
    (hk : 1 ≤ k) (hM : mu p k+rate p t*(p-1) ≤ M) (hm : (p-1)*mu p k ≤ M) :
    ∃ A, Low G S W T t (limitCost r (Module.finrank (ZMod p) W) κ) Δ 2 M A := by
  obtain ⟨B,v⟩ := values G (first G x k f)
  let cost := limitCost r (Module.finrank (ZMod p) W) κ
  have chooseGate (i : ι) : ∃ z, (G.depth i ≤ 1 → z = first G x k f i) ∧ Good z M ∧
      (G.depth i ≤ 2 → ∀ s, G.atGate i = .dis s → Charge S W T t cost Δ s B z) := by
    by_cases h1 : G.depth i ≤ 1
    · exact ⟨_,fun _ => rfl,(first_good _).up (by omega),
        fun _ _ e => low_charge v atom sel sh (by omega) e h1⟩
    by_cases he : G.depth i ≤ 2 ∧ ∃ s, G.atGate i = .dis s
    · obtain ⟨hi,s,e⟩ := he
      obtain ⟨y,hy,law⟩ := choose_two v atom sel sh hc win hs ht ha hroom fit e hi
      exact ⟨y,fun h => (h1 h).elim,hy.up hM,fun _ _ e' =>
        (Gate.dis.inj (e.symm.trans e')) ▸ law⟩
    · exact ⟨0,fun h => (h1 h).elim,⟨by simp,by simp [Boolean]⟩,
        fun h s e => (he ⟨h,s,e⟩).elim⟩
  choose U hU using chooseGate
  obtain ⟨A,w⟩ := values G U
  have hsame := values_agree G w v (fun i => (hU i).1)
  have hu0 (i : ι) (hi : G.depth i = 0) : U i = 0 :=
    ((hU i).1 (by omega)).trans (first_zero i hi)
  have hu1 (i : ι) (hi : G.depth i ≤ 1) : Good (U i) (mu p k) := by
    rw [(hU i).1 hi]
    exact first_good _
  refine ⟨A,?_⟩
  intro i hi
  have hv := deg_two w hu0 hu1 (fun j _ => (hU j).2.1) (Nat.le_mul_of_pos_right _ hk) hm i hi
  refine ⟨hv.1,hv.2,?_⟩
  cases e : G.atGate i with
  | input _ => exact w.input e
  | extra _ => exact w.extra e
  | neg _ => exact w.neg e
  | md _ _ => exact w.md e
  | dis s =>
    obtain ⟨C,law,hcost⟩ := (hU i).2.2 hi s e
    rw [w.dis e]
    refine ⟨C,?_,hcost⟩
    intro u hu hC
    have hj := law u hu hC
    have he (j : ι) (h : j ∈ s) : A j = B j :=
      hsame j (by have := G.lowerOr e j h; omega)
    constructor
    · intro j h
      rw [he j h]
      exact hj.upper j h
    · intro r z hz ha
      apply hj.least r z hz
      intro j h
      rw [← he j h]
      exact ha j h

end TheoremP.Mobius.NetData
