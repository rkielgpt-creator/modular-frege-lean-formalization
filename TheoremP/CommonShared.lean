module

public import TheoremP.CommonFamily
public import TheoremP.LocalScale

@[expose] public section
/-!
The restriction precedes the choice of the alphabet, graded system and
expansion window. Every vector of the shared subspace is a starting vector.
The individual and prefix Tails have the exact degree used by EdgeMap.depth_two.
-/
noncomputable section
namespace TheoremP.Mobius.Common
open Finset Classical Matching Graded Graded.Tail Switch RankApprox
variable {m n b p r k t D K : ℕ} {σ ι : Type} [Fact p.Prime]

abbrev Space (p n b : ℕ) := Alg (ZMod p) (n+b) n

theorem Covers.tails {F : Finset (Finset (E (n+b) n))}
    {f : Fn p (n+b) n} (h : Covers F k D f)
    {S : System p σ (Space p n b)} {x : E (n+b) n → σ} (hx : EdgeMap S x)
    (hr : ∀ s, S.R s = R (ZMod p) (K+s)) {v : Space p n b}
    (hv : ∀ X ∈ F, mulSet X v ∈ R (ZMod p) (K+2*X.card)) :
    Tails S x v k D f := by
  intro U hm hk hD hn
  rw [ZeroAt,hx.ev_mon,hr]
  exact hv U (h U hm hk hD hn)

variable [Fintype ι] [LinearOrder ι]

structure Shared (S : System p σ (Space p n b)) (x : E (n+b) n → σ)
    (W T : Submodule (ZMod p) (Space p n b)) (k h : ℕ)
    (f : ι → Fn p (n+b) n) (odd : ι → Finset ι) (β : ι → ι) : Prop where
  board : Board S x
  sub : T ≤ W
  start : T ≤ S.A 0
  cost : 100*gap W T ≤ h
  bit : ∀ i, IsBit (f i)
  individual : ∀ v ∈ T, ∀ i, Tails S x v k (2*mu p k) (f i)
  prefixes : ∀ v ∈ T, ∀ a i, Tails S x v k (2*mu p k)
    (anyFn (upto (odd a) i) (fun j => f (β j)))

/-- Combine controlled_tail with weighted switching and the endpoint lift.
Neither the system nor its expansion space is used to select the restriction. -/
theorem shared_restriction (p a D η : ℕ) [Fact p.Prime]
    (hη : 1 ≤ η) (hD : 16*η ≤ D) (hB : 65536*D ≤ p^a)
    (hlog : 65536*(η:ℝ)*Real.log (2*((p^a : ℕ) : ℝ)) ≤ ((p^a : ℕ) : ℝ))
    (hS : 65536*(η:ℝ)*Real.log (2*(((2^r:ℕ):ℝ)+1)) ≤ ((p^a : ℕ) : ℝ))
    (hb : b = p^a) (hn : n = 2*(16384*b*η^2)^2)
    (ht : t = 6*(r+1)) (hm : m = 2^40*t*n) (hμ : 4*mu p (2^20*t) ≤ D)
    (Z : Finset ι) (H : ι → Finset (Vtx (m+b) m)) (J : ι → Finset (E (m+b) m))
    (hh : ∀ i ∈ Z, (H i).card < 2^20*t)
    (hl : Light.prob (boards m n b) (bad n Z H J) < 1/2)
    (hs : Fintype.card ι ≤ 2^r) (odd : ι → Finset ι) (β : ι → ι) :
    ∃ (K h κ : ℕ) (ρ : Last m n b),
      let f := fun i => ρ.pull (live p Z H J i)
      K+D ≤ n ∧ 100000*(2^r+1)^6*κ ≤ h ∧ ¬bad n Z H J (ends ρ.fixed) ∧
      ∀ {σ : Type} (S : System p σ (Space p n b)) (x : E (n+b) n → σ),
        EdgeMap S x → (∀ s, S.A s = A (ZMod p) (K+s)) →
        (∀ s, S.R s = R (ZMod p) (K+s)) →
        Control S D η h κ ∧ ∃ W Y T, GoodWindow S D η h W Y ∧
          Shared S x W T (2^20*t) h f odd β := by
  have h1 : 1 ≤ b := by omega
  have hbn : b ≤ n := by
    rw [hn]
    have h : b ≤ 16384*b*η^2 := by
      calc
        _ ≤ 16384*b := by omega
        _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
    exact h.trans ((Nat.le_self_pow (by omega : 2 ≠ 0) _).trans (by omega))
  obtain ⟨ρ,F,hgood,hw,hM,hf,hp⟩ := prefixes Z H J p hbn (by omega) ht hm hh hl hs
    odd β (2*mu p (2^20*t))
  have he : ∀ X ∈ F, IsMatching X ∧ 2*X.card ≤ D := by
    intro X hX
    obtain ⟨hmatch,hle⟩ := hM X hX
    exact ⟨hmatch,by omega⟩
  subst b
  subst n
  obtain ⟨K,h,κ,hkd,hκ,ctl,tail⟩ :=
    controlled_tail p a D η (2^r) hη hD hB hlog hS
  refine ⟨K,h,κ,ρ,hkd,hκ,hgood,?_⟩
  intro σ S x hx ha hr
  have hc := ctl S ha hr
  obtain ⟨W,Y,win⟩ := makeWindow hc
  have hW := win.sub
  rw [ha,Nat.add_zero] at hW
  obtain ⟨T,hcost,hkill⟩ := tail W hW F he hw
  refine ⟨hc,W,Y,W ⊓ T,win,Board.of_levels hx ha hr,inf_le_left,
    inf_le_left.trans win.sub,?_,?_,?_,?_⟩
  · have e : W ⊓ (W ⊓ T) = W ⊓ T := inf_eq_right.mpr inf_le_left
    rw [gap,e]
    exact hcost
  · intro i M _
    exact live_bit (p:=p) Z H J i (ρ.extend M)
  · intro v hv i
    exact (hf i).tails hx hr (hkill v hv.2)
  · intro v hv u i
    exact (hp u i).tails hx hr (hkill v hv.2)

end TheoremP.Mobius.Common
