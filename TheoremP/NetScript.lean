module

public import TheoremP.NetPad

@[expose] public section
/-! Remove the covered-copy assumption, then apply the canonical script compiler. -/
noncomputable section
namespace TheoremP.Mobius.NetData
open Finset Classical ModFrege Graded Matching Common Light
variable {p d n b r t η Δ L k B N : ℕ} {P Q ι : Type}
  [Fact p.Prime] [Fintype ι] [Fintype P] [Fintype Q]
set_option exponentiation.threshold 512

/-- Enlarge the alphabet before the choice of a common restriction. -/
theorem functional_padded (G : Net p (P × Q) ι d)
    (hk : 1 ≤ k) (hq : k*(2*outer t n) ≤ Fintype.card Q)
    (hp : Fintype.card P ≤ Fintype.card Q + k*b)
    (hd : 2 ≤ d) (ht : t = 6*(r+1)) (hL : L = 2^30*(p-1))
    (hη : η = L*(rate p t)^(d-2)) (hΔ : Δ = L*(rate p t)^(d-1))
    (hs : Fintype.card ι ≤ 2^r)
    (e : ℕ) (hB : 65536*(16*Δ) ≤ p^e)
    (hlog : 65536*(η:ℝ)*Real.log (2*((p^e : ℕ) : ℝ)) ≤ ((p^e : ℕ) : ℝ))
    (hS : 65536*(η:ℝ)*Real.log (2*(((2^r:ℕ):ℝ)+1)) ≤ ((p^e : ℕ) : ℝ))
    (hb : b = p^e) (hn : n = 2*(16384*b*η^2)^2) (hlarge : 2^260*t^2 ≤ n)
    {F : CNF (P × Q)} (hF : F ⊆ FPHPT P Q) : ¬ Refutation G F := by
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  let U := Fin (Fintype.card Q + k*b)
  obtain ⟨f⟩ : Nonempty (P ↪ U) :=
    Function.Embedding.nonempty_of_card_le (by simpa [U] using hp)
  have hcard : Fintype.card U = Fintype.card Q + k*b := Fintype.card_fin _
  have hl : 2*outer t n+b ≤ Fintype.card U := by
    rw [hcard]
    exact Nat.add_le_add ((Nat.le_mul_of_pos_left _ hk).trans hq) (Nat.le_mul_of_pos_left _ hk)
  intro ref
  exact functional_tiles (padNet f G) hk hq hl hcard.le hd ht hL hη hΔ hs
    e hB hlog hS hb hn hlarge (fun _ h => h) (pad_refutation f G hF ref)

theorem functional_script
    (hpos : 1 ≤ B) (hq : ⌈(B:ℝ)/b⌉₊*(2*outer t n) ≤ N)
    (hd : 2 ≤ d) (ht : t = 6*(r+1)) (hL : L = 2^30*(p-1))
    (hη : η = L*(rate p t)^(d-2)) (hΔ : Δ = L*(rate p t)^(d-1))
    (e : ℕ) (hB : 65536*(16*Δ) ≤ p^e)
    (hlog : 65536*(η:ℝ)*Real.log (2*((p^e : ℕ) : ℝ)) ≤ ((p^e : ℕ) : ℝ))
    (hS : 65536*(η:ℝ)*Real.log (2*(((2^r:ℕ):ℝ)+1)) ≤ ((p^e : ℕ) : ℝ))
    (hb : b = p^e) (hn : n = 2*(16384*b*η^2)^2) (hlarge : 2^260*t^2 ≤ n)
    {F : CNF (Fin (N+B) × Fin N)} (hF : F ⊆ FPHPT (Fin (N+B)) (Fin N))
    {l : ModTree.Script p (Fin (N+B) × Fin N)}
    (ref : ModTree.Refutes F l) (limit : ModTree.depth l ≤ d) : 2^r < ModTree.size l := by
  let k := ⌈(B:ℝ)/b⌉₊
  have hbp : 0 < b := hb.symm ▸ pow_pos (Fact.out : Nat.Prime p).pos e
  have hmul : B ≤ k*b := by
    have h := (div_le_iff₀ (show 0 < (b:ℝ) by positivity)).mp (Nat.le_ceil ((B:ℝ)/b))
    exact_mod_cast h
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at hmul; omega)
  by_contra! hsmall
  obtain ⟨G,hG,hcard⟩ := ref.compile limit
  exact functional_padded G hk (by simpa using hq) (by simp; exact hmul)
    hd ht hL hη hΔ (hcard.trans hsmall) e hB hlog hS hb hn hlarge hF hG

/-- A sufficient cutoff without the logarithmic saving. -/
lemma outer_le_plain (ht : 6 ≤ t) (n : ℕ) : outer t n ≤ 2^71*t^2*n := by
  have hlo := log_large ht
  have h : ⌈ratio t n⌉₊ ≤ 2^65*t^2*n := by
    apply Nat.ceil_le.mpr
    unfold ratio
    push_cast
    exact (div_le_self (by positivity : (0:ℝ) ≤ 2^65*(t:ℝ)^2*n) hlo).trans (by norm_num)
  exact (Nat.mul_le_mul_left 64 h).trans (by ring_nf; exact le_rfl)

end TheoremP.Mobius.NetData
