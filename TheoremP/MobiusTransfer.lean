module

public import TheoremP.MobiusSupport

@[expose] public section
/-! Functional transfer, both as a sufficient semantic test and as polynomial
substitution in an arbitrary expression in edges and output variables. -/

noncomputable section
namespace TheoremP.Mobius
open Finset MvPolynomial Matching Classical ModFrege Graded
variable {m n p k D D' : ℕ} [Fact p.Prime] {σ ι : Type}
  {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ}
  {P : Poly p (E m n)} {v : Alg (ZMod p) m n} {f : ι → Fn p m n}

def Tails (S : System p σ (Alg (ZMod p) m n)) (x : E m n → σ)
    (v : Alg (ZMod p) m n) (k D : ℕ) (g : Fn p m n) : Prop :=
  ∀ U, IsMatching U → k ≤ U.card → U.card ≤ D → wt g U ≠ 0 →
    ZeroAt S v (2*U.card) (rename x (mon U))

lemma Tails.shrink {g : Fn p m n} (h : Tails S x v k D g) (hd : D' ≤ D) :
    Tails S x v k D' g :=
  fun U hu hU hs => h U hu hU (hs.trans hd)

/-- A nonzero value of the expanded expression on U witnesses a removed
coefficient with support inside U. This yields a matching monomial certificate
at level at most twice the degree bound. -/
theorem EdgeMap.transfer (hx : EdgeMap S x)
    (hb : ∀ i, IsBit (f i)) (ht : ∀ i, Tails S x v k D (f i))
    (hd : P.totalDegree ≤ D)
    (h : ∀ M, IsMatching M → M.card ≤ D →
      (∀ i, table (output k (f i)) M = f i M) → table P M = 0) :
    ZeroAt S v (2*D) (rename x P) := by
  rw [← one_mul (rename x P)]
  apply hx.supported hd
  rintro T hT hc ⟨M,hm,hn⟩
  rw [one_mul]
  have hM := hT.mono hm
  by_contra hnz
  apply hn
  apply h M hM ((card_le_card hm).trans hc)
  intro i
  apply eval_output (f i) hM (hb i M hM)
  intro U hu hk
  by_contra hw
  have hU := Finset.Subset.trans hu hm
  have hj := card_le_card hU
  exact hnz (mon_lift hU (ht i U (hT.mono hU) hk (hj.trans hc) hw) (by omega))

lemma EdgeMap.transfer_one (hx : EdgeMap S x) {g : Fn p m n}
    (hb : IsBit g) (ht : Tails S x v k D g)
    (hd : P.totalDegree ≤ D)
    (h : ∀ M, IsMatching M → M.card ≤ D →
      table (output k g) M = g M → table P M = 0) :
    ZeroAt S v (2*D) (rename x P) :=
  hx.transfer (f := fun _ : Unit => g) (fun _ => hb) (fun _ => ht) hd
    (fun M hm hc he => h M hm hc (he ()))

def expand (k : ℕ) (f : ι → Fn p m n) (Q : Poly p (E m n ⊕ ι)) :
    Poly p (E m n) :=
  bind₁ (Sum.elim X (fun i => output k (f i))) Q

def interpret (f : ι → Fn p m n) (M : Finset (E m n)) (Q : Poly p (E m n ⊕ ι)) :
    ZMod p :=
  eval (Sum.elim (point M) (fun i => f i M)) Q

lemma table_expand (Q : Poly p (E m n ⊕ ι)) (M : Finset (E m n))
    (he : ∀ i, table (output k (f i)) M = f i M) :
    table (expand k f Q) M = interpret f M Q := by
  unfold table expand interpret eval
  rw [eval₂Hom_bind₁]
  have hh : (fun i => eval (point M) (Sum.elim X (fun j => output k (f j)) i)) =
      Sum.elim (point M) (fun i => f i M) := by
    funext i
    cases i with
    | inl e => simp
    | inr i => exact he i
  unfold eval at hh
  rw [hh]

/-- The polynomial-substitution version, with a condition on the actual
expanded degree, allowing all cancellations after substitution. -/
theorem EdgeMap.transfer_expr (hx : EdgeMap S x)
    (hb : ∀ i, IsBit (f i)) (ht : ∀ i, Tails S x v k D (f i))
    {Q : Poly p (E m n ⊕ ι)} (hd : (expand k f Q).totalDegree ≤ D)
    (h : ∀ M, IsMatching M → M.card ≤ D → interpret f M Q = 0) :
    ZeroAt S v (2*D) (rename x (expand k f Q)) :=
  hx.transfer hb ht hd fun M hm hc he => (table_expand Q M he).trans (h M hm hc)

/-- The 2μ → 4μ formulation of the identity-transfer rule. -/
theorem EdgeMap.transfer_4mu (hx : EdgeMap S x)
    (hb : ∀ i, IsBit (f i)) (ht : ∀ i, Tails S x v k (2 * mu p k) (f i))
    {Q : Poly p (E m n ⊕ ι)} (hd : (expand k f Q).totalDegree ≤ 2 * mu p k)
    (h : ∀ M, IsMatching M → interpret f M Q = 0) :
    ZeroAt S v (4 * mu p k) (rename x (expand k f Q)) :=
  (hx.transfer_expr hb ht hd (fun M hm _ => h M hm)).up (by omega)

end TheoremP.Mobius
