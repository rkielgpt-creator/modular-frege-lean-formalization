module

public import TheoremP.MobiusStars

@[expose] public section
/-!
The forbidden-edge argument for a bottom conjunction. The semantic hypothesis
is imposed only on partial matchings, including the empty matching. No
satisfying matching is required. The multiplier is arbitrary in the original
variable type and the initial level is arbitrary above its degree.
-/

noncomputable section
namespace TheoremP.Mobius
open Finset MvPolynomial Matching Classical ModFrege Graded
variable {m n p k s D : ℕ} [Fact p.Prime] {σ : Type}
  {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ}
  {v : Alg (ZMod p) m n} {z : Poly p σ} {f : Fn p m n}
  {H : Finset (Vtx m n)} {J : Finset (E m n)}

def allowed (p : ℕ) (H : Finset (Vtx m n)) (J : Finset (E m n)) : Fn p m n :=
  fun M => if Disjoint M J ∧ Hits M H then 1 else 0

def Models (f : Fn p m n) (H : Finset (Vtx m n)) (J : Finset (E m n)) : Prop :=
  ∀ M, IsMatching M → f M = allowed p H J M

omit [Fact p.Prime] in
theorem models_allowed (p : ℕ) (H : Finset (Vtx m n)) (J : Finset (E m n)) :
    Models (allowed p H J) H J := fun _ _ => rfl

lemma Models.bit (hf : Models f H J) : IsBit f := by
  intro M hm
  rw [hf M hm, allowed]
  split <;> simp

lemma Models.forbidden (hf : Models f H J) {e : E m n} (he : e ∈ J)
    {M : Finset (E m n)} (hm : IsMatching M) (hem : e ∈ M) : f M = 0 := by
  rw [hf M hm, allowed, ite_eq_right]
  exact fun h => disjoint_left.mp h.1 hem he

/-- The upper edge equations use tail assumptions only up to μ. -/
theorem EdgeMap.upper_edge (hx : EdgeMap S x) (hk : 1 ≤ k)
    (hf : Models f H J) (ht : Tails S x v k (mu p k) f)
    {e : E m n} (he : e ∈ J) :
    ZeroAt S v (2 * mu p k) (rename x (output k f) * X (x e)) := by
  rw [← rename_X, ← map_mul (rename x)]
  apply hx.transfer_one hf.bit ht
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    exact (Nat.add_le_add_right (output_degree f k) 1).trans (sharp_succ p hk)
  · intro M hm _ ha
    rw [table,map_mul,eval_X,← table,ha,point]
    split
    · next hem => rw [hf.forbidden he hm hem,zero_mul]
    · exact mul_zero _

/-- On matchings avoiding J, the truncation agrees with the heavy star test
through size k−1. This is the whole test range needed in the filtered proof. -/
lemma Models.agree (hf : Models f H J) {M : Finset (E m n)} (hm : IsMatching M)
    (ha : Disjoint M J) (hs : M.card < k) :
    table (trunc k f - hit H) M = 0 := by
  rw [table, map_sub, ← table, ← table, eval_trunc_small f hm hs, eval_hit hm,
    hf M hm, allowed]
  simp [ha]

/-- Every contributing matching contains a forbidden edge. -/
theorem EdgeMap.forbidden_support (hx : EdgeMap S x) {P : Poly p (E m n)}
    (hd : P.totalDegree ≤ D) (ha : ∀ M, IsMatching M → Disjoint M J → M.card ≤ D →
      table P M = 0)
    (hz : ∀ e ∈ J, ZeroAt S v (s+1) (z * X (x e))) :
    ZeroAt S v (s+D) (z * rename x P) := by
  apply hx.supported hd
  rintro T hT hc ⟨M,hM,hne⟩
  have hnd : ¬ Disjoint M J :=
    fun he => hne (ha M (hT.mono hM) he ((card_le_card hM).trans hc))
  obtain ⟨e,he,heJ⟩ := not_disjoint_iff.mp hnd
  have heT := hM he
  have eq : (mon T : Poly p (E m n)) = X e * mon (T.erase e) := by
    unfold mon
    rw [← prod_insert (notMem_erase _ _),insert_erase heT]
  rw [eq,map_mul,rename_X,← mul_assoc]
  exact (hz e heJ).right ((totalDegree_rename_le _ _).trans (mon_degree _))
    (by have := card_pos.mpr ⟨e,heT⟩; rw [card_erase_of_mem heT]; omega)

/-- The low-degree difference itself annihilates the multiplier. -/
theorem Board.trunc_least (B : Board S x) (hv : v ∈ S.A 0)
    (hf : Models f H J) (hh : H.card < k) (hd : z.totalDegree ≤ s)
    (hz : ∀ e ∈ J, ZeroAt S v (s+1) (z * X (x e))) :
    ZeroAt S v (s+(k-1)) (z * (rename x (trunc k f) - 1)) := by
  have h1 := B.edge.forbidden_support
    (deg_sub (trunc_degree f k) ((hit_degree H).trans (by omega)))
    (fun _ hm ha hs => hf.agree hm ha (by omega)) hz
  have h2 := (B.hit_mul hv hd H).up (show s+H.card ≤ s+(k-1) by omega)
  have he := h1.add h2
  rwa [map_sub,← mul_add,sub_add_sub_cancel] at he

/-- The power step charges exactly one degree bound for each factor. -/
lemma power_least {g : Poly p σ} (hd : g.totalDegree ≤ D)
    (h : ZeroAt S v (s+D) (z * (g-1))) (r : ℕ) :
    ZeroAt S v (s+r*D) (z * (g^r-1)) := by
  induction r with
  | zero => simp [ZeroAt]
  | succ r ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,pow_succ,
      show z*(g^r*g-1) = z*(g^r-1)*g + z*(g-1) by ring]
    exact (ih.right hd le_rfl).add (h.up (by omega))

def bottom (x : E m n → σ) (k : ℕ) (f : Fn p m n) : Poly p σ :=
  1 - rename x (output k f)

theorem Board.least_edges (B : Board S x) (hv : v ∈ S.A 0)
    (hf : Models f H J) (hh : H.card < k) (hd : z.totalDegree ≤ s)
    (hz : ∀ e ∈ J, ZeroAt S v (s+1) (z * X (x e))) :
    ZeroAt S v (s + mu p (k-1)) (z * bottom x k f) := by
  have h := power_least ((totalDegree_rename_le x _).trans (trunc_degree f k))
    (B.trunc_least hv hf hh hd hz) (p-1)
  rw [bottom,output,map_pow,← neg_sub,mul_neg,ZeroAt,map_neg,LinearMap.neg_apply]
  exact Submodule.neg_mem _ h

lemma bottom_boolean (x : E m n → σ) (k : ℕ) (f : Fn p m n) :
    Boolean (bottom x k f) :=
  bool_neg (bool_rename x (output_boolean f k))

lemma bottom_degree (x : E m n → σ) (k : ℕ) (f : Fn p m n) :
    (bottom x k f).totalDegree ≤ mu p (k-1) :=
  deg_neg ((totalDegree_rename_le _ _).trans (output_degree f k))

end TheoremP.Mobius
