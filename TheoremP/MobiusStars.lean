module

public import TheoremP.MobiusTransfer

@[expose] public section
/-! Both row and column stars for the ordinary graded matching system. -/
noncomputable section
namespace TheoremP.Mobius
open Finset MvPolynomial Matching Classical ModFrege Graded Module
variable {m n p K s : ℕ} [Fact p.Prime] {σ : Type}
  {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ}
  {v : Alg (ZMod p) m n} {z : Poly p σ}

def substar (T : Finset (E m n)) : Poly p (E m n) := ∑ e ∈ T, X e

def starPoly (w : Vtx m n) : Poly p (E m n) := substar (edgesAt w)

def hit (H : Finset (Vtx m n)) : Poly p (E m n) := ∏ w ∈ H, starPoly w

def Hits (M : Finset (E m n)) (H : Finset (Vtx m n)) : Prop :=
  ∀ w ∈ H, ∃ e ∈ M, At w e

lemma substar_degree (T : Finset (E m n)) :
    (substar (p := p) T).totalDegree ≤ 1 :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le fun _ _ => (totalDegree_X _).le)

lemma hit_degree (H : Finset (Vtx m n)) :
    (hit (p := p) H).totalDegree ≤ H.card := by
  simpa only [hit,mul_one] using
    (deg_prod (s := H) (f := starPoly (p := p)) (fun _ _ => substar_degree _))

lemma eval_substar_at {w : Vtx m n} {e : E m n} {M T : Finset (E m n)}
    (hm : IsMatching M) (he : e ∈ M) (hew : At w e) (ht : T ⊆ edgesAt w) :
    table (substar (p := p) T) M = if e ∈ T then 1 else 0 := by
  rw [table,substar,map_sum]
  have h0 (i) (hi : i ∈ T) (hne : i ≠ e) : eval (point M) (X i) = (0 : ZMod p) := by
    have hi' : i ∉ M := fun hiM => not_matching_of_at hiM he (mem_filter.mp (ht hi)).2 hew hne hm
    simp [point,hi']
  by_cases h : e ∈ T
  · rw [ite_eq_left h, sum_eq_single_of_mem e h h0]
    simp [point,he]
  · rw [ite_eq_right h]
    exact sum_eq_zero fun i hi => h0 i hi (by rintro rfl; contradiction)

lemma eval_star {M : Finset (E m n)} (hm : IsMatching M) (w : Vtx m n) :
    table (starPoly (p := p) w) M = if ∃ e ∈ M, At w e then 1 else 0 := by
  split
  · next he =>
      obtain ⟨e,hE,hw⟩ := he
      exact (eval_substar_at hm hE hw (Subset.refl _)).trans
        (ite_eq_left (mem_filter.mpr ⟨mem_univ _,hw⟩))
  · next h =>
      rw [table,starPoly,substar,map_sum]
      apply sum_eq_zero
      intro e he
      have hne : e ∉ M := fun hm' => h ⟨e,hm',(mem_filter.mp he).2⟩
      simp [point,hne]

lemma eval_hit {M : Finset (E m n)} (hm : IsMatching M) (H : Finset (Vtx m n)) :
    table (hit (p := p) H) M = if Hits M H then 1 else 0 := by
  rw [table,hit,map_prod]
  split
  · next h =>
      apply prod_eq_one
      intro w hw
      exact (eval_star hm w).trans (ite_eq_left (h w hw))
  · next h =>
      unfold Hits at h
      push Not at h
      obtain ⟨w,hw,hne⟩ := h
      apply prod_eq_zero hw
      exact (eval_star hm w).trans (ite_eq_right (by simpa using hne))

/-- The star condition is proved below for every actual graded board. -/
structure Board (S : System p σ (Alg (ZMod p) m n)) (x : E m n → σ) : Prop where
  edge : EdgeMap S x
  star : ∀ w s y, y ∈ S.A s →
    ZeroAt S y (s+1) (rename x (starPoly w) - 1)

theorem Board.of_levels (hx : EdgeMap S x)
    (ha : ∀ s, S.A s = A (ZMod p) (K+s)) (hr : ∀ s, S.R s = R (ZMod p) (K+s)) :
    Board S x := by
  refine ⟨hx, ?_⟩
  intro w s y hy
  rw [ha] at hy
  rw [ZeroAt,hr,← Nat.add_assoc,starPoly,substar,map_sum,map_sub,map_one,map_sum,
    LinearMap.sub_apply,Module.End.one_apply]
  simp_rw [rename_X,hx _]
  exact sum_xmul_sub_mem_R w hy

theorem boardSystem_board [Fintype σ] (p K : ℕ) [Fact p.Prime]
    (g : σ → Option (Finset (E m n))) (hg : Unary g)
    (h : ∀ e, g (x e) = some {e}) : Board (boardSystem p K g hg) x := by
  apply Board.of_levels (K := K) _ (fun _ => rfl) (fun _ => rfl)
  intro e
  change Φ (K := ZMod p) g (X (x e)) = _
  rw [Φ_X, opT, ite_eq_right, ← mulSet_singleton]
  · congr 1
    simp [edgesOf,h]
  · rintro ⟨y,hy,hn⟩
    rw [mem_singleton.mp hy, h] at hn
    contradiction

lemma Board.star_mul (B : Board S x) (hv : v ∈ S.A 0) (hz : z.totalDegree ≤ s)
    (w : Vtx m n) : ZeroAt S v (s+1) (z * (rename x (starPoly w) - 1)) := by
  have hy := S.raiseA hz hv
  rw [zero_add] at hy
  rw [mul_comm,ZeroAt,map_mul,Module.End.mul_apply]
  exact B.star w s _ hy

theorem Board.hit_mul (B : Board S x) (hv : v ∈ S.A 0) (hz : z.totalDegree ≤ s)
    (H : Finset (Vtx m n)) :
    ZeroAt S v (s+H.card) (z * (rename x (hit H) - 1)) := by
  induction H using Finset.induction_on with
  | empty => simp [hit,ZeroAt]
  | @insert w H hw ih =>
    have hh : (hit (p := p) (insert w H)) = starPoly w * hit H := prod_insert hw
    have hd := (totalDegree_mul z (rename x (hit H))).trans
      (Nat.add_le_add hz ((totalDegree_rename_le _ _).trans (hit_degree _)))
    have he := (B.star_mul hv hd w).add (ih.up (by omega))
    rw [hh,map_mul,card_insert_of_notMem hw,← Nat.add_assoc]
    convert he using 1
    ring

end TheoremP.Mobius
