module

public import TheoremP.MobiusForbidden

@[expose] public section
/-!
Original signed literals may have variables outside the board. Their operator
action can be a star subset, a complement of such a subset, or zero. The
forbidden set attached to a complemented literal is its complement in the
star. The exact pick identity is separated from the filtered star equation.
-/

noncomputable section
namespace TheoremP.Mobius
open Finset MvPolynomial Matching Classical ModFrege Graded Module
variable {m n p k s : ℕ} [Fact p.Prime] {σ : Type}
  {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ}
  {v : Alg (ZMod p) m n} {z u : Poly p σ} {f : Fn p m n}
  {H : Finset (Vtx m n)} {J T : Finset (E m n)}

inductive Literal (S : System p σ (Alg (ZMod p) m n)) (x : E m n → σ)
    (u : Poly p σ) : Finset (E m n) → Prop
  | zero (h : S.ev u = 0) : Literal S x u ∅
  | pos (w : Vtx m n) (C : Finset (E m n)) (hc : C ⊆ edgesAt w)
      (h : S.ev u = S.ev (rename x (substar C))) : Literal S x u C
  | neg (w : Vtx m n) (C : Finset (E m n)) (hc : C ⊆ edgesAt w)
      (h : S.ev u = S.ev (1 - rename x (substar C))) :
      Literal S x u (edgesAt w \ C)

lemma EdgeMap.pick (hx : EdgeMap S x) {P : Poly p (E m n)} {e : E m n}
    (hu : S.ev u = S.ev (rename x P))
    (h : ∀ M, IsMatching M → e ∈ M → table P M = 1) :
    S.ev (u * X (x e)) = S.ev (X (x e)) := by
  have he : S.ev (rename x (P * X e - X e)) = 0 := by
    apply hx.identity le_rfl
    intro M hm _
    rw [table,map_sub,map_mul,eval_X,← table,point]
    split
    · next hem => rw [h M hm hem,one_mul,sub_self]
    · simp
  rw [map_sub,map_mul,rename_X,map_sub,sub_eq_zero] at he
  rw [map_mul, hu, ← map_mul S.ev]
  exact he

theorem Literal.pick (hl : Literal S x u T) (hx : EdgeMap S x) {e : E m n} (he : e ∈ T) :
    S.ev (u * X (x e)) = S.ev (X (x e)) := by
  cases hl with
  | zero _ => simp at he
  | pos w C hc hu =>
    apply hx.pick hu
    intro M hm hem
    exact (eval_substar_at hm hem (mem_filter.mp (hc he)).2 hc).trans (ite_eq_left he)
  | neg w C hc hu =>
    rw [← map_one (rename (R := ZMod p) x),← map_sub (rename (R := ZMod p) x)] at hu
    apply hx.pick hu
    intro M hm hem
    obtain ⟨hw,hn⟩ := mem_sdiff.mp he
    rw [table,map_sub,map_one,← table,eval_substar_at hm hem (mem_filter.mp hw).2 hc,
      ite_eq_right hn, sub_zero]

theorem Literal.lower (hl : Literal S x u T) (hx : EdgeMap S x) {e : E m n}
    (he : e ∈ T) (hz : ZeroAt S v s (z*u)) :
    ZeroAt S v (s+1) (z * X (x e)) := by
  have h := hz.right (y := X (x e)) (totalDegree_X _).le le_rfl
  rw [mul_assoc, ZeroAt, map_mul, hl.pick hx he, ← map_mul S.ev] at h
  exact h

omit [Fact p.Prime] in
lemma substar_sdiff {w : Vtx m n} (hc : T ⊆ edgesAt w) :
    substar (p := p) (edgesAt w \ T) + substar T = starPoly w := by
  unfold starPoly substar
  exact sum_sdiff hc

theorem Literal.correction (hl : Literal S x u T) (B : Board S x) (hv : v ∈ S.A 0) :
    ZeroAt S v 1 (u - rename x (substar T)) := by
  cases hl with
  | zero hu => simp [ZeroAt,substar,hu]
  | pos _ _ _ hu => simp [ZeroAt,hu]
  | neg w C hc hu =>
    have hs := B.star w 0 v hv
    rw [ZeroAt,map_sub,hu,← map_sub S.ev]
    have eq : (1 - rename x (substar C)) - rename x (substar (edgesAt w \ C)) =
        -(rename x (starPoly (p := p) w) - 1) := by
      rw [← substar_sdiff hc,map_add]
      ring
    rw [eq,map_neg,LinearMap.neg_apply]
    exact Submodule.neg_mem _ hs

theorem Literal.upper (hl : Literal S x u T) (B : Board S x) (hv : v ∈ S.A 0)
    (hk : 1 ≤ k) (hf : Models f H J) (ht : Tails S x v k (mu p k) f)
    (hT : T ⊆ J) : ZeroAt S v (2*mu p k) ((1 - bottom x k f) * u) := by
  have h1 : ZeroAt S v (2*mu p k) (rename x (output k f) * rename x (substar T)) := by
    rw [substar,map_sum,Finset.mul_sum]
    apply ZeroAt.sum
    intro e he
    rw [rename_X]
    exact B.edge.upper_edge hk hf ht (hT he)
  have h2 := (hl.correction B hv).left
    ((totalDegree_rename_le x _).trans (output_degree f k))
    (show 1 + mu p (k-1) ≤ 2*mu p k by have := sharp_succ p hk; omega)
  rw [bottom,sub_sub_cancel]
  have he := h2.add h1
  rwa [← mul_add,sub_add_cancel] at he

end TheoremP.Mobius
