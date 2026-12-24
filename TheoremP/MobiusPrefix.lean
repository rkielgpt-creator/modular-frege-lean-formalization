module

public import TheoremP.MobiusBottom

@[expose] public section
/-!
Semantic prefix disjunctions, their two selector identities, and telescoping.
Only actual prefixes of the chosen order are used as restricted functions.
-/

noncomputable section
namespace TheoremP.Mobius
open Finset MvPolynomial Matching Classical ModFrege Graded Graded.LocalGate
variable {m n p k D : ℕ} [Fact p.Prime] {σ ι : Type}
  {S : System p σ (Alg (ZMod p) m n)} {x : E m n → σ}
  {v : Alg (ZMod p) m n} {f g h : Fn p m n}
  {I : Finset ι} {F : ι → Fn p m n}

lemma EdgeMap.transfer_three (hx : EdgeMap S x)
    (bf : IsBit f) (bg : IsBit g) (bh : IsBit h)
    (tf : Tails S x v k D f) (tg : Tails S x v k D g) (th : Tails S x v k D h)
    {P : Poly p (E m n)} (hd : P.totalDegree ≤ D)
    (he : ∀ M, IsMatching M → table (output k f) M = f M →
      table (output k g) M = g M → table (output k h) M = h M → table P M = 0) :
    ZeroAt S v (2*D) (rename x P) := by
  let X := {a : Fn p m n // a = f ∨ a = g ∨ a = h}
  apply hx.transfer (f := fun a : X => a.val) (k := k) _ _ hd
  · intro M hm _ ha
    exact he M hm (ha ⟨_, Or.inl rfl⟩) (ha ⟨_, Or.inr (Or.inl rfl)⟩)
      (ha ⟨_, Or.inr (Or.inr rfl)⟩)
  · rintro ⟨a, ha⟩
    rcases ha with rfl|rfl|rfl <;> assumption
  · rintro ⟨a, ha⟩
    rcases ha with rfl|rfl|rfl <;> assumption

lemma output_mu (f : Fn p m n) (k : ℕ) : (output k f).totalDegree ≤ mu p k :=
  (output_degree _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

theorem EdgeMap.prefix_upper (hx : EdgeMap S x)
    (bf : IsBit f) (bg : IsBit g)
    (tf : Tails S x v k (2*mu p k) f) (tg : Tails S x v k (2*mu p k) g)
    (h : ∀ M, IsMatching M → f M = 1 → g M = 1) :
    ZeroAt S v (4*mu p k) ((1-rename x (output k g))*rename x (output k f)) := by
  have hh : (1-rename x (output k g))*rename x (output k f) =
      rename x ((1-output k g)*output k f) := by rw [map_mul,map_sub,map_one]
  rw [hh]
  refine (hx.transfer_three bf bg bg tf tg tg ?_ ?_).up (by omega)
  · rw [two_mul]
    exact deg_mul (deg_neg (output_mu _ _)) (output_mu _ _)
  · intro M hm hf hg _
    rw [table,map_mul,map_sub,map_one,← table,← table,hf,hg]
    rcases bf M hm with he|he
    · rw [he,mul_zero]
    · rw [h M hm he,sub_self,zero_mul]

theorem EdgeMap.prefix_step (hx : EdgeMap S x)
    (bf : IsBit f) (bg : IsBit g) (bh : IsBit h)
    (tf : Tails S x v k (2*mu p k) f) (tg : Tails S x v k (2*mu p k) g)
    (th : Tails S x v k (2*mu p k) h)
    (he : ∀ M, IsMatching M → f M = 0 → g M = h M) :
    ZeroAt S v (4*mu p k) ((rename x (output k g)-rename x (output k h))*
      (1-rename x (output k f))) := by
  have hh : (rename x (output k g)-rename x (output k h))*(1-rename x (output k f)) =
      rename x ((output k g-output k h)*(1-output k f)) := by
    rw [map_mul,map_sub,map_sub,map_one]
  rw [hh]
  refine (hx.transfer_three bf bg bh tf tg th ?_ ?_).up (by omega)
  · rw [two_mul]
    exact deg_mul (deg_sub (output_mu _ _) (output_mu _ _)) (deg_neg (output_mu _ _))
  · intro M hm hf hg hh'
    simp only [table] at hf hg hh' ⊢
    rw [map_mul,map_sub,map_sub,map_one,hf,hg,hh']
    rcases bf M hm with e|e
    · rw [he M hm e,sub_self,zero_mul]
    · rw [e,sub_self,mul_zero]

def anyFn (I : Finset ι) (F : ι → Fn p m n) : Fn p m n :=
  fun M => if ∃ i ∈ I, F i M = 1 then 1 else 0

lemma any_bit (I : Finset ι) (F : ι → Fn p m n) : IsBit (anyFn I F) := by
  intro M _
  unfold anyFn
  split <;> simp

def unionPoly (x : E m n → σ) (k : ℕ) (I : Finset ι) (F : ι → Fn p m n) : Poly p σ :=
  rename x (output k (anyFn I F))

lemma union_empty (x : E m n → σ) (k : ℕ) (F : ι → Fn p m n) :
    unionPoly x k ∅ F = 0 := by
  simp [unionPoly,output,trunc,wt,Switch.coeff,anyFn,zero_pow (Nat.ne_of_gt (primePred p))]

lemma union_degree (x : E m n → σ) (k : ℕ) (I : Finset ι) (F : ι → Fn p m n) :
    (unionPoly x k I F).totalDegree ≤ mu p k :=
  (totalDegree_rename_le _ _).trans (output_mu _ _)

lemma union_bit (x : E m n → σ) (k : ℕ) (I : Finset ι) (F : ι → Fn p m n) :
    Boolean (unionPoly x k I F) := bool_rename _ (output_boolean _ _)

section Order
variable [LinearOrder ι]

def upto (I : Finset ι) (i : ι) := I.filter (· ≤ i)
def before (I : Finset ι) (i : ι) := I.filter (· < i)

lemma telescoping {G : Type} [AddCommGroup G] (I : Finset ι) (a : Finset ι → G) :
    ∑ i ∈ I, (a (upto I i) - a (before I i)) = a I - a ∅ := by
  induction I using Finset.induction_on_max with
  | empty => simp
  | insert i I hi ih =>
    have hn : i ∉ I := fun h => (lt_irrefl _) (hi i h)
    have h1 : upto (insert i I) i = insert i I := by
      apply filter_true_of_mem
      intro j hj
      rcases mem_insert.mp hj with rfl|h
      · exact le_rfl
      · exact (hi _ h).le
    have h2 : before (insert i I) i = I := by
      unfold before
      rw [filter_insert, ite_eq_right (lt_irrefl i)]
      exact filter_true_of_mem hi
    rw [sum_insert hn,h1,h2]
    have he : ∑ j ∈ I, (a (upto (insert i I) j) - a (before (insert i I) j)) =
        ∑ j ∈ I, (a (upto I j) - a (before I j)) := by
      apply sum_congr rfl
      intro j hj
      simp [upto,before,filter_insert,(hi j hj).not_ge, (hi j hj).asymm]
    rw [he,ih,sub_add_sub_cancel]

end Order

end TheoremP.Mobius
