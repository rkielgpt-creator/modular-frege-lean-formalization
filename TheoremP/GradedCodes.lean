module

public import TheoremP.GradedMain

@[expose] public section

/-!
# Pigeonhole with a separate binary code on each row

The variables of pigeon i have indices in Fin (m i).  A row code injects
the holes into its words.  The formula forbids every unused word on that
row and every pair of words for the same hole on distinct rows.

The substitution needs only the unary RowLaws.  Multiplication by a unary
edge tests disagreement with a forbidden word in one degree, independently
of the length of that word.  It takes one further degree to use a collision.
-/

noncomputable section
namespace TheoremP.Graded
open ModFrege RankApprox MvPolynomial Module Classical Matching Finset

variable {P H : Type} {m : P → ℕ}

/-- Pigeon i has its own finite set of bit positions. -/
abbrev CodeVar (m : P → ℕ) := (i : P) × Fin (m i)

/-- The same hole can have different words, even of different lengths,
on different rows.  A constant m gives the uniform width case. -/
abbrev RowCode (m : P → ℕ) (H : Type) := ∀ i, H ↪ (Fin (m i) → Fin 2)

/-- The literal saying that bit b disagrees with word a on row i. -/
def codeLit (i : P) (a : Fin (m i) → Fin 2) (b : Fin (m i)) : Lit (CodeVar m) :=
  (⟨i,b⟩, decide (a b = 0))

/-- The disjunction of all disagreements with a. -/
def forbidWord (i : P) (a : Fin (m i) → Fin 2) : Finset (Lit (CodeVar m)) :=
  univ.image (codeLit i a)

/-- Unused words and collisions are forbidden. -/
def codedPHP (c : RowCode m H) : CNF (CodeVar m) :=
  {C | (∃ i a, (∀ x, c i x ≠ a) ∧ C = forbidWord i a) ∨
       (∃ i j x, i ≠ j ∧ C = forbidWord i (c i x) ∪ forbidWord j (c j x))}

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]

namespace RowCode
variable [Fintype H] (c : RowCode m H) {S : System p (P × H) V}

/-- The linear polynomial for the bit at the indicated position. -/
def bit (y : CodeVar m) : Poly p (P × H) :=
  ∑ x ∈ univ.filter (fun x => c y.1 x y.2 = 1), X (y.1,x)

lemma pick (h : RowLaws S) (i : P) (x : H) (b : Fin (m i)) :
    S.ev (X (i,x) * bit c ⟨i,b⟩) =
      if c i x b = 1 then S.ev (X (i,x)) else 0 := by
  rw [bit, Finset.mul_sum, map_sum]
  have ht : ∀ a, S.ev (X (i,x) * X (i,a)) = if x=a then S.ev (X (i,x)) else 0 := by
    intro a
    split_ifs with he
    · subst a
      have e := S.cube (X (i,x) * X (i,x) - X (i,x)) (by intro f hf; simp [hf])
      rwa [map_sub, sub_eq_zero] at e
    · exact h.func i x a he
  simp [ht, sum_ite_eq]

lemma idem (h : RowLaws S) (y : CodeVar m) :
    S.ev (bit c y) * S.ev (bit c y) = S.ev (bit c y) := by
  rcases y with ⟨i,b⟩
  rw [← map_mul, bit, sum_mul, map_sum, map_sum]
  refine sum_congr rfl fun x hx => ?_
  change S.ev (X (i,x) * bit c ⟨i,b⟩) = _
  exact (pick c h i x b).trans (ite_eq_left (mem_filter.mp hx).2)

lemma degree (z : Poly p (CodeVar m)) :
    (bind₁ (bit c) z).totalDegree ≤ z.totalDegree := by
  have h : ∀ y, (bit c (p := p) y).totalDegree ≤ 1 := by
    intro y
    unfold bit
    exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun _ _ => by simp [totalDegree_X])
  simpa using Subst.totalDegree_bind₁_le _ h z

variable [Fintype P]

/-- Pull back to the bit variables without changing either filtration. -/
def system (h : RowLaws S) : System p (CodeVar m) V where
  A := S.A
  R := S.R
  ev := S.ev.comp (bind₁ (bit c))
  monoA := S.monoA
  monoR := S.monoR
  sub := S.sub
  raiseA := by
    intro i j f v hdeg hv
    exact S.raiseA ((degree c f).trans hdeg) hv
  raiseR := by
    intro i j f v hdeg hv
    exact S.raiseR ((degree c f).trans hdeg) hv
  cube := cube_hom _ (by intro y; simp only [AlgHom.comp_apply, bind₁_X_right]; exact idem c h y)

omit [Fintype P] in
lemma pick_disagree (h : RowLaws S) (i : P) (x : H)
    (a : Fin (m i) → Fin 2) (b : Fin (m i)) (hne : c i x b ≠ a b) :
    S.ev (X (i,x) * bind₁ (bit c) (litVal p (codeLit i a b))) = S.ev (X (i,x)) := by
  unfold litVal codeLit
  by_cases ha : a b = 0
  · have hc : c i x b = 1 := (BitPHP.fin2_one_iff _).mpr (ha ▸ hne)
    simp only [ha, decide_true, ite_true, bind₁_X_right]
    rw [pick c h, ite_eq_left hc]
  · have hc : c i x b ≠ 1 := by rwa [← (BitPHP.fin2_one_iff _).mpr ha]
    have hd : decide (a b = 0) = false := by simp [ha]
    simp only [hd, Bool.false_eq_true, ite_false, map_sub, map_one, bind₁_X_right]
    rw [mul_sub, mul_one, map_sub, pick c h, ite_eq_right hc, sub_zero]

/-- After testing all disagreements, the sum over the fiber of a acts as
the identity modulo the next level of relations.  The fiber may be empty. -/
lemma concentrate (h : RowLaws S) (i : P) (a : Fin (m i) → Fin 2)
    (u : ℕ) (v : V) (hv : v ∈ S.A 0) (z : Poly p (CodeVar m)) (hz : z.totalDegree ≤ u)
    (hl : ∀ l ∈ forbidWord i a, (system c h).ev (z * litVal p l) v ∈ S.R (2*u)) :
    (∑ x ∈ univ.filter (fun x => c i x = a), S.ev (X (i,x)) ((system c h).ev z v)) -
      (system c h).ev z v ∈ S.R (2*u+1) := by
  let w := (system c h).ev z v
  have hw : w ∈ S.A u := by
    have hm := (system c h).raiseA hz hv
    rw [zero_add] at hm
    exact hm
  have htotal := h.row i u w hw
  rw [map_sub, map_sum, map_one, LinearMap.sub_apply, LinearMap.sum_apply,
      Module.End.one_apply] at htotal
  have hrest : (∑ x ∈ univ.filter (fun x => ¬ c i x = a), S.ev (X (i,x)) w)
      ∈ S.R (2*u+1) := by
    refine Submodule.sum_mem _ fun x hx => ?_
    obtain ⟨b,hb⟩ := Function.ne_iff.mp (mem_filter.mp hx).2
    have ht := S.raiseR (f := X (i,x)) (j := 1) (by simp [totalDegree_X])
      (hl _ (mem_image_of_mem (codeLit i a) (mem_univ b)))
    change S.ev (X (i,x)) (S.ev (bind₁ (bit c) (z * litVal p (codeLit i a b))) v)
        ∈ S.R (2*u+1) at ht
    rw [map_mul, mul_comm (bind₁ (bit c) z), ← Module.End.mul_apply, ← map_mul, ← mul_assoc,
      map_mul S.ev, pick_disagree c h _ _ _ _ hb, Module.End.mul_apply] at ht
    exact ht
  rw [← sum_filter_add_sum_filter_not univ (fun x => c i x = a),
      add_comm (∑ x ∈ univ.filter (fun x => c i x = a), S.ev (X (i,x)) w),
      add_sub_assoc] at htotal
  exact (Submodule.add_mem_iff_right _ hrest).mp
    (S.monoR (by omega : u+1 ≤ 2*u+1) htotal)

/-- The fiber of a valid word consists of just the encoded hole. -/
lemma at_hole (h : RowLaws S) (i : P) (x : H)
    (u : ℕ) (v : V) (hv : v ∈ S.A 0) (z : Poly p (CodeVar m)) (hz : z.totalDegree ≤ u)
    (hl : ∀ l ∈ forbidWord i (c i x), (system c h).ev (z * litVal p l) v ∈ S.R (2*u)) :
    S.ev (X (i,x)) ((system c h).ev z v) - (system c h).ev z v ∈ S.R (2*u+1) := by
  have he := concentrate c h i (c i x) u v hv z hz hl
  simpa only [sum_filter, (c i).injective.eq_iff, sum_ite_eq', mem_univ, ite_true] using he

theorem input (h : RowLaws S) : (system c h).Input (codedPHP c) := by
  rintro C (⟨i,a,ha,rfl⟩ | ⟨i,j,x,hij,rfl⟩) u hu v hv z hz hl
  · have he := concentrate c h i a u v hv z hz hl
    simp only [sum_filter, ha, ite_false, sum_const_zero, zero_sub,
      Submodule.neg_mem_iff] at he
    exact S.monoR (by omega : 2*u+1 ≤ 4*u) he
  · have h1 := at_hole c h i x u v hv z hz (fun l hm => hl l (mem_union_left _ hm))
    have h2 := at_hole c h j x u v hv z hz (fun l hm => hl l (mem_union_right _ hm))
    have h3 := S.raiseR (f := X (i,x)) (j := 1) (by simp [totalDegree_X]) h2
    rw [map_sub, ← Module.End.mul_apply, ← map_mul, h.coll i j _ hij,
      LinearMap.zero_apply, zero_sub, Submodule.neg_mem_iff] at h3
    have h4 := (Submodule.sub_mem_iff_right _ h3).mp
      (S.monoR (show 2*u+1 ≤ 2*u+1+1 by omega) h1)
    exact S.monoR (show 2*u+1+1 ≤ 4*u by omega) h4

end RowCode

/-- Realize any subfamily on the same matching spaces as for unary inputs. -/
theorem board_coded (p : ℕ) [Fact p.Prime] (n b K k : ℕ) [Fintype P] [Fintype H]
    (hkn : k*n ≤ Fintype.card H) (hB : Fintype.card P ≤ Fintype.card H + k*b)
    (c : RowCode m H) {F : CNF (CodeVar m)} (hF : F ⊆ codedPHP c) :
    ∃ E : System p (CodeVar m) (Alg (ZMod p) (n+b) n),
      (∀ s, E.A s = A (ZMod p) (K+s)) ∧
      (∀ s, E.R s = R (ZMod p) (K+s)) ∧ E.Input F := by
  obtain ⟨S,hA,hR,h⟩ := board_rows p n b K k P H hkn hB
  exact ⟨c.system h, hA, hR, fun C hC => c.input h C (hF hC)⟩

variable {d r N B : ℕ}

/-- For B positive, one initial copy and floor((B-1)/b) extra copies suffice.
This also gives the tight cost when the surplus is one. -/
theorem coded_of_subset (hd : 1 ≤ d)
    (hN : tightCost p d r + (B-1)*unitCost p d r ≤ N)
    {m : Fin (N+B) → ℕ} (c : RowCode m (Fin N))
    {F : CNF (CodeVar m)} (hF : F ⊆ codedPHP c)
    (l : ModTree.Script p (CodeVar m)) (hdep : ModTree.depth l ≤ d)
    (href : ModTree.Refutes F l) : 2^r < ModTree.size l := by
  obtain ⟨b,n,K,hb,hn,hu,_,hl⟩ := cert p d r hd
  let k := (B-1) / b + 1
  have hk : B ≤ k*b := by
    have := Nat.mod_lt (B-1) (show 0 < b from hb)
    have := Nat.div_add_mod (B-1) b
    unfold k
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((B-1)/b)]
    omega
  have hf : k*n ≤ N := by
    calc
      k*n = n + (B-1)/b*n := by unfold k; ring
      _ ≤ tightCost p d r + (B-1)/b*(b*unitCost p d r) :=
        Nat.add_le_add hn (Nat.mul_le_mul_left _ hu)
      _ ≤ tightCost p d r + (B-1)*unitCost p d r := by
        rw [← Nat.mul_assoc]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.div_mul_le_self (B-1) b)) _
      _ ≤ N := hN
  exact hl (board_coded p n b K k (by simpa using hf) (by simpa using hk) c hF) l hdep href

/-- Finite script bound for arbitrary row codes, with no cost for their widths. -/
theorem coded (hd : 1 ≤ d)
    (hN : tightCost p d r + B*unitCost p d r ≤ N)
    {m : Fin (N+B) → ℕ} (c : RowCode m (Fin N))
    (l : ModTree.Script p (CodeVar m)) (hdep : ModTree.depth l ≤ d)
    (href : ModTree.Refutes (codedPHP c) l) : 2^r < ModTree.size l := by
  have hf := (Nat.add_le_add_left
    (Nat.mul_le_mul_right (unitCost p d r) (Nat.sub_le B 1)) (tightCost p d r)).trans hN
  exact coded_of_subset hd hf c (Set.Subset.refl _) l hdep href

/-- The one-extra-pigeon formula needs only the first board. -/
theorem coded_tight (hd : 1 ≤ d) (hN : tightCost p d r ≤ N)
    {m : Fin (N+1) → ℕ} (c : RowCode m (Fin N))
    (l : ModTree.Script p (CodeVar m)) (hdep : ModTree.depth l ≤ d)
    (href : ModTree.Refutes (codedPHP c) l) : 2^r < ModTree.size l := by
  exact coded_of_subset (B := 1) hd (by simpa using hN) c (Set.Subset.refl _) l hdep href

end TheoremP.Graded
