module

public import TheoremP.GradedSystem
public import TheoremP.OntoEval
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

/-!
# Filtered matching systems on repeated rectangular boards

Use the uncompressed algebra map for partial matchings.  Reuse a single
rectangle on every copy, with reserved pigeon-hole pairs for the remainder.
Only a pigeon embedding is needed for the functional formula.  In the onto
case the embedding is a bijection.
-/

noncomputable section
namespace TheoremP.Graded
open ModFrege RankApprox MvPolynomial Module Classical Matching Finset

variable {p : ℕ} [Fact p.Prime] {V σ : Type} [AddCommGroup V] [Module (ZMod p) V]

def boardSystem (p K : ℕ) [Fact p.Prime] [Fintype σ] {m n : ℕ}
    (g : σ → Option (Finset (E m n))) (hg : Unary g) :
    System p σ (Alg (ZMod p) m n) where
  A i := A (ZMod p) (K+i)
  R i := R (ZMod p) (K+i)
  ev := Φ g
  monoA := fun _ _ h => A_mono (Nat.add_le_add_left h _)
  monoR := fun _ _ h => R_mono (Nat.add_le_add_left h _)
  sub _ := R_le_A _
  raiseA := by
    intro i j f v h hv
    rw [← Nat.add_assoc]
    exact ((Raises.mono (Φ_raises hg f) h) (K+i) v).1 hv
  raiseR := by
    intro i j f v h hv
    rw [← Nat.add_assoc]
    exact ((Raises.mono (Φ_raises hg f) h) (K+i) v).2 hv
  cube := Φ_cube g

/-- The exact collision laws and filtered row equation used for both encodings. -/
structure RowLaws {P H : Type} [Fintype H] (S : System p (P × H) V) : Prop where
  coll : ∀ i i' a, i ≠ i' → S.ev (X (i,a) * X (i',a)) = 0
  func : ∀ i a a', a ≠ a' → S.ev (X (i,a) * X (i,a')) = 0
  row : ∀ i, ∀ s, ∀ v ∈ S.A s, S.ev ((∑ a : H, X (i,a)) - 1) v ∈ S.R (s+1)

section Clauses
variable {P H : Type} [Fintype H] {S : System p (P × H) V}

omit [Fintype H] in
lemma input_pos {ι : Type} [Fintype ι] (f : ι → P × H)
    (ht : ∀ s, ∀ v ∈ S.A s, S.ev ((∑ i, X (f i)) - 1) v ∈ S.R (s+1))
    (u : ℕ) (hu : 1 ≤ u) (v : V) (hv : v ∈ S.A 0)
    (z : Poly p (P × H)) (hz : z.totalDegree ≤ u)
    (hl : ∀ l ∈ posClause (univ.image f), S.ev (z * litVal p l) v ∈ S.R (2*u)) :
    S.ev z v ∈ S.R (4*u) := by
  have he := S.raiseA hz hv
  rw [zero_add] at he
  have hd := ht _ _ he
  rw [map_sub, map_one, map_sum, LinearMap.sub_apply, Module.End.one_apply,
    LinearMap.sum_apply] at hd
  have hx : (∑ i, S.ev (X (f i)) (S.ev z v)) ∈ S.R (2*u) := by
    refine Submodule.sum_mem _ fun i _ => ?_
    have h := hl (f i, true)
      (by simp [posClause])
    simp only [litVal, ite_true, mul_comm z, map_mul, Module.End.mul_apply] at h
    exact h
  exact S.monoR (show 2*u ≤ 4*u by omega)
    ((Submodule.sub_mem_iff_right _ hx).mp (S.monoR (by omega) hd))

omit [Fintype H] in
lemma input_neg {x y : P × H} (hxy : S.ev (X x * X y) = 0)
    (u : ℕ) (hu : 1 ≤ u) (v : V) (_hv : v ∈ S.A 0)
    (z : Poly p (P × H)) (_hz : z.totalDegree ≤ u)
    (hl : ∀ l ∈ negPairT x y, S.ev (z * litVal p l) v ∈ S.R (2*u)) :
    S.ev z v ∈ S.R (4*u) := by
  have hx := hl (x,false) (by simp [negPairT])
  have hy := hl (y,false) (by simp [negPairT])
  simp only [litVal, Bool.false_eq_true, ite_false] at hx hy
  have hmul := S.raiseR (f := X x) (j := 1) (by simp [totalDegree_X]) hy
  rw [← Module.End.mul_apply, ← map_mul,
      show X x * (z * (1-X y)) = z * X x - z * (X x * X y) by ring,
      map_sub, map_mul S.ev z (X x * X y), hxy, mul_zero, sub_zero] at hmul
  rw [mul_sub, mul_one, map_sub, LinearMap.sub_apply] at hx
  have h := Submodule.add_mem _ (S.monoR (show 2*u ≤ 2*u+1 by omega) hx) hmul
  rw [sub_add_cancel] at h
  exact S.monoR (by omega) h

theorem RowLaws.input (h : RowLaws S) : S.Input (FPHPT P H) := by
  rintro C ((⟨i,rfl⟩ | ⟨i,i',a,hi,rfl⟩) | ⟨i,a,a',ha,rfl⟩)
  · exact input_pos (fun a => (i,a)) (h.row i)
  · exact input_neg (h.coll i i' a hi)
  · exact input_neg (h.func i a a' ha)

theorem RowLaws.input_onto [Fintype P] (h : RowLaws S)
    (hc : ∀ a, ∀ s, ∀ v ∈ S.A s, S.ev ((∑ i : P, X (i,a)) - 1) v ∈ S.R (s+1)) :
    S.Input (ontoFPHP P H) := by
  rintro C (((⟨i,rfl⟩ | ⟨i,i',a,hi,-,-,rfl⟩) | ⟨i,a,a',ha,-,-,rfl⟩) | ⟨a,rfl⟩)
  · simp only [filter_true_of_mem (fun _ _ => trivial)]
    exact input_pos (fun a => (i,a)) (h.row i)
  · exact input_neg (h.coll i i' a hi)
  · exact input_neg (h.func i a a' ha)
  · simp only [filter_true_of_mem (fun _ _ => trivial)]
    exact input_pos (fun i => (i,a)) (hc a)
end Clauses

section Packing

abbrev TileIndex (k n r : ℕ) := (Fin k × Fin n) ⊕ Fin r
variable {n b K k r : ℕ} {P H : Type} [Fintype P] [Fintype H]
variable (fp : P ↪ TileIndex k (n+b) r) (fh : H ≃ TileIndex k n r)

def tile : TileIndex k (n+b) r → TileIndex k n r → Option (Finset (E (n+b) n))
  | .inl (g,i), .inl (h,a) => if g = h then some {(i,a)} else none
  | .inr x, .inr y => if x = y then some ∅ else none
  | _, _ => none

def pack (x : P × H) : Option (Finset (E (n+b) n)) := tile (fp x.1) (fh x.2)

omit [Fintype P] [Fintype H] in
lemma pack_unary : Unary (pack fp fh) := by
  intro x G hG
  unfold pack at hG
  rcases hi : fp x.1 with ⟨g,i⟩ | u <;> rcases ha : fh x.2 with ⟨h,a⟩ | v <;>
    rw [hi,ha] at hG <;> simp only [tile] at hG <;>
    (try split_ifs at hG) <;> cases hG <;> simp

def packed (p : ℕ) [Fact p.Prime] (K : ℕ) : System p (P × H) (Alg (ZMod p) (n+b) n) :=
  boardSystem p K (pack fp fh) (pack_unary fp fh)

def tileOp (p : ℕ) [Fact p.Prime] (i : TileIndex k (n+b) r) (a : TileIndex k n r) :
    Module.End (ZMod p) (Alg (ZMod p) (n+b) n) :=
  match i,a with
  | .inl (g,i), .inl (h,a) => if g = h then xmul (ZMod p) (i,a) else 0
  | .inr x, .inr y => if x = y then 1 else 0
  | _, _ => 0

lemma packed_X (i : P) (a : H) :
    (packed fp fh p K).ev (X (i,a)) = tileOp p (fp i) (fh a) := by
  change Φ (K := ZMod p) (pack fp fh) (X (i,a)) = _
  rw [Φ_X]
  have hp : pack fp fh (i,a) = tile (fp i) (fh a) := rfl
  rcases hi : fp i with ⟨g,u⟩ | x <;> rcases ha : fh a with ⟨h,c⟩ | y <;>
    rw [hi,ha] at hp <;> simp only [tile,tileOp] at hp ⊢ <;> (try split_ifs at hp ⊢) <;>
    first | exact opT_none (mem_singleton_self _) hp
          | rw [opT_some hp, mulSet_singleton]
          | rw [opT_some hp, mulSet_empty]; rfl

lemma tile_coll (i i' : TileIndex k (n+b) r) (a : TileIndex k n r) (hi : i ≠ i') :
    tileOp p i a * tileOp p i' a = 0 := by
  rcases i with ⟨g,i⟩ | x <;> rcases i' with ⟨g',i'⟩ | x' <;> rcases a with ⟨h,a⟩ | y <;>
    simp only [tileOp]
  · split_ifs with h1 h2
    · subst g g'
      have hne : i ≠ i' := fun e => hi (by rw [e])
      rw [← mulSet_singleton, ← mulSet_singleton, Module.End.mul_eq_comp, mulSet_union]
      exact mulSet_conflict (e := (i,a)) (f := (i',a)) (by simp) (by simp)
        (by simp [hne]) (Or.inr rfl)
    all_goals simp
  all_goals (try split_ifs) <;> first | (exfalso; apply hi; simp_all; done) | simp

lemma tile_func (i : TileIndex k (n+b) r) (a a' : TileIndex k n r) (ha : a ≠ a') :
    tileOp p i a * tileOp p i a' = 0 := by
  rcases i with ⟨g,i⟩ | x <;> rcases a with ⟨h,a⟩ | y <;> rcases a' with ⟨h',a'⟩ | y' <;>
    simp only [tileOp]
  · split_ifs with h1 h2
    · subst h h'
      have hne : a ≠ a' := fun e => ha (by rw [e])
      rw [← mulSet_singleton, ← mulSet_singleton, Module.End.mul_eq_comp, mulSet_union]
      exact mulSet_conflict (e := (i,a)) (f := (i,a')) (by simp) (by simp)
        (by simp [hne]) (Or.inl rfl)
    all_goals simp
  all_goals (try split_ifs) <;> first | (exfalso; apply ha; simp_all; done) | simp

lemma tile_sum_row (i : TileIndex k (n+b) r) {s : ℕ} {v : Alg (ZMod p) (n+b) n}
    (hv : v ∈ A (ZMod p) s) :
    ((∑ a : TileIndex k n r, tileOp p i a) - 1 : Module.End _ _) v ∈ R (ZMod p) (s+1) := by
  rcases i with ⟨g,i⟩ | x
  · have he : (∑ a : TileIndex k n r, tileOp p (.inl (g,i)) a) =
        (∑ e ∈ edgesAt (.inl i : Vtx (n+b) n), xmul (ZMod p) e) := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type,
        Functional.Blocks.sum_edgesAt_row]
      simp [tileOp]
    rw [he, LinearMap.sub_apply, Module.End.one_apply]
    exact sum_xmul_sub_mem_R _ hv
  · rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [tileOp]

lemma tile_sum_col (a : TileIndex k n r) {s : ℕ} {v : Alg (ZMod p) (n+b) n}
    (hv : v ∈ A (ZMod p) s) :
    ((∑ i : TileIndex k (n+b) r, tileOp p i a) - 1 : Module.End _ _) v ∈ R (ZMod p) (s+1) := by
  rcases a with ⟨g,a⟩ | x
  · have he : (∑ i : TileIndex k (n+b) r, tileOp p i (.inl (g,a))) =
        (∑ e ∈ edgesAt (.inr a : Vtx (n+b) n), xmul (ZMod p) e) := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type,
        Functional.Blocks.sum_edgesAt_col]
      simp [tileOp]
    rw [he, LinearMap.sub_apply, Module.End.one_apply]
    exact sum_xmul_sub_mem_R _ hv
  · rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [tileOp]

lemma packed_laws : RowLaws (packed fp fh p K) := by
  constructor
  · intro i i' a h
    rw [map_mul, packed_X, packed_X]
    exact tile_coll _ _ _ (fp.injective.ne h)
  · intro i a a' h
    rw [map_mul, packed_X, packed_X]
    exact tile_func _ _ _ (fh.injective.ne h)
  · intro i s v hv
    rw [map_sub, map_sum, map_one]
    simp only [packed_X]
    rw [Equiv.sum_comp fh (tileOp p (fp i))]
    exact tile_sum_row _ hv

lemma packed_onto (ep : P ≃ TileIndex k (n+b) r) :
    (packed ep.toEmbedding fh p K).Input (ontoFPHP P H) := by
  apply RowLaws.input_onto (packed_laws _ _)
  intro a s v hv
  rw [map_sub, map_sum, map_one]
  simp only [packed_X, Equiv.coe_toEmbedding]
  rw [Equiv.sum_comp ep (fun i => tileOp p i (fh a))]
  exact tile_sum_col _ hv

end Packing

theorem board_rows (p : ℕ) [Fact p.Prime] (n b K k : ℕ)
    (P H : Type) [Fintype P] [Fintype H]
    (hkn : k*n ≤ Fintype.card H) (hB : Fintype.card P ≤ Fintype.card H + k*b) :
    ∃ S : System p (P × H) (Alg (ZMod p) (n+b) n),
      (∀ s, S.A s = A (ZMod p) (K+s)) ∧
      (∀ s, S.R s = R (ZMod p) (K+s)) ∧ RowLaws S := by
  let r := Fintype.card H - k*n
  let fh : H ≃ TileIndex k n r :=
    Fintype.equivOfCardEq (by simp [TileIndex,r]; omega)
  obtain ⟨fp⟩ : Nonempty (P ↪ TileIndex k (n+b) r) :=
    Function.Embedding.nonempty_of_card_le (by simp [TileIndex,r,Nat.mul_add]; omega)
  exact ⟨packed fp fh p K, fun _ => rfl, fun _ => rfl, packed_laws fp fh⟩

theorem board_fphp (p : ℕ) [Fact p.Prime] (n b K k N B : ℕ)
    (hkn : k*n ≤ N) (hB : B ≤ k*b)
    {F : CNF (Fin (N+B) × Fin N)} (hF : F ⊆ FPHPT (Fin (N+B)) (Fin N)) :
    ∃ S : System p (Fin (N+B) × Fin N) (Alg (ZMod p) (n+b) n),
      (∀ s, S.A s = A (ZMod p) (K+s)) ∧
      (∀ s, S.R s = R (ZMod p) (K+s)) ∧ S.Input F := by
  obtain ⟨S,hA,hR,h⟩ := board_rows p n b K k (Fin (N+B)) (Fin N)
    (by simpa using hkn) (by simpa using hB)
  exact ⟨S,hA,hR,fun C hC => h.input C (hF hC)⟩

theorem board_onto (p : ℕ) [Fact p.Prime] (n b K k N B : ℕ)
    (hkn : k*n ≤ N) (hB : B = k*b)
    {F : CNF (Fin (N+B) × Fin N)} (hF : F ⊆ ontoFPHP (Fin (N+B)) (Fin N)) :
    ∃ S : System p (Fin (N+B) × Fin N) (Alg (ZMod p) (n+b) n),
      (∀ s, S.A s = A (ZMod p) (K+s)) ∧
      (∀ s, S.R s = R (ZMod p) (K+s)) ∧ S.Input F := by
  let r := N - k*n
  let fh : Fin N ≃ TileIndex k n r :=
    Fintype.equivOfCardEq (by simp [TileIndex,r]; omega)
  let fp : Fin (N+B) ≃ TileIndex k (n+b) r :=
    Fintype.equivOfCardEq (by simp [TileIndex,r,Nat.mul_add]; omega)
  exact ⟨packed fp.toEmbedding fh p K, fun _ => rfl, fun _ => rfl,
    fun C hC => packed_onto fh fp C (hF hC)⟩

end TheoremP.Graded
