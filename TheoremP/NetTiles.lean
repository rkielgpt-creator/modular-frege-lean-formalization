module

public import TheoremP.NetSigned

@[expose] public section
/-! Reading all tile types on the smaller repeated board. -/
noncomputable section
namespace TheoremP.Mobius.NetData
open Finset Classical MvPolynomial ModFrege Graded Matching Common
variable {p a m n b k r K : ℕ} [Fact p.Prime] {σ P Q : Type}
  {τ : Last a m b} {ρ : Last m n b}
  {S : System p σ (Space p n b)} {x : E (n+b) n → σ} {z : Poly p σ}

def tileMark (u : TileIndex k (a+b) r) (v : TileIndex k a r) (q : Bool) : Mark (a+b) a :=
  match u,v with
  | .inl (g,i),.inl (h,j) => if g = h then pairMark (i,j) q else fixed q
  | .inr i,.inr j => if i = j then fixed (!q) else fixed q
  | _,_ => fixed q

lemma same_copy (R : Last a n b) (hr : R = together τ ρ)
    (hx : EdgeMap S x) (g : Fin k) (i : Fin (a+b)) (j : Fin a) (q : Bool)
    (he : S.ev z = tileOp p (retile (r:=r) R (splitRow R) (.inl (g,i)))
      (retile R (splitCol R) (.inl (g,j)))) :
    Reads τ ρ S x (flip q z) (pairMark (i,j) q) := by
  obtain ⟨i,rfl⟩ := (splitRow R).surjective i
  cases i with
  | inl i =>
    apply free_row R i j q _ hr
    rw [he,retile_free]
    obtain ⟨j,rfl⟩ := (splitCol R).surjective j
    cases j with
    | inl j =>
      have h : R.residual {R.edge (i,j)} = {(i,j)} := by
        ext
        simp [Restriction.residual,R.edge.injective.eq_iff]
      rw [retile_free,tileOp,ite_eq_left rfl]
      change xmul (ZMod p) (i,j) = S.ev (rename x (substar (R.residual {R.edge (i,j)})))
      rw [h,substar,sum_singleton,rename_X,hx]
    | inr w =>
      have h : R.residual {(R.row i,w.val.2)} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun u hu => (R.separate w.property u).2
          (congrArg Prod.snd (mem_singleton.mp (mem_preimage.mp hu))).symm
      rw [retile_fixed]
      change 0 = S.ev (rename x (substar (R.residual {(R.row i,w.val.2)})))
      simp [h,substar]
  | inr w =>
    apply fixed_row R (w.val.1,j) w rfl q _ hr
    rw [he,retile_fixed]
    obtain ⟨j,rfl⟩ := (splitCol R).surjective j
    cases j with
    | inl j =>
      rw [retile_free]
      exact (ite_eq_right (show (splitCol R) (.inl j) ≠ w.val.2 from
        fun h => (R.col_free j _ w.property) h.symm)).symm
    | inr f =>
      rw [retile_fixed]
      have h : f.val.2 = w.val.2 ↔ w = f := by
        exact ⟨fun h => Subtype.ext (Prod.ext
          ((R.valid _ w.property _ f.property).mpr h.symm) h.symm), by rintro rfl; rfl⟩
      change tileOp p _ _ = if f.val.2 = w.val.2 then 1 else 0
      simp [tileOp,h]

lemma tile_reads (R : Last a n b) (hr : R = together τ ρ)
    (hx : EdgeMap S x) (u : TileIndex k (a+b) r) (v : TileIndex k a r) (q : Bool)
    (he : S.ev z = tileOp p (retile R (splitRow R) u) (retile R (splitCol R) v)) :
    Reads τ ρ S x (flip q z) (tileMark u v q) := by
  rcases u with ⟨g,i⟩|c <;> rcases v with ⟨h,j⟩|d
  · simp only [tileMark]
    split
    · next e => subst h; exact same_copy R hr hx _ _ _ _ he
    · next hne =>
      apply constant_read false q
      obtain ⟨i,rfl⟩ := (splitRow R).surjective i
      obtain ⟨j,rfl⟩ := (splitCol R).surjective j
      cases i <;> cases j <;> simp [he,retile_fixed,retile_free,tileOp,hne]
  · apply constant_read false q
    obtain ⟨i,rfl⟩ := (splitRow R).surjective i
    cases i <;> simp [he,retile_fixed,retile_free,retile_old,tileOp]
  · apply constant_read false q
    obtain ⟨j,rfl⟩ := (splitCol R).surjective j
    cases j <;> simp [he,retile_fixed,retile_free,retile_old,tileOp]
  · simp only [tileMark]
    split
    · next e => subst d; apply constant_read true q; simp [he,retile_old,tileOp]
    · next hne => apply constant_read false q; simp [he,retile_old,tileOp,hne]

variable [Fintype P] [Fintype Q]

theorem tiled_system (p : ℕ) [Fact p.Prime] (K : ℕ)
    (fp : P ↪ TileIndex k (a+b) r) (fh : Q ≃ TileIndex k a r)
    (g : Fin k) (hp : ∀ i, ∃ u, fp u = .inl (g,i))
    (τ : Last a m b) (ρ : Last m n b) :
    ∃ (S : System p (P × Q) (Space p n b)) (x : E (n+b) n → P × Q),
      EdgeMap S x ∧ (∀ s, S.A s = A (ZMod p) (K+s)) ∧
      (∀ s, S.R s = Matching.R (ZMod p) (K+s)) ∧
      Atoms (fun y => tileMark (fp y.1) (fh y.2)) τ ρ S x ∧ RowLaws S := by
  let R := together τ ρ
  let pr := fp.trans (retile R (splitRow R)).toEmbedding
  let ch := fh.trans (retile R (splitCol R))
  let S := packed pr ch p K
  choose u hu using hp
  let x : E (n+b) n → P × Q := fun e =>
    (u (splitRow R (.inl e.1)),fh.symm (.inl (g,splitCol R (.inl e.2))))
  have hx : EdgeMap S x := by
    intro e
    unfold S x
    rw [packed_X]
    simp [pr,ch,hu,retile_free,tileOp]
  refine ⟨S,x,hx,fun _ => rfl,fun _ => rfl,?_,packed_laws pr ch⟩
  rintro ⟨i,j⟩ q
  exact tile_reads R rfl hx (fp i) (fh j) q (packed_X pr ch i j)

end TheoremP.Mobius.NetData
