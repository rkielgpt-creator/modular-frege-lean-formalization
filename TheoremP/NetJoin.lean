module

public import TheoremP.NetDegree

@[expose] public section
/-! Upper and least equations on actual depth-two child sets. -/
noncomputable section
namespace TheoremP.Mobius.NetData
open Finset Classical ModFrege MvPolynomial Graded Graded.LocalGate Matching RankApprox Common
variable {p d a c m l n b k r M t h κ Δ η D : ℕ} {σ ι : Type} {G : Net p σ ι d}
  [Fact p.Prime] {B : ι → Poly p σ} {S : System p σ (Space p n b)}
  {x : E (n+b) n → σ} {f : ι → Fn p (n+b) n}
  {W Y T : Submodule (ZMod p) (Space p n b)}
  {g : σ → Bool → Mark a c} {τ : Restriction a c m l} {ρ : Restriction m l (n+b) n}
  {H : ι → Finset (Vtx (n+b) n)}

def first (G : Net p σ ι d) (x : E (n+b) n → σ) (k : ℕ) (f : ι → Fn p (n+b) n)
    (i : ι) := if G.depth i = 0 then 0 else bottom x k (f i)

lemma first_zero (i : ι) (hi : G.depth i = 0) : first G x k f i = 0 := by simp [first,hi]

lemma first_good (i : ι) : Good (first G x k f i) (mu p k) := by
  rw [first]
  split
  · exact ⟨by simp,by simp [Boolean]⟩
  · exact ⟨(bottom_degree _ _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)),
      bottom_boolean _ _ _⟩

lemma odd_value (v : Values G (first G x k f) B) {i j : ι} (hj : j ∈ odd G i) :
    B j = rename x (output k (f (base G j))) := by
  obtain ⟨hq,hpos,s,e⟩ := (mem_filter.mp hj).2
  have he : B j = flip (sign G j) (B (base G j)) := (stem_spec G j).value B v.neg
  rw [he,hq,v.dis e,first,ite_eq_right hpos.ne']
  simp [flip,bottom]

variable [Fintype ι] [LinearOrder ι]
lemma rest_join (v : Values G (first G x k f) B)
    (atom : Atoms g τ ρ S x) (sel : Selected G g τ ρ k H f)
    (sh : Shared S x W T k h f (odd G) (base G))
    {i : ι} {s : Finset ι} (e : G.atGate i = .dis s) (hi : G.depth i ≤ 2)
    {u : Space p n b} (hu : u ∈ T) :
    ∀ j ∈ rest G i, JoinLaw S (2*mu p k) (expand G j) B (B j) u := by
  intro j hj
  obtain ⟨hj,hn⟩ := mem_filter.mp hj
  rw [children_dis G e] at hj
  have h1 : G.depth j ≤ 1 := by have := G.lowerOr e _ hj; omega
  rw [expand]
  split
  · next hor =>
    have hq : sign G j = false := Bool.eq_false_iff.mpr fun he => hn ⟨he,hor⟩
    obtain ⟨hpos,y,hy⟩ := hor
    have he : B j = flip (sign G j) (B (base G j)) := (stem_spec G j).value B v.neg
    rw [he,hq,v.dis hy,first,ite_eq_right hpos.ne',children_dis G hy]
    exact name_join v first_zero atom sel sh.board (sh.start hu) hy
      ((stem_spec G j).lower.trans h1) (sh.individual u hu _)
  · next h =>
    exact LocalGate.singleton _ (deg_one v first_zero j h1 le_rfl (fun he => (h he).elim)).2

def Charge (S : System p σ (Space p n b)) (W T : Submodule (ZMod p) (Space p n b))
    (t bound Δ : ℕ) (s : Finset ι) (B : ι → Poly p σ) (y : Poly p σ) :=
  ∃ C, (∀ u ∈ T, u ∈ C → JoinLaw S Δ s B y u) ∧ 4^t * gap W C ≤ bound

theorem choose_two (v : Values G (first G x k f) B)
    (atom : Atoms g τ ρ S x) (sel : Selected G g τ ρ k H f)
    (sh : Shared S x W T k h f (odd G) (base G))
    (hc : Control S D η h κ) (win : GoodWindow S D η h W Y)
    (hs : Fintype.card ι ≤ 2^r) (ht : t = 6*(r+1)) (ha : p-1 ≤ η)
    (hroom : t*(p-1)*(p-1)+(p-1)+η ≤ D)
    (fit : 8*mu p k+2*(rate p t*(p-1)) ≤ Δ)
    {i : ι} {s : Finset ι} (e : G.atGate i = .dis s) (hi : G.depth i ≤ 2) :
    ∃ y, Good y (mu p k+rate p t*(p-1)) ∧
      Charge S W T t (limitCost r (Module.finrank (ZMod p) W) κ) Δ s B y := by
  have hd := flat_degree v first_zero i hi e
  obtain ⟨A,C,hA,ba,law,hcost⟩ := ordinary hc win ha hd (show 1 ≤ t by omega)
    le_rfl hroom
  have hz := Nat.le_mul_of_pos_left (p-1) (positive (show 1 ≤ t by omega) p)
  let U := unionPoly x k (odd G i) (fun j => f (base G j))
  let y := 1-(1-U)*(1-A)
  have main (u) (hu : u ∈ T) (hC : u ∈ C) :
      y.totalDegree ≤ mu p k + rate p t*(p-1) ∧ Boolean y ∧ JoinLaw S Δ s B y u := by
    rw [← partition G e]
    exact sh.board.edge.depth_two (I:=odd G i) (F:=fun j => f (base G j))
      (fun _ hj => odd_value v hj) (fun _ _ => sh.bit _)
      (fun _ _ => sh.individual _ hu _) (fun _ _ => sh.prefixes _ hu i _)
      (w:=flat G i) rfl (rest_join v atom sel sh e hi hu)
      (fun j hj => (hd j hj).trans hz) hA (law u hC) ba fit
  have hzero := main 0 T.zero_mem C.zero_mem
  refine ⟨y,⟨hzero.1,hzero.2.1⟩,C,fun u hu hC => (main u hu hC).2.2,hcost.trans ?_⟩
  have hcard := (card_le_univ (flat G i)).trans hs
  rw [limitCost,← ht]
  have hpow : ((flat G i).card+1)^3 ≤ (2^r+1)^4 :=
    (Nat.pow_le_pow_left (Nat.add_le_add_right hcard 1) 3).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  gcongr

end TheoremP.Mobius.NetData
