module

public import TheoremP.GradedZero

@[expose] public section
noncomputable section
namespace TheoremP.Graded
open RankApprox ModFrege MvPolynomial Module Finset Classical
variable {p : ℕ} [Fact p.Prime] {σ V ι : Type} [AddCommGroup V] [Module (ZMod p) V]
  {d t Δ D : ℕ} {E : System p σ V} {v : V} {G : Net p σ ι d}

structure Witness (M : Assignment G t Δ) (E : System p σ V) (D : ℕ) (v : V) : Prop where
  pos : 1 ≤ Δ
  tpos : 1 ≤ t
  room : 16*Δ ≤ D
  mem : v ∈ E.A 0
  live : v ∉ E.R D
  ok : ∀ i, v ∈ M.Test E i
  reset : ∀ i, ZeroAt E v D (1-M.B i) → ZeroAt E v (2*Δ) (1-M.B i)

namespace Witness
variable {M : Assignment G t Δ} (h : Witness M E D v)
  {s u : Finset ι} {i j k a b : ι}

def TrueAt (M : Assignment G t Δ) (E : System p σ V) (v : V) (i : ι) :=
  ZeroAt E v (2*Δ) (1-M.B i)

lemma dn (M : Assignment G t Δ) (i) : (1-M.B i).totalDegree ≤ Δ := deg_neg (M.deg i)
include h

lemma upper (hi : G.dis i s) (j : ι) (hj : j ∈ s) :
    ZeroAt E v (2*Δ) ((1-M.B i)*M.B j) := by
  rcases hi with hi|rfl
  · have e := h.ok i
    simp only [Assignment.Test,hi,System.Bad,Submodule.mem_iInf] at e
    exact e ⟨j,hj⟩
  rw [mem_singleton.mp hj]
  apply ZeroAt.cube
  intro x hx
  rcases M.bit i x hx with e|e <;> simp [e]

lemma least {z : Poly p σ} {r : ℕ} (hi : G.dis i s)
    (hk : ∀ j ∈ s, ZeroAt E v r (z*M.B j)) :
    ZeroAt E v (r+Δ) (z*M.B i) := by
  rcases hi with hi|rfl
  · obtain ⟨a,c,fit,deg,eq⟩ := M.disj hi
    rw [eq]
    exact ZeroAt.join (fun j => hk _ j.property) deg h.tpos fit c
  exact (hk _ (mem_singleton_self _)).up (by omega)

lemma entail {z : Poly p σ} (hi : G.dis i s) (h1 : TrueAt M E v i)
    (hz : z.totalDegree ≤ 2*Δ)
    (hk : ∀ j ∈ s, ZeroAt E v (3*Δ) (z*M.B j)) :
    ZeroAt E v (4*Δ) z :=
  ((h.least hi hk).up (by omega)).split (ZeroAt.left h1 hz (by omega))

lemma finish {r : ℕ} (le : r ≤ 16*Δ) (hz : ZeroAt E v r (1-M.B i)) :
    TrueAt M E v i := h.reset _ (hz.up (le.trans h.room))

lemma input {F : CNF σ} (inp : E.Input F) {C} (hc : C ∈ F) (hi : G.dis i s)
    (hl : ∀ l ∈ C, ∃ j ∈ s, G.matchLit j l) : TrueAt M E v i := by
  apply h.finish (r:=4*Δ) (by omega)
  refine inp C hc Δ h.pos v h.mem _ (dn M i) ?_
  intro l he
  obtain ⟨j,hj,hm⟩ := hl l he
  have eq : M.B j = litVal p l := by
    unfold Net.matchLit at hm
    unfold litVal
    split at hm
    · next hr => rw [ite_eq_left hr,M.atom hm]
    · next hr => obtain ⟨a,hn,ha⟩ := hm; rw [ite_eq_right hr,M.neg hn,M.atom ha]
  rw [← eq]
  exact h.upper hi j hj

lemma weak (hj : G.dis j s) (he : i ∈ s) (hi : TrueAt M E v i) :
    TrueAt M E v j :=
  h.finish (r:=3*Δ) (by omega) (((h.upper hj _ he).up (by omega)).split
    (ZeroAt.left hi (dn M j) (by omega)))

lemma enlarge (hi : G.dis i s) (hj : G.dis j u) (le : s ⊆ u) (ht : TrueAt M E v i) :
    TrueAt M E v j :=
  h.finish (r:=4*Δ) (by omega) (h.entail hi ht ((dn M j).trans (by omega))
    fun _ hz => (h.upper hj _ (le hz)).up (by omega))

lemma merge (ha : G.dis a s) (hi : G.dis i (insert a u)) (hj : G.dis j (s ∪ u))
    (ht : TrueAt M E v i) : TrueAt M E v j := by
  apply h.finish (r:=4*Δ) (by omega)
  apply h.entail hi ht ((dn M j).trans (by omega))
  intro l hl
  rcases mem_insert.mp hl with rfl|hl
  · exact (h.least ha (fun _ he => h.upper hj _ (mem_union_left _ he))).up (by omega)
  · exact (h.upper hj _ (mem_union_right _ hl)).up (by omega)

lemma nest (ha : G.dis a s) (hi : G.dis i (insert a u)) (hj : G.dis j (s ∪ u))
    (ht : TrueAt M E v j) : TrueAt M E v i := by
  apply h.finish (r:=4*Δ) (by omega)
  apply h.entail hj ht ((dn M i).trans (by omega))
  intro l hl
  rcases mem_union.mp hl with hl|hl
  · have hx := (h.upper hi a (mem_insert_self _ _)).right (M.deg l) (j:=3*Δ) (by omega)
    have hy := (h.upper ha l hl).left (dn M i) (j:=3*Δ) (by omega)
    convert hx.add hy using 1
    ring
  · exact (h.upper hi _ (mem_insert_of_mem hl)).up (by omega)

lemma cut (hn : G.atGate b = .neg a) (hi : G.dis i (insert a s))
    (hj : G.dis j (insert b u)) (hk : G.dis k (s ∪ u))
    (ti : TrueAt M E v i) (tj : TrueAt M E v j) : TrueAt M E v k := by
  let z := 1-M.B k
  have side {a' i' : ι} {s' : Finset ι} (hr : G.dis i' (insert a' s')) (ht : TrueAt M E v i')
      (hs : s' ⊆ s ∪ u) : ZeroAt E v (4*Δ) (z*(1-M.B a')) := by
    refine h.entail hr ht ((deg_mul (dn M k) (dn M a')).trans (by omega)) ?_
    intro l hl
    rcases mem_insert.mp hl with rfl|hl
    · apply ZeroAt.cube
      intro x hx
      rcases M.bit l x hx with e|e <;> simp [e]
    · rw [mul_right_comm]
      exact (h.upper hk l (hs hl)).right (dn M a') (by omega)
  have hx := side hi ti (fun _ he => mem_union_left _ he)
  have hy := side hj tj (fun _ he => mem_union_right _ he)
  rw [M.neg hn,sub_sub_cancel] at hy
  exact h.finish (by omega) (hy.split hx)

lemma em (hn : G.atGate j = .neg i) (hk : G.dis k {i,j}) : TrueAt M E v k := by
  have hx := h.upper hk _ (mem_insert_self _ _)
  have hy := h.upper hk j (by simp)
  rw [M.neg hn] at hy
  exact hx.split hy

lemma impossible (hi : G.dis i ∅) (ht : TrueAt M E v i) : False := by
  have e := (h.entail hi ht (z:=1) (by simp) (by simp)).up (j:=D) (by have := h.room; omega)
  exact h.live (by simpa [ZeroAt] using e)

end Witness
end TheoremP.Graded
