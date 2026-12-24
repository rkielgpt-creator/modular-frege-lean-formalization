module

public import TheoremP.NetBottom

@[expose] public section
/-! Degree bounds at the original names, including all retained modular tests. -/
noncomputable section
namespace TheoremP.Mobius.NetData
open Finset Classical ModFrege MvPolynomial Graded Graded.LocalGate Matching
variable {p d a c m l n b k r M : ℕ} {σ ι : Type} {G : Net p σ ι d}
  [Fact p.Prime] {D B : ι → Poly p σ}

def Good (z : Poly p σ) (r : ℕ) := z.totalDegree ≤ r ∧ Boolean z

lemma Good.up {z : Poly p σ} (h : Good z r) (hr : r ≤ M) : Good z M :=
  ⟨h.1.trans hr,h.2⟩

lemma Good.flip {z : Poly p σ} (h : Good z r) (q : Bool) : Good (flip q z) r := by
  cases q
  · exact h
  · exact ⟨deg_neg h.1,bool_neg h.2⟩

lemma bound (v : Values G D B) (i : ι) (hr : 1 ≤ r)
    (md : ∀ z s, G.atGate (base G i) = .md z s → (modPoly z s B).totalDegree ≤ r)
    (dis : ∀ s, G.atGate (base G i) = .dis s → Good (D (base G i)) r) :
    Good (B i) r := by
  have hs := stem_spec G i
  rw [show B i = flip (sign G i) (B (base G i)) from hs.value B v.neg]
  apply Good.flip
  cases h : G.atGate (base G i) with
  | input y =>
    rw [v.input h]
    refine ⟨(totalDegree_X _).le.trans hr,?_⟩
    intro z hz
    rw [eval_X]
    exact bit_iff.mp (hz y)
  | extra j => rw [v.extra h]; exact ⟨by simp, by simp [Boolean]⟩
  | neg j => exact (hs.stop j h).elim
  | md z s => rw [v.md h]; exact ⟨md _ _ h,bool_factor _⟩
  | dis s => rw [v.dis h]; exact dis _ h

lemma deg_zero (v : Values G D B) (h0 : ∀ i, G.depth i = 0 → D i = 0)
    (i : ι) (hi : G.depth i = 0) : Good (B i) 1 := by
  have hl : G.depth (base G i) = 0 := Nat.eq_zero_of_le_zero ((stem_spec G i).lower.trans hi.le)
  apply bound v i le_rfl
  · intro z s h
    have hz : s = 0 := Multiset.eq_zero_of_forall_notMem fun j hj => by
      have := G.lowerMod h j hj
      omega
    rw [hz,md_empty]
    split <;> simp
  · intro s _
    rw [h0 _ hl]
    exact ⟨by simp,by simp [Boolean]⟩

lemma deg_one (v : Values G D B) (h0 : ∀ i, G.depth i = 0 → D i = 0)
    (i : ι) (hi : G.depth i ≤ 1) (hr : p-1 ≤ r)
    (hd : IsOr G (base G i) → Good (D (base G i)) r) : Good (B i) r := by
  have hl : G.depth (base G i) ≤ 1 := (stem_spec G i).lower.trans hi
  apply bound v i ((primePred p).trans hr)
  · intro z s h
    refine (deg_mod (d:=1) z ?_).trans (by simpa using hr)
    exact fun j hj => (deg_zero v h0 j (by have := G.lowerMod h j hj; omega)).1
  · intro s e
    by_cases h : G.depth (base G i) = 0
    · rw [h0 _ h]; exact ⟨by simp,by simp [Boolean]⟩
    · exact hd ⟨by omega,s,e⟩

lemma deg_two (v : Values G D B) (h0 : ∀ i, G.depth i = 0 → D i = 0)
    (hd : ∀ i, G.depth i ≤ 1 → Good (D i) r)
    (ht : ∀ i, G.depth i ≤ 2 → Good (D i) M)
    (hr : p-1 ≤ r) (hm : (p-1)*r ≤ M)
    (i : ι) (hi : G.depth i ≤ 2) : Good (B i) M := by
  have hl : G.depth (base G i) ≤ 2 := (stem_spec G i).lower.trans hi
  have hp := primePred p
  apply bound v i (lt_of_lt_of_le (Nat.mul_pos hp (hp.trans hr)) hm)
  · intro z s h
    apply le_trans _ hm
    apply deg_mod
    intro j hj
    have he : G.depth j ≤ 1 := by have := G.lowerMod h j hj; omega
    exact (deg_one v h0 j he hr fun _ => hd _ ((stem_spec G j).lower.trans he)).1
  · exact fun _ _ => ht _ hl

lemma flat_degree (v : Values G D B) (h0 : ∀ i, G.depth i = 0 → D i = 0)
    (i : ι) (hi : G.depth i ≤ 2) {s : Finset ι} (e : G.atGate i = .dis s) :
    ∀ j ∈ flat G i, (B j).totalDegree ≤ p-1 := by
  intro j hj
  obtain ⟨a,ha,hj⟩ := mem_biUnion.mp hj
  have ha' := (mem_filter.mp ha).1
  rw [children_dis G e] at ha'
  have h1 : G.depth a ≤ 1 := by have := G.lowerOr e _ ha'; omega
  rw [expand] at hj
  split at hj
  · next h =>
    obtain ⟨_,u,hu⟩ := h
    rw [children_dis G hu] at hj
    have hl : G.depth (base G a) ≤ 1 := (stem_spec G a).lower.trans h1
    exact (deg_zero v h0 _ (by have := G.lowerOr hu j hj; omega)).1.trans (primePred p)
  · next h =>
    rw [mem_singleton.mp hj]
    exact (deg_one v h0 a h1 le_rfl fun he => (h he).elim).1

end TheoremP.Mobius.NetData
