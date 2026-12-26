module

public import TheoremP.D9SupportFam
public import FregeAppendixCCount
public import FregeAppendixCDeterministic

@[expose] public section

open Classical Finset
noncomputable section
namespace TheoremP.Mobius.Stage
open Matching FregeAppendixC
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {n b k : ℕ}

def appendixSeed (row : Fin k ↪ Fin (n+b)) (f : Fin k→Fin n) : Finset (E (n+b) n) :=
  univ.image fun i=>(row i,f i)

theorem appendixSeedCard (row : Fin k ↪ Fin (n+b)) (f : Fin k→Fin n) :
    (appendixSeed row f).card=k := by
  unfold appendixSeed
  rw [card_image_of_injective]
  · simp
  · intro i j h
    exact row.injective (congrArg Prod.fst h)

theorem appendixSeedInj (row : Fin k ↪ Fin (n+b)) :
    Function.Injective (appendixSeed row) := by
  intro f g h
  funext i
  have hi : (row i,f i)∈appendixSeed row f := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  rw [h] at hi
  obtain ⟨j,_,hj⟩ := mem_image.mp hi
  have he : j=i := row.injective (congrArg Prod.fst hj)
  subst j
  exact (congrArg Prod.snd hj).symm

theorem appendixSeedMatching (row : Fin k ↪ Fin (n+b)) (f : Fin k→Fin n)
    (hf : Function.Injective f) : IsMatching (appendixSeed row f) := by
  intro e he e' he'
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  obtain ⟨j,_,rfl⟩ := mem_image.mp he'
  exact row.injective.eq_iff.trans hf.eq_iff.symm

theorem appendixSeedSupport {D : ℕ} (hk : 0<k) (hD : 2*k≤D)
    (fam : List (Term (n+b) n))
    (query : State (n+b) n→Term (n+b) n→List (Vtx (n+b) n))
    (sat : State (n+b) n→List (Vtx (n+b) n))
    (hq : ∀ st J, J∈fam→query st J=[])
    (hsat : ∀ st, (∀ J∈st.processed,J∈fam)→sat st=[])
    (hterms : ∀ J∈fam,J.H.Nonempty ∧ J.C=∅)
    (row : Fin k ↪ Fin (n+b)) (A : Fin k → Finset (Fin n))
    (htype : ∀ i, ∃ J∈fam,J.H={.inl (row i)} ∧ ∀ a∈A i,(row i,a)∈J.A (.inl (row i)))
    (f : Fin k→Fin n) (hf : f∈assignments A) :
    appendixSeed row f ∈ supportFamily n b (2*k) k D fam query sat := by
  let S := appendixSeed row f
  have hf' : Function.Injective f ∧ ∀ i,f i∈A i := by simpa [assignments] using hf
  have hM : IsMatching S := appendixSeedMatching row f hf'.1
  have hcard : S.card=k := appendixSeedCard row f
  have hcover : ∀ e∈S, ∃ J∈fam,(∃ w,J.H={w} ∧ At w e ∧ e∈J.A w)∧covering S J={e} := by
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨J,hJ,hH,hA⟩ := htype i
    have heA := hA (f i) (hf'.2 i)
    refine ⟨J,hJ,⟨.inl (row i),hH,rfl,heA⟩,?_⟩
    ext e'
    constructor
    · intro h
      obtain ⟨he'S,w,hw,hat,ha⟩ := mem_filter.mp h
      have heq : w=.inl (row i) := by simpa [hH] using hw
      subst w
      have h' : e'.1=row i := hat
      have hcol := (hM _ he'S _ he).1 h'
      simpa using Prod.ext h' hcol
    · intro h
      obtain rfl := mem_singleton.mp h
      exact mem_filter.mpr ⟨he,.inl (row i),by simp [hH],rfl,heA⟩
  have hglob := appendixDeterministicSupport S fam hM hterms hcover query sat hq hsat
  rw [hcard] at hglob
  refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨⟨S,∅⟩,?_,hglob⟩,by simpa [S,hcard] using hD⟩
  exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,hM,by change S.card<2*k; omega⟩,mem_powerset.mpr (empty_subset _)⟩

/-- The precise number of distinct size-k supports in the original capped
support family, irrespective of the list order (only membership is used). -/
theorem appendixSupportCount {D : ℕ} (hk : 0<k) (hD : 2*k≤D) (hn : 15*k+10≤n)
    (fam : List (Term (n+b) n))
    (query : State (n+b) n→Term (n+b) n→List (Vtx (n+b) n))
    (sat : State (n+b) n→List (Vtx (n+b) n))
    (hq : ∀ st J, J∈fam→query st J=[])
    (hsat : ∀ st, (∀ J∈st.processed,J∈fam)→sat st=[])
    (hterms : ∀ J∈fam,J.H.Nonempty ∧ J.C=∅)
    (row : Fin k ↪ Fin (n+b)) (A : Fin k → Finset (Fin n))
    (hA : ∀ i,2*n≤5*(A i).card)
    (htype : ∀ i, ∃ J∈fam,J.H={.inl (row i)} ∧ ∀ a∈A i,(row i,a)∈J.A (.inl (row i))) :
    ((n:ℝ)/3)^k ≤ (((supportFamily n b (2*k) k D fam query sat).filter fun S=>S.card=k).card:ℝ) := by
  let z := (n+2)/3
  have hb : ∀ i, z+k≤(A i).card := by
    intro i
    have h := hA i
    dsimp [z]
    omega
  have hh := assignmentLower z k A hb
  let F := (supportFamily n b (2*k) k D fam query sat).filter fun S=>S.card=k
  have hsub : (assignments A).image (appendixSeed row)⊆F := by
    intro S hS
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hS
    exact mem_filter.mpr ⟨appendixSeedSupport hk hD fam query sat hq hsat hterms row A htype f hf,
      appendixSeedCard row f⟩
  have hF : z^k≤F.card := hh.trans ((card_image_of_injective (assignments A) (appendixSeedInj row)).symm.le.trans
    (card_le_card hsub))
  have hz : (n:ℝ)/3≤(z:ℝ) := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<3)).2
    exact_mod_cast (show n≤z*3 by dsimp [z]; omega)
  exact (pow_le_pow_left₀ (by positivity) hz _).trans (by exact_mod_cast hF)

#print axioms appendixSupportCount
end TheoremP.Mobius.Stage

