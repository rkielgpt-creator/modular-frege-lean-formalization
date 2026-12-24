module

public import TheoremP.D9ClassQuery
public import TheoremP.D9SweepSlots

@[expose] public section

/-!
# Class queries on the tagged families

The same mask identifies the original graph for saturation and the class
query. The query has a global cutoff even on spurious states. On the good
event it agrees with the untruncated original-graph rule for every family
entry, including padding and diffuse singletons. The proof uses the mask
itself as the population index, so equality of two original graphs is
sufficient for equality of their populations.

HELD H10. Proof research.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching TheoremP.Light TheoremP.Light.Classes

variable {m n b : ℕ} {ι : Type}

section Query
variable (c : MaskCode m n b)

/-- Uniform in the family as well as the state. -/
def MaskCode.query (t : ℕ) (ρ : (Restriction (m+b) m (n+b) n)) (st : State (n+b) n)
    (J : Term (n+b) n) : List (Vtx (n+b) n) :=
  (classQueryMS (id : (Finset (E (m+b) m)) → (Finset (E (m+b) m))) (fun _ _ => c.read J)
    ((m:ℝ)/(2^51*t)) t ρ st J).take (100*t)

theorem MaskCode.query_length (t : ℕ) (ρ : (Restriction (m+b) m (n+b) n)) (st : State (n+b) n)
    (J : Term (n+b) n) : (c.query t ρ st J).length ≤ 100*t := by
  simp [MaskCode.query]

/-- The class rule is extensional in the original mask, with no dependence
on the source label or any multiplicity of sources. -/
theorem classQueryMS_mask (Jt : ι → (Finset (E (m+b) m))) (s : ι) (θ : ℝ) (t : ℕ)
    (ρ : (Restriction (m+b) m (n+b) n)) (st : State (n+b) n) (J : Term (n+b) n) :
    classQueryMS (id : (Finset (E (m+b) m)) → (Finset (E (m+b) m))) (fun _ _ => Jt s) θ t ρ st J =
      classQueryMS Jt (fun _ _ => s) θ t ρ st J := by
  have hc : clsO (id : (Finset (E (m+b) m)) → (Finset (E (m+b) m))) θ (Jt s) = clsO Jt θ s := by
    funext w; cases w <;> rfl
  unfold classQueryMS clsMS
  simp only [popO,hc]

lemma classQueryMS_empty (θ : ℝ) (hθ : 0 ≤ θ) (t : ℕ)
    (ρ : (Restriction (m+b) m (n+b) n)) (st : State (n+b) n) (J : Term (n+b) n) :
    classQueryMS (id : (Finset (E (m+b) m)) → (Finset (E (m+b) m))) (fun _ _ => ∅) θ t ρ st J = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro w hw
  obtain ⟨_,i,hi,_⟩ := TheoremP.D9Classes.mem_classQuery.mp hw
  change clsO (id : (Finset (E (m+b) m)) → (Finset (E (m+b) m))) θ ∅ (ρ.vertex w) = some i at hi
  generalize ρ.vertex w = v at hi
  cases v <;> simp [clsO, heavyCol, TheoremP.Light.Classes.heavy,
    TheoremP.Light.nbr, TheoremP.Light.Classes.tr, not_lt_of_ge hθ] at hi

variable {hnm : n ≤ m} {Is : Finset ι} {Jt Lt : ι → (Finset (E (m+b) m))}
    {𝒰 : Finset (Finset (E (m+b) m))} {t : ℕ} {ρ : (Restriction (m+b) m (n+b) n)}

/-- At a supported source the cutoff is inactive. -/
theorem MaskCode.query_eq
    (hρ : ρ ∈ goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 t))
    (st : State (n+b) n) (J : Term (n+b) n)
    {s : ι} (hs : s ∈ Is) (he : c.read J = Jt s) :
    c.query t ρ st J = classQueryMS Jt (fun _ _ => s) ((m:ℝ)/(2^51*t)) t ρ st J := by
  rw [MaskCode.query, he, classQueryMS_mask]
  apply List.take_of_length_le
  let θ := (m:ℝ)/(2^51*t)
  let src : (Restriction (m+b) m (n+b) n) → Term (n+b) n → ι := fun _ _ => s
  exact (query_le_good (k := 2^20*t) rfl hρ (fun (st : State (n+b) n) w => FreeV st.P w)
    (clsMS Jt src θ ρ) (fun T i => ((popO Jt θ (src ρ T) i).card : ℝ))
    ((2:ℝ)^(-12:ℤ)) (2^24) t st J s hs
    (clsMS_row Jt src θ ρ J) (clsMS_col Jt src θ ρ J)).1.le

/-- The exact population index read from the stage, including padding. -/
theorem MaskCode.query_original
    (hρ : ρ ∈ goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 t))
    (st : State (n+b) n) (J : Term (n+b) n)
    (X : (Finset (E (m+b) m))) (he : c.read J = X) (hx : X = ∅ ∨ ∃ s ∈ Is, X = Jt s) :
    c.query t ρ st J =
      classQueryMS (id : (Finset (E (m+b) m)) → (Finset (E (m+b) m))) (fun _ _ => X) ((m:ℝ)/(2^51*t)) t ρ st J := by
  rcases hx with rfl | ⟨s, hs, rfl⟩
  · rw [MaskCode.query, he, classQueryMS_empty _ (by positivity)]
    simp
  · rw [classQueryMS_mask]; exact c.query_eq hρ st J hs he

end Query

section Net
open ModFrege TheoremP.Mobius.NetData
variable {p d a : ℕ} {σ : Type} [Fintype ι] [LinearOrder ι]
    (G : Net p σ ι d) (g : σ → Bool → NetData.Mark (a+b) a)
    (τ : Restriction (a+b) a (m+b) m)
    (c : MaskCode m n b)
    (hdata : SweepData c (netBaseD G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col))
        (fun j => relab τ.row τ.col (lightO G g τ (HbR G (mkG G g) τ.fixed τ.row τ.col) j)))

include hdata in
/-- An original member of any odd family is either padding or has an
unhit source. Both kinds carry the original mask on the restricted term. -/
theorem sweep_original (hn : 0 < n) (r : ℕ) (i : ι × Fin (5 * 2^r + 2))
    (ρ : Restriction (m+b) m (n+b) n) :
    let Hb := HbR G (mkG G g) τ.fixed τ.row τ.col
    let Is := unhit G (mkG G g) τ.fixed
    let Jt := CtR G (mkG G g) τ.fixed τ.row τ.col
    ∀ X ∈ c.originals r (netBaseD G g τ Hb) i ρ,
      c.read (Term.pull ρ X) = X.C ∧ (X.C = ∅ ∨ ∃ s ∈ Is, X.C = Jt s) := by
  intro Hb Is Jt X hX
  obtain ⟨hx,_⟩ := List.mem_filter.mp hX
  refine ⟨c.mark_odd ρ (2^r) i.2 (netBaseD G g τ Hb i.1) hn
    (fun L h => ⟨(hdata i.1 L h).1, (ρ.heavy_le L.H).trans_lt (hdata i.1 L h).2.1⟩) X hx,?_⟩
  rcases oddFN_C _ _ _ X hx with he | ⟨Y,hY,he⟩
  · exact .inl he
  obtain ⟨Z,hZ,rfl⟩ := List.mem_map.mp hY
  change X.C = Z.C at he
  obtain ⟨s,hs,rfl⟩ := netBaseD_unhit G g τ Hb i.1 Z hZ
  refine .inr ⟨s,hs,?_⟩
  rw [he,mkT_eq]; rfl

include hdata in
/-- The free-edge cap for the tagged families. -/
theorem sweep_remainder {hnm : n ≤ m} (r t : ℕ) (hn : 0 < n) (hb : b ≤ n)
    (ht : 0 < t) (𝒰 : Finset (Finset (E (m+b) m)))
    (hJ : ∀ s ∈ unhit G (mkG G g) τ.fixed,
      (JtR G τ.row τ.col (mkG G g) s ∩ univ ×ˢ univ).card ≤ 4096*t*m) :
    let Hb := HbR G (mkG G g) τ.fixed τ.row τ.col
    let Is := unhit G (mkG G g) τ.fixed
    let Jt := CtR G (mkG G g) τ.fixed τ.row τ.col
    let Lt := fun s => relab τ.row τ.col (lowO G g τ Hb ((m:ℝ)/(2^51*t)) s)
    let Ω := goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 t)
    ∀ i, ∀ ρ ∈ Ω, ClassRemainder (c.family r (netBaseD G g τ Hb) i ρ) (n/4096) (c.query t ρ) := by
  intro Hb Is Jt Lt Ω i ρ hρ st J hJ'
  obtain ⟨X,hX,rfl⟩ := List.mem_map.mp hJ'
  obtain ⟨hread,hX'⟩ := sweep_original G g τ c hdata hn r i ρ X hX
  rcases hX' with he | ⟨s,hs,he⟩
  · simp [Term.pull,he,residual_empty]
  rw [c.query_eq hρ st _ hs (hread.trans he)]
  refine classRemainder_MS hρ (hn.trans_le hnm) hb ht [Term.pull ρ X] (fun _ _ => s)
    (fun _ _ => hs) ?_ ?_ (fun j _ => class_low_graph G g τ _ j) st _ (by simp)
  · intro Y hY
    rw [List.mem_singleton.mp hY]
    exact (congrArg ρ.residual he).subset
  · intro j hj
    simpa only [univ_product_univ, inter_univ] using (CtR_card G _ _ _ _ hJ j hj)
end Net
end TheoremP.Mobius.Stage
