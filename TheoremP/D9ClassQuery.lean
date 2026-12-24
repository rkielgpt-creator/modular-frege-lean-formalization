module

public import TheoremP.D9ClassSample
public import TheoremP.D9Unhit

@[expose] public section

/-!
# A bounded class policy for the actual stage families

A restricted term with nonempty diffuse part is assigned one original
source of exactly that diffuse part. Empty terms need no class queries.
Outside the good event the policy is empty. The source choice here is
for the size and word-count bounds. An encoding that needs the precise
position in the original family must separately prove its source link.

HELD H10. Proof research.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching TheoremP.Light TheoremP.Light.Classes

variable {m n b : ℕ} {ι : Type}

section Policy
variable (Is : Finset ι) (Jt : ι → Finset (E (m+b) m))
    (Ω : Finset (Restriction (m+b) m (n+b) n)) (t : ℕ)

/-- A deterministic choice for the query policy. The same graph can have
several original sources. The length and cost proofs work for every such
choice, including the one in this definition. -/
def sourceQuery (ρ : Restriction (m+b) m (n+b) n) (st : State (n+b) n)
    (J : Term (n+b) n) : List (Vtx (n+b) n) :=
  if h : ρ ∈ Ω ∧ J.C ≠ ∅ ∧ ∃ s ∈ Is, J.C = ρ.residual (Jt s) then
    classQueryMS Jt (fun _ _ => h.2.2.choose) ((m:ℝ)/(2^51*t)) t ρ st J
  else []

end Policy

section Sampling
variable {hnm : n ≤ m} {Is : Finset ι} {Jt Lt : ι → Finset (E (m+b) m)}
    {𝒰 : Finset (Finset (E (m+b) m))} {t : ℕ}

/-- The global query-length hypothesis for this policy. -/
theorem sourceQuery_length {k : ℕ} (hk : k = 2^20 * t) :
    ∀ ρ st J, (sourceQuery Is Jt (goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 t)) t ρ st J).length
      ≤ 2*k := by
  intro ρ st J
  unfold sourceQuery
  split_ifs with h
  · let θ := (m:ℝ)/(2^51*t)
    let src : Restriction (m+b) m (n+b) n → Term (n+b) n → ι := fun _ _ => h.2.2.choose
    exact (query_le_good hk h.1 (fun (s : State (n+b) n) w => FreeV s.P w)
      (clsMS Jt src θ ρ) (fun T i => ((popO Jt θ (src ρ T) i).card : ℝ))
      ((2:ℝ)^(-12:ℤ)) (2^24) t st J _ h.2.2.choose_spec.1
      (clsMS_row Jt src θ ρ J) (clsMS_col Jt src θ ρ J)).2
  · simp

/-- Every term in the supplied list must have an unhit source, except for
terms with empty diffuse part. -/
theorem sourceQuery_remainder
    {ρ : Restriction (m+b) m (n+b) n}
    (hρ : ρ ∈ goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 t))
    (hm : 0 < m) (hb : b ≤ n) (ht : 0 < t)
    (fam : List (Term (n+b) n))
    (hs : ∀ J ∈ fam, J.C = ∅ ∨ ∃ s ∈ Is, J.C = ρ.residual (Jt s))
    (hedge : ∀ s ∈ Is, (Jt s).card ≤ 4096 * t * m)
    (hL : ∀ s ∈ Is, ∀ e ∈ Jt s, clsO Jt ((m:ℝ)/(2^51*t)) s (.inl e.1) = none →
      clsO Jt ((m:ℝ)/(2^51*t)) s (.inr e.2) = none → e ∈ Lt s) :
    ClassRemainder fam (n/4096)
      (sourceQuery Is Jt (goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 t)) t ρ) := by
  intro st J hJ
  by_cases he : J.C = ∅
  · simp [he]
  have h : ρ ∈ goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 t) ∧ J.C ≠ ∅ ∧
      ∃ s ∈ Is, J.C = ρ.residual (Jt s) := ⟨hρ, he, (hs J hJ).resolve_left he⟩
  simp only [sourceQuery, dite_eq_left h]
  exact classRemainder_MS hρ hm hb ht [J] (fun _ _ => h.2.2.choose)
    (fun _ _ => h.2.2.choose_spec.1)
    (fun T hT => by rw [List.mem_singleton.mp hT]; exact h.2.2.choose_spec.2.subset)
    hedge hL st J (by simp)

end Sampling

section Graph
open Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF
  TheoremP.Graded.D9Assembly TheoremP.Mobius.NetData TheoremP.Graded.LocalGate MvPolynomial

variable {p d a : ℕ} {σ : Type} [Fintype ι] [LinearOrder ι]
    (G : Net p σ ι d) (g : σ → Bool → NetData.Mark (a+b) a)
    (τ : Restriction (a+b) a (m+b) m)

/-- The unhit source survives the stage-family pullback. -/
theorem stage_source (r : ℕ) (ρ : Restriction (m+b) m (n+b) n)
    (i : ι × Fin (5 * 2^r + 2)) :
    let Hb := HbR G (mkG G g) τ.fixed τ.row τ.col
    ∀ J ∈ stageFamL r (netBaseD G g τ Hb) ρ i,
      J.C = ∅ ∨ ∃ s ∈ unhit G (mkG G g) τ.fixed,
        J.C = ρ.residual (CtR G (mkG G g) τ.fixed τ.row τ.col s) := by
  intro Hb J hJ
  simp only [stageFamL, aliveFamily, List.mem_map, List.mem_filter] at hJ
  obtain ⟨y, ⟨hy, -⟩, rfl⟩ := hJ
  rcases oddFN_unhit G g τ r i.1 i.2 y hy with h | ⟨s, hs, h⟩
  · left; simp [Term.pull,h,Restriction.residual]
  · exact Or.inr ⟨s,hs, by simp [Term.pull,h]⟩


lemma Charge.row_image (C : Finset (E (m+b) m)) (x : Fin (m+b)) :
    (TheoremP.Light.nbr (C.image fun e => (τ.row e.1, τ.col e.2)) (τ.row x) univ).card =
      (TheoremP.Light.nbr C x univ).card := by
  have he : TheoremP.Light.nbr (C.image fun e => (τ.row e.1, τ.col e.2)) (τ.row x) univ =
      (TheoremP.Light.nbr C x univ).image τ.col := by
    ext y
    simp only [TheoremP.Light.nbr, mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨u,v⟩,hv,hx,hy⟩
      have hux : u = x := τ.row.injective hx
      subst u
      exact ⟨v,hv,hy⟩
    · rintro ⟨v,hv,hy⟩; exact ⟨(x,v),hv,rfl,hy⟩
  rw [he,card_image_of_injective _ τ.col.injective]

lemma Charge.col_image (C : Finset (E (m+b) m)) (y : Fin m) :
    (nbc (C.image fun e => (τ.row e.1, τ.col e.2)) (τ.col y) univ).card =
      (nbc C y univ).card := by
  have he : nbc (C.image fun e => (τ.row e.1, τ.col e.2)) (τ.col y) univ =
      (nbc C y univ).image τ.row := by
    ext x
    simp only [nbc, mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨u,v⟩,hu,hx,hy⟩
      have hvy : v = y := τ.col.injective hy
      subst v
      exact ⟨u,hu,hx⟩
    · rintro ⟨u,hu,hx⟩; exact ⟨(u,y),hu,hx,rfl⟩
  rw [he,card_image_of_injective _ τ.row.injective]

omit [LinearOrder ι] in
/-- The low graph of the two-family sampler contains every edge of
the original diffuse graph with both endpoints unclassed. -/
theorem class_low_graph (θ : ℝ) (s : ι) :
    let Hb := HbR G (mkG G g) τ.fixed τ.row τ.col
    let Jt := CtR G (mkG G g) τ.fixed τ.row τ.col
    ∀ e ∈ Jt s, clsO Jt θ s (.inl e.1) = none →
      clsO Jt θ s (.inr e.2) = none →
      e ∈ relab τ.row τ.col (lowO G g τ Hb θ s) := by
  intro Hb Jt e he hr hc
  have hC : Jt s = (botBase G (mkT G g τ) Hb s).C := by rw [mkT_eq]; rfl
  have hrow : e.1 ∉ TheoremP.Light.Classes.heavy (Jt s) univ univ θ := by
    intro hx
    simp [clsO,hx] at hr
  have hcol : e.2 ∉ heavyCol (Jt s) univ univ θ := by
    intro hy
    simp [clsO,hy] at hc
  rw [mem_relab]
  refine mem_filter.mpr ⟨mem_image.mpr ⟨e, hC ▸ he, rfl⟩, ?_, ?_⟩
  · change τ.row e.1 ∉ TheoremP.Light.Classes.heavy (lightO G g τ Hb s) univ univ θ
    simp only [TheoremP.Light.Classes.heavy, mem_filter, mem_univ, true_and, lightO,
      Charge.row_image, ← hC]
    simpa only [TheoremP.Light.Classes.heavy, mem_filter, mem_univ, true_and] using hrow
  · change τ.col e.2 ∉ heavyCol (lightO G g τ Hb s) univ univ θ
    simp only [heavyCol, TheoremP.Light.Classes.heavy, mem_filter, mem_univ, true_and,
      nbr_tr, lightO, Charge.col_image, ← hC]
    simpa only [heavyCol, TheoremP.Light.Classes.heavy, mem_filter, mem_univ, true_and,
      nbr_tr] using hcol

/-- Actual class-query budget and the post-class cap for every stage-family
term. The one input `hJ` is exported by `d9_phpSD`. -/
theorem stage_query {hnm : n ≤ m} (r t : ℕ) (hm : 0 < m) (hb : b ≤ n)
    (ht : 0 < t) (𝒰 : Finset (Finset (E (m+b) m)))
    (hJ : ∀ s ∈ unhit G (mkG G g) τ.fixed,
      (JtR G τ.row τ.col (mkG G g) s ∩ univ ×ˢ univ).card ≤ 4096*t*m) :
    let Hb := HbR G (mkG G g) τ.fixed τ.row τ.col
    let Is := unhit G (mkG G g) τ.fixed
    let Jt := CtR G (mkG G g) τ.fixed τ.row τ.col
    let Lt := fun s => relab τ.row τ.col (lowO G g τ Hb ((m:ℝ)/(2^51*t)) s)
    let Ω := goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 t)
    let query := sourceQuery Is Jt Ω t
    (∀ ρ st J, (query ρ st J).length ≤ 2 * (2^20 * t)) ∧
      ∀ i, ∀ ρ ∈ Ω,
        ClassRemainder (stageFamL r (netBaseD G g τ Hb) ρ i) (n/4096) (query ρ) := by
  intro Hb Is Jt Lt Ω query
  refine ⟨sourceQuery_length rfl, ?_⟩
  intro i ρ hρ
  refine sourceQuery_remainder hρ hm hb ht _ (stage_source G g τ r ρ i) ?_
    (fun s _ => class_low_graph G g τ _ s)
  intro s hs
  simpa only [univ_product_univ, inter_univ] using (CtR_card G _ _ _ _ hJ s hs)

end Graph
end TheoremP.Mobius.Stage
