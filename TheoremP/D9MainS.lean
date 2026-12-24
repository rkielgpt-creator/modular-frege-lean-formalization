module

public import TheoremP.D9Main
public import TheoremP.D9EdgeNet
public import TheoremP.D9HsatGood

@[expose] public section

/-!
# `d9_main` on the stage families `stageFamNet` (lead's ruling, 23 Dec, 00:23 UTC)

Prior art checked (23 Dec, 00:30 UTC): `stageFamNet ρ i = aliveFamily ρ (FbNet … i)`,
`stageFamNet_sublist`, `eval_stageFamNet` (D9EdgeNet, second seat).  `d9_main` (mine) runs the
H2 tree on `FD r Js` with `hlink` by `oddFN_link`; `h2_top_window` (constant seat) takes any
family `F` and any `hlink`.  No other seat's file is edited.

Lead's ruling: filter after `oddFN`; the H2 tree runs on `stageFamNet ρ i`, the decoder scans the
fixed `FbNet i` without seeing `ρ`, and `eval_stageFamNet` links the two.

* `tagF`, **`d9_mainF`**: `d9_main` with the families `F` and `hlink` as inputs (the H2 inputs
  `hsat`, `hwords`, `hinj` and the rest tags stated on `F`).  `d9_main` is unchanged.
* `filter_take_idx`, `filter_take_pre`: positions in a filtered list come from positions in
  the list, with the filtered prefix.
* **`oddFamL_alive`** (the `OddFamL` kinds through the filter): every `OddFamL` family of the
  alive odd list `aliveFamily ρ Lb` is `aliveFamily ρ fam₀` of an `OddFamL` family `fam₀` of
  `Lb`.  All six kinds go through, by **equality**, not only by sublist: the whole list, a
  prefix, a singleton, prefix + one, whole + one, and the diffuse singleton (an alive term's
  `diffTerm` is alive, and `Term.pull` commutes with `diffTerm`).
* **`stage_hlink`**: `hlink` for `F = stageFamNet` and `Js g ρ = aliveFamily ρ (netBase g)`,
  from `|netBase g| ≤ 2^r` alone (`netBase_length` gives it from `|ι₀| ≤ 2^r`).
* **`d9_mainS`**: `d9_mainF` at `F = stageFamNet`, `Js = aliveFamily ρ ∘ netBase`, `γ = ι₀`.
  Its remaining H2 inputs (`hsat`, `hwords`, `hinj`) are stated on `stageFamNet`.

Monotonicity under the sublist (lead's question): the `OddFamL` kinds need no monotonicity (they
transfer exactly).  Lengths are monotone (`aliveFamily_length_le`).  `hsat` (slot sizes of
`supWit`'s log), `hwords` and `hinj` are not statements about the list's members but about the
witness run on the list, so they do **not** follow from the sublist; they stay inputs, stated
on `stageFamNet` (as they were stated on `FD`).

Written by the Lean seat on the 6d−9 port (thread session, Opus 5.5), P vs NP team (account 3),
23 Dec 2026.  HELD, H10.  Trust: F once built.
-/

noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF
  TheoremP.Graded.D9Assembly TheoremP.Mobius.NetData TheoremP.Graded.LocalGate

lemma filter_take_idx {α : Type} (q : α → Bool) : ∀ (L : List α) (i : ℕ)
    (hi : i < (L.filter q).length), ∃ i', ∃ hi' : i' < L.length,
      L[i'] = (L.filter q)[i] ∧ (L.take i').filter q = (L.filter q).take i
  | [], i, hi => by simp at hi
  | x :: L, i, hi => by
    by_cases hx : q x = true
    · have hf : (x :: L).filter q = x :: L.filter q := List.filter_cons_of_pos hx
      rcases i with _ | i
      · exact ⟨0, by simp, by simp [hf], by simp⟩
      · have hi2 : i < (L.filter q).length := by rw [hf] at hi; simpa using hi
        obtain ⟨i', hi', h1, h2⟩ := filter_take_idx q L i hi2
        refine ⟨i' + 1, by simpa using hi', ?_, ?_⟩
        · simp only [hf, List.getElem_cons_succ]; exact h1
        · rw [List.take_succ_cons, List.filter_cons_of_pos hx, h2, hf, List.take_succ_cons]
    · have hf : (x :: L).filter q = L.filter q := List.filter_cons_of_neg hx
      have hi2 : i < (L.filter q).length := by rw [hf] at hi; exact hi
      obtain ⟨i', hi', h1, h2⟩ := filter_take_idx q L i hi2
      refine ⟨i' + 1, by simpa using hi', ?_, ?_⟩
      · simp only [hf, List.getElem_cons_succ]; exact h1
      · rw [List.take_succ_cons, List.filter_cons_of_neg hx, h2, hf]

lemma filter_take_pre {α : Type} (q : α → Bool) (L : List α) (i : ℕ) :
    ∃ i', (L.take i').filter q = (L.filter q).take i := by
  by_cases hi : i < (L.filter q).length
  · obtain ⟨i', -, -, h⟩ := filter_take_idx q L i hi
    exact ⟨i', h⟩
  · exact ⟨L.length, by rw [List.take_length, List.take_of_length_le (by omega)]⟩

variable {a c M N : ℕ}

lemma alive_diffTerm (ρ : Restriction a c M N) (x : Term a c) (h : Alive ρ x) :
    Alive ρ (Leaves.diffTerm x) :=
  ⟨fun w hw => by simp [Leaves.diffTerm] at hw, h.2⟩

lemma aliveFamily_cons_alive (ρ : Restriction a c M N) (x : Term a c) (h : Alive ρ x)
    (L : List (Term a c)) : aliveFamily ρ (x :: L) = Term.pull ρ x :: aliveFamily ρ L := by
  simp [aliveFamily, h]

lemma aliveFamily_single (ρ : Restriction a c M N) (x : Term a c) (h : Alive ρ x) :
    aliveFamily ρ [x] = [Term.pull ρ x] := by
  simp [aliveFamily, h]

lemma aliveFamily_append (ρ : Restriction a c M N) (L L' : List (Term a c)) :
    aliveFamily ρ (L ++ L') = aliveFamily ρ L ++ aliveFamily ρ L' := by
  simp [aliveFamily, List.filter_append]

lemma aliveFamily_length_le (ρ : Restriction a c M N) (L : List (Term a c)) :
    (aliveFamily ρ L).length ≤ L.length := by
  simpa [aliveFamily] using List.length_filter_le _ L

/-- **The `OddFamL` kinds through the filter**, by equality. -/
theorem oddFamL_alive (ρ : Restriction a c M N) (Lb : List (Term a c)) (fam : List (Term M N))
    (h : Leaves.OddFamL (aliveFamily ρ Lb) fam) :
    ∃ fam₀, Leaves.OddFamL Lb fam₀ ∧ aliveFamily ρ fam₀ = fam := by
  set q : Term a c → Bool := fun x => decide (Alive ρ x) with hq
  have hAF : aliveFamily ρ Lb = (Lb.filter q).map (Term.pull ρ) := rfl
  -- the i-th alive term
  have idx : ∀ i (hi : i < (aliveFamily ρ Lb).length), ∃ i', ∃ hi' : i' < Lb.length,
      Alive ρ Lb[i'] ∧ (aliveFamily ρ Lb)[i] = Term.pull ρ Lb[i'] ∧
      aliveFamily ρ (Lb.take i') = (aliveFamily ρ Lb).take i := by
    intro i hi
    have hi2 : i < (Lb.filter q).length := by simpa [hAF] using hi
    obtain ⟨i', hi', h1, h2⟩ := filter_take_idx q Lb i hi2
    have hal : Alive ρ Lb[i'] := by
      have hm := List.getElem_mem hi2
      rw [← h1] at hm
      simpa [hq] using (List.mem_filter.1 hm).2
    refine ⟨i', hi', hal, ?_, ?_⟩
    · simp only [hAF, List.getElem_map]; rw [h1]
    · show ((Lb.take i').filter q).map _ = _
      rw [h2, hAF, List.map_take]
  rcases h with h | ⟨i, hi, rfl⟩
  · rcases h with rfl | ⟨i, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨Lb, Or.inl (Or.inl rfl), rfl⟩
    · obtain ⟨i', h2⟩ := filter_take_pre q Lb i
      refine ⟨Lb.take i', Or.inl (Or.inr (Or.inl ⟨i', rfl⟩)), ?_⟩
      show ((Lb.take i').filter q).map _ = _
      rw [h2, hAF, List.map_take]
    · obtain ⟨i', hi', hal, he, -⟩ := idx i hi
      exact ⟨[Lb[i']], Or.inl (Or.inr (Or.inr (Or.inl ⟨i', hi', rfl⟩))),
        by rw [aliveFamily_single ρ _ hal, he]⟩
    · obtain ⟨i', hi', hal, he, hp⟩ := idx i hi
      exact ⟨Lb.take i' ++ [Lb[i']], Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨i', hi', rfl⟩)))),
        by rw [aliveFamily_append, aliveFamily_single ρ _ hal, hp, he]⟩
    · obtain ⟨i', hi', hal, he, -⟩ := idx i hi
      exact ⟨Lb ++ [Lb[i']], Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨i', hi', rfl⟩)))),
        by rw [aliveFamily_append, aliveFamily_single ρ _ hal, he]⟩
  · obtain ⟨i', hi', hal, he, -⟩ := idx i hi
    exact ⟨[Leaves.diffTerm Lb[i']], Or.inr ⟨i', hi', rfl⟩,
      by rw [aliveFamily_single ρ _ (alive_diffTerm ρ _ hal), Leaves.pull_diffTerm, he]⟩

variable {m n b : ℕ}

lemma netBase_length {p d : ℕ} {σ ι : Type} [Fintype ι] [LinearOrder ι] (G : Net p σ ι d)
    (mk : ι → Finset (E (m+b) m)) (Hb : ι → Finset (Vtx (m+b) m)) (g : ι) :
    (netBase G mk Hb g).length ≤ Fintype.card ι := by
  unfold netBase
  split_ifs
  · simp only [List.length_singleton]; exact Fintype.card_pos_iff.2 ⟨g⟩
  · rw [List.length_map, Finset.length_sort]; exact card_le_univ _

/-- **`hlink` on the stage families.** -/
theorem stage_hlink {p d : ℕ} {σ ι : Type} [LinearOrder ι] (r : ℕ) (G : Net p σ ι d)
    (mk : ι → Finset (E (m+b) m)) (Hb : ι → Finset (Vtx (m+b) m))
    (hN : ∀ g, (netBase G mk Hb g).length ≤ 2^r) (g : ι) (ρ : Restriction (m+b) m (n+b) n)
    (fam : List (Term (n+b) n)) (h : Leaves.OddFamL (aliveFamily ρ (netBase G mk Hb g)) fam) :
    ∃ i, stageFamNet r G mk Hb ρ (g, i) = fam := by
  obtain ⟨fam₀, h0, rfl⟩ := oddFamL_alive ρ _ fam h
  obtain ⟨a, ha, he⟩ := Leaves.oddFN_link (hN g) fam₀ h0
  exact ⟨⟨a, ha⟩, by simp only [stageFamNet, FbNet]; rw [he]⟩

/-- The rest tags on a general family. -/
def tagF {γ : Type} {r : ℕ} (ks k D : ℕ)
    (F : γ × Fin (5 * 2^r + 2) → Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (i : γ × Fin (5 * 2^r + 2)) (ρ : Restriction (m+b) m (n+b) n) (T : Finset (E (n+b) n)) :
    E (n+b) n → Fin 4 × Bool :=
  tagSat (supWit ks k D (F i) query sat ⟨ρ, T⟩).log

set_option maxHeartbeats 4000000 in
/-- **`d9_main` with the families and `hlink` as inputs.** -/
theorem d9_mainF (r p K d : ℕ) [Fact p.Prime] {k η Δ : ℕ}
    (hk : k = 2^20 * (6*(r+1))) (hd : 2 ≤ d)
    (hη : η = LC p * (rate p (6*(r+1)))^(d-2)) (hΔ : Δ = LC p * (rate p (6*(r+1)))^(d-1))
    (hb : b = p ^ Nat.clog p (2^30*(d+1)*Δ)) (hn : n = 2*(16384*b*η^2)^2)
    (hm : m = K * (6*(r+1)) * n) (hK : 2^162 ≤ K) (hK' : K ≤ 2^230) (hnm : n ≤ m)
    -- circuit term data, from the upstream circuit normal form (MS l. 7, 19, 23, 24)
    {ιs : Type} (Is : Finset ιs) (Jt Lt : ιs → Finset (Fin (m+b) × Fin m))
    (𝒰 : Finset (Finset (Fin (m+b) × Fin m))) (hIs : Is.card ≤ 2^r)
    (hJ : ∀ i ∈ Is, (Jt i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*m)
    (hL : ∀ i ∈ Is, (Lt i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*m)
    (hrow : ∀ i ∈ Is, ∀ x ∈ (univ : Finset (Fin (m+b))),
      ((TheoremP.Light.nbr (Lt i) x univ).card : ℝ) ≤ (m:ℝ)/(2^50*(6*(r+1) : ℕ)))
    (hcol : ∀ i ∈ Is, ∀ y ∈ (univ : Finset (Fin m)),
      ((TheoremP.Light.nbc (Lt i) y univ).card : ℝ) ≤ (m:ℝ)/(2^50*(6*(r+1) : ℕ)))
    (hU : 𝒰.card ≤ (2^r+1)^(k+1))
    -- the odd lists, one per depth-two OR
    {γ : Type} [Fintype γ] (hγ : Fintype.card γ ≤ 2^r)
    (Js : γ → Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (F : γ × Fin (5 * 2^r + 2) → Restriction (m+b) m (n+b) n → List (Term (n+b) n))
    (hlink : ∀ g, ∀ ρ ∈ goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1))), ∀ fam,
      Leaves.OddFamL (Js g ρ) fam → ∃ i, F (g, i) ρ = fam)
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (hsatL : ∀ ρ st, (sat ρ st).length ≤ 2 * k)
    (hqueryL : ∀ ρ st J, (query ρ st J).length ≤ 2 * k)
    -- H3: the word data
    (bit : γ × Fin (5 * 2^r + 2) → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n →
      Bool)
    (Wp : γ × Fin (5 * 2^r + 2) → ∀ j, WordParamsX (Restriction (m+b) m (n+b) n) (n+b) n j (2*n)
      (n/4096) (21 * 2^141 * (6*(r+1))))
    -- saturation bounds at the witness
    (hsat : ∀ i, ∀ x : Σ _ : Restriction (m+b) m (n+b) n, Finset (E (n+b) n), x.1 ∈ (goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))) →
      x.2 ∈ supportFamily n b (2*k) k (16*Δ) (F i x.1) (query x.1) (sat x.1) →
      ∀ d ∈ slotsAux (F i x.1) (supWit (2*k) k (16*Δ) (F i) query sat x).log.reverse ∅ ∅,
      (n:ℝ) ≤ (d.1.card : ℝ) ∧ ((d.1 ∩ d.2.1).card : ℝ) < (n:ℝ)/4 ∧
        ((d.1 ∩ d.2.2).card : ℝ) < (n:ℝ)/4)
    -- H3: the words lie in the extended word set
    (hwords : ∀ i ∈ (univ : Finset (γ × Fin (5 * 2^r + 2))), ∀ j, ∀ y ∈
      ((goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))).sigma fun ρ =>
        (supportFamily n b (2*k) k (16*Δ) (F i ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        (fun x => transcripts CState.opts CState.next
          (s₀U (F i) (supWit (2*k) k (16*Δ) (F i) query sat) x).slots.length
          (s₀U (F i) (supWit (2*k) k (16*Δ) (F i) query sat) x)),
      mkWordX (TreeSide.ofLog (fun ρ _ => F i ρ)
          (fun ρ T => (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).log)
          (fun ρ T => (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).used₀) (bit i)
          (tagF (2*k) k (16*Δ) F query sat i))
        (Wp i j) y ∈ wordsX j (2*n) (n/4096) (21 * 2^141 * (6*(r+1))))
    -- H3: H-inj (`EdgeBase` + `HSound`)
    (hinj : ∀ i ∈ (univ : Finset (γ × Fin (5 * 2^r + 2))), ∀ j, Set.InjOn
      (fun y => enc (EncData.ofRestriction
          (fun ρ T => centersAux (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).log.reverse)
          (mkWordX (TreeSide.ofLog (fun ρ _ => F i ρ)
            (fun ρ T => (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).used₀) (bit i)
            (tagF (2*k) k (16*Δ) F query sat i))
            (Wp i j)))
        (TreeSide.ofLog (fun ρ _ => F i ρ)
            (fun ρ T => (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*k) k (16*Δ) (F i) query sat ⟨ρ, T⟩).used₀) (bit i)
            (tagF (2*k) k (16*Δ) F query sat i)) y)
      ↑(((goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))).sigma fun ρ =>
        (supportFamily n b (2*k) k (16*Δ) (F i ρ) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        fun x => transcripts CState.opts CState.next
          (s₀U (F i) (supWit (2*k) k (16*Δ) (F i) query sat) x).slots.length
          (s₀U (F i) (supWit (2*k) k (16*Δ) (F i) query sat) x))) :
    ∃ ρ ∈ (goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))), ∃ K₀ : ℕ, K₀ + 16 * Δ ≤ n ∧
      ∀ {σ : Type} (S : System p σ (Alg (ZMod p) (n+b) n)) (x : E (n+b) n → σ),
      EdgeMap S x → ((∀ s, S.A s = A (ZMod p) (K₀+s)) → (∀ s, S.R s = R (ZMod p) (K₀+s)) →
        ∃ (W T : Submodule (ZMod p) (Alg (ZMod p) (n+b) n)) (κ : ℕ),
        (∃ Z h, Control S (16 * Δ) η h κ ∧ GoodWindow S (16 * Δ) η h W Z) ∧ T ≤ S.A 0 ∧
        (∀ v ∈ T, ∀ g fam, Leaves.OddFamL (Js g ρ) fam →
          Leaves.H2mid S x v k (query ρ) (sat ρ) fam (2 * k)) ∧
        ∀ {ι : Type} [Fintype ι] (G : Net p σ ι d), Fintype.card ι ≤ 2^r →
        ∀ Ag : ι → Poly p σ, Values G Ag Ag →
        (∀ i s, G.depth i = 0 → G.atGate i = .dis s → Ag i = 0) →
        (∀ i s, G.depth i ≤ 1 → G.atGate i = .dis s → (Ag i).totalDegree ≤ muC p (6*(r+1))) →
        (∀ i s, 0 < G.depth i → G.depth i ≤ 2 → G.atGate i = .dis s →
          Leaves.GateLit S x W T (6*(r+1)) (limitCost r (Module.finrank (ZMod p) W) κ) k
            (query ρ) (sat ρ) (fun g => Js g ρ) Ag s (Ag i)) →
        ∀ {Fc : CNF σ}, S.Input Fc → ¬ Refutation G Fc) := by
  obtain ⟨ρ, hρ, K, h, κ, hkd, hκ, rest⟩ := h2_top_windowΩ r p K d hk hd hη hΔ hb hn hm hK hK' hnm
    Is Jt Lt 𝒰 hIs hJ hL hrow hcol hU hγ _ rfl F query sat bit
    (tagF (2*k) k (16*Δ) F query sat) (fun i ρ T e => tagSat_ne_zero _ e) Wp hsat
    hwords hinj Js hlink
  refine ⟨ρ, hρ, K, hkd, fun S x hx ha hr => ?_⟩
  have Bd : Board S x := TheoremP.Mobius.Board.of_levels hx ha hr
  obtain ⟨hc, W, Y, T, win, -, t2, t3, hT⟩ := rest S x hx ha hr
  refine ⟨W, T, κ, ⟨Y, h, hc, win⟩, t2, hT, fun G hs Ag v h0 hbot gates Fc inp => ?_⟩
  have hkC : k = kC (6*(r+1)) := hk
  refine assembly_values G hd rfl rfl hη hΔ hs hc win hκ t3 Ag v h0 hbot (fun i s hi e => ?_) inp
  by_cases h0i : G.depth i = 0
  · -- a depth-0 OR has no children and value 0
    have hs0 : s = ∅ := Finset.eq_empty_of_forall_notMem fun j hj => by
      have := G.lowerOr e j hj; omega
    rw [h0 i s h0i e, hs0]
    refine Or.inl ⟨1, by ring, by simp, by simp [Boolean], W, ?_, fun v _ _ => ⟨by simp,
      fun r z _ _ => ?_⟩⟩
    · unfold gap; rw [inf_idem]; simp
    · rw [sub_self, mul_zero]; exact TheoremP.Mobius.zeroAt_of_ev (map_zero _)
  · exact Leaves.ors_lit hx Bd t2 (by rw [hkC]; unfold kC; omega) hkC.le (hsatL ρ)
      (hqueryL ρ) hT (gates i s (by omega) hi e)

set_option maxHeartbeats 4000000 in
/-- **`d9_main` on the stage families** (`F = stageFamNet`, `Js = aliveFamily ρ ∘ netBase`). -/
theorem d9_mainS (r p K d : ℕ) [Fact p.Prime] {k η Δ : ℕ}
    (hk : k = 2^20 * (6*(r+1))) (hd : 2 ≤ d)
    (hη : η = LC p * (rate p (6*(r+1)))^(d-2)) (hΔ : Δ = LC p * (rate p (6*(r+1)))^(d-1))
    (hb : b = p ^ Nat.clog p (2^30*(d+1)*Δ)) (hn : n = 2*(16384*b*η^2)^2)
    (hm : m = K * (6*(r+1)) * n) (hK : 2^162 ≤ K) (hK' : K ≤ 2^230) (hnm : n ≤ m)
    -- circuit term data, from the upstream circuit normal form (MS l. 7, 19, 23, 24)
    {ιs : Type} (Is : Finset ιs) (Jt Lt : ιs → Finset (Fin (m+b) × Fin m))
    (𝒰 : Finset (Finset (Fin (m+b) × Fin m))) (hIs : Is.card ≤ 2^r)
    (hJ : ∀ i ∈ Is, (Jt i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*m)
    (hL : ∀ i ∈ Is, (Lt i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*m)
    (hrow : ∀ i ∈ Is, ∀ x ∈ (univ : Finset (Fin (m+b))),
      ((TheoremP.Light.nbr (Lt i) x univ).card : ℝ) ≤ (m:ℝ)/(2^50*(6*(r+1) : ℕ)))
    (hcol : ∀ i ∈ Is, ∀ y ∈ (univ : Finset (Fin m)),
      ((TheoremP.Light.nbc (Lt i) y univ).card : ℝ) ≤ (m:ℝ)/(2^50*(6*(r+1) : ℕ)))
    (hU : 𝒰.card ≤ (2^r+1)^(k+1))
    -- the odd lists, one per depth-two OR
    {σ₀ ι₀ : Type} [Fintype ι₀] [LinearOrder ι₀] (hγ : Fintype.card ι₀ ≤ 2^r)
    (G₀ : Net p σ₀ ι₀ d) (mk : ι₀ → Finset (E (m+b) m)) (Hb : ι₀ → Finset (Vtx (m+b) m))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (hsatL : ∀ ρ st, (sat ρ st).length ≤ 2 * k)
    (hqueryL : ∀ ρ st J, (query ρ st J).length ≤ 2 * k)
    -- H3: the word data
    (bit : ι₀ × Fin (5 * 2^r + 2) → Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n →
      Bool)
    (Wp : ι₀ × Fin (5 * 2^r + 2) → ∀ j, WordParamsX (Restriction (m+b) m (n+b) n) (n+b) n j (2*n)
      (n/4096) (21 * 2^141 * (6*(r+1))))
    -- saturation bounds at the witness
    (hsat : ∀ i, ∀ x : Σ _ : Restriction (m+b) m (n+b) n, Finset (E (n+b) n), x.1 ∈ (goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))) →
      x.2 ∈ supportFamily n b (2*k) k (16*Δ) (stageFamNet r G₀ mk Hb x.1 i) (query x.1) (sat x.1) →
      ∀ d ∈ slotsAux (stageFamNet r G₀ mk Hb x.1 i) (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat x).log.reverse ∅ ∅,
      (n:ℝ) ≤ (d.1.card : ℝ) ∧ ((d.1 ∩ d.2.1).card : ℝ) < (n:ℝ)/4 ∧
        ((d.1 ∩ d.2.2).card : ℝ) < (n:ℝ)/4)
    -- H3: the words lie in the extended word set
    (hwords : ∀ i ∈ (univ : Finset (ι₀ × Fin (5 * 2^r + 2))), ∀ j, ∀ y ∈
      ((goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))).sigma fun ρ =>
        (supportFamily n b (2*k) k (16*Δ) (stageFamNet r G₀ mk Hb ρ i) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        (fun x => transcripts CState.opts CState.next
          (s₀U (fun ρ => stageFamNet r G₀ mk Hb ρ i) (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat) x).slots.length
          (s₀U (fun ρ => stageFamNet r G₀ mk Hb ρ i) (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat) x)),
      mkWordX (TreeSide.ofLog (fun ρ _ => stageFamNet r G₀ mk Hb ρ i)
          (fun ρ T => (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat ⟨ρ, T⟩).log)
          (fun ρ T => (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat ⟨ρ, T⟩).used₀) (bit i)
          (tagF (2*k) k (16*Δ) (fun i ρ => stageFamNet r G₀ mk Hb ρ i) query sat i))
        (Wp i j) y ∈ wordsX j (2*n) (n/4096) (21 * 2^141 * (6*(r+1))))
    -- H3: H-inj (`EdgeBase` + `HSound`)
    (hinj : ∀ i ∈ (univ : Finset (ι₀ × Fin (5 * 2^r + 2))), ∀ j, Set.InjOn
      (fun y => enc (EncData.ofRestriction
          (fun ρ T => centersAux (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat ⟨ρ, T⟩).log.reverse)
          (mkWordX (TreeSide.ofLog (fun ρ _ => stageFamNet r G₀ mk Hb ρ i)
            (fun ρ T => (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat ⟨ρ, T⟩).used₀) (bit i)
            (tagF (2*k) k (16*Δ) (fun i ρ => stageFamNet r G₀ mk Hb ρ i) query sat i))
            (Wp i j)))
        (TreeSide.ofLog (fun ρ _ => stageFamNet r G₀ mk Hb ρ i)
            (fun ρ T => (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat ⟨ρ, T⟩).log)
            (fun ρ T => (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat ⟨ρ, T⟩).used₀) (bit i)
            (tagF (2*k) k (16*Δ) (fun i ρ => stageFamNet r G₀ mk Hb ρ i) query sat i)) y)
      ↑(((goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))).sigma fun ρ =>
        (supportFamily n b (2*k) k (16*Δ) (stageFamNet r G₀ mk Hb ρ i) (query ρ) (sat ρ)).filter
          fun T => T.card = j).sigma
        fun x => transcripts CState.opts CState.next
          (s₀U (fun ρ => stageFamNet r G₀ mk Hb ρ i) (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat) x).slots.length
          (s₀U (fun ρ => stageFamNet r G₀ mk Hb ρ i) (supWit (2*k) k (16*Δ) (fun ρ => stageFamNet r G₀ mk Hb ρ i) query sat) x))) :
    ∃ ρ ∈ (goodΩ hnm (SBad (n := n) Is Jt Lt 𝒰 (6*(r+1)))), ∃ K₀ : ℕ, K₀ + 16 * Δ ≤ n ∧
      ∀ {σ : Type} (S : System p σ (Alg (ZMod p) (n+b) n)) (x : E (n+b) n → σ),
      EdgeMap S x → ((∀ s, S.A s = A (ZMod p) (K₀+s)) → (∀ s, S.R s = R (ZMod p) (K₀+s)) →
        ∃ (W T : Submodule (ZMod p) (Alg (ZMod p) (n+b) n)) (κ : ℕ),
        (∃ Z h, Control S (16 * Δ) η h κ ∧ GoodWindow S (16 * Δ) η h W Z) ∧ T ≤ S.A 0 ∧
        (∀ v ∈ T, ∀ g fam, Leaves.OddFamL (aliveFamily ρ (netBase G₀ mk Hb g)) fam →
          Leaves.H2mid S x v k (query ρ) (sat ρ) fam (2 * k)) ∧
        ∀ {ι : Type} [Fintype ι] (G : Net p σ ι d), Fintype.card ι ≤ 2^r →
        ∀ Ag : ι → Poly p σ, Values G Ag Ag →
        (∀ i s, G.depth i = 0 → G.atGate i = .dis s → Ag i = 0) →
        (∀ i s, G.depth i ≤ 1 → G.atGate i = .dis s → (Ag i).totalDegree ≤ muC p (6*(r+1))) →
        (∀ i s, 0 < G.depth i → G.depth i ≤ 2 → G.atGate i = .dis s →
          Leaves.GateLit S x W T (6*(r+1)) (limitCost r (Module.finrank (ZMod p) W) κ) k
            (query ρ) (sat ρ) (fun g => aliveFamily ρ (netBase G₀ mk Hb g)) Ag s (Ag i)) →
        ∀ {Fc : CNF σ}, S.Input Fc → ¬ Refutation G Fc) :=
  d9_mainF r p K d hk hd hη hΔ hb hn hm hK hK' hnm Is Jt Lt 𝒰 hIs hJ hL hrow hcol hU hγ
    (fun g ρ => aliveFamily ρ (netBase G₀ mk Hb g)) (fun i ρ => stageFamNet r G₀ mk Hb ρ i)
    (fun g ρ _ fam h => stage_hlink r G₀ mk Hb
      (fun g => (netBase_length G₀ mk Hb g).trans hγ) g ρ fam h) query sat hsatL hqueryL bit Wp hsat
    hwords hinj

end TheoremP.Mobius.Stage
