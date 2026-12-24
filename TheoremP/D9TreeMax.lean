module

public import TheoremP.D9SlotPull
public import TheoremP.D9SatOrig
public import TheoremP.D9SlotBound

@[expose] public section

/-!
# Three regime facts: `9b < 7n`, the original union in `padU`, and the tree's maximum `|P|`

Prior art checked (23 Dec, 01:55 UTC): `slot_col` (D9SlotBound) keeps `9b < 7n`; `unionC`
(D9SatOrig, account 1) is the union of the processed originals' `C`; `padU`, `mem_padU`
(D9Orig); `relab_lightO`, `oddFN_C`, `netBaseD_mem` (D9SlotPull, mine).  `d9k_le_3n64` (account 1,
branch `claude/d9-satn16-1797989413`, not yet on main) assumes the cut keeps `|P| ≤ k`.  No other
seat's file is edited.

* `b_lt_n`, **`d9b_lt_d9n`**: `9b < 7n` for `n = 2(16384 b η²)²`, `b, η ≥ 1`; at the regime
  (`p ≥ 2`), this is `slot_col`'s `hb`.
* `unionC_padU`: a list of `≤ k+1` terms whose `C` are each `∅` or some `L j` has
  `unionC ∈ padU L k`.  **`unionC_orig_padU`**: for originals drawn from the odd slots of
  `netBaseD` (`stageFamL`'s originals), `unionC xs ∈ padU (relab τ.row τ.col ∘ lightO) k`
  (`𝒰 = padU Gt₀`, `Gt₀ = lightO`).
* `*_card` block lemmas, **`P_treeSt`**: if every saturation and class query has length `≤ S`
  and `|Eset| ≤ S`, every snapshot of `treeSt … fuel` from a state with `|P| < k` has
  `|P| < k + S`.  A block starts only when `|P| < k` (the cut check); a commit block adds at most
  `|covering| ≤ |Eset|`, a star block (sat or class query) at most its list's length `≤ S`, a
  test block at most one edge before the next cut.  **`P_supWit`**: with `S = 2k` (`hsatL`,
  `hqueryL`, and `|E'| < k` from `smallIdx`), every witness state of a member of the support
  family has `|P| < 3k`.  So the maximum is `3k − 1`, not `k`: `d9k_le_3n64`'s `|P| ≤ k` does
  not hold at every snapshot.  **`d9_3k_le_3n64`**: `64·(3k) ≤ 3n` at the regime, so the
  `|W| ≤ 3n/64` bound still holds with `|P| < 3k`.

Written by the constant seat (thread session, Opus 5.5), P vs NP team (account 3),
23 Dec 2026.  HELD, H10.
-/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching

/-! ## `9b < 7n` -/

lemma b_lt_n {b η : ℕ} (hb : 1 ≤ b) (hη : 1 ≤ η) : 9 * b < 7 * (2 * (16384 * b * η^2)^2) := by
  have h1 : b ≤ 16384 * b * η^2 := by
    calc b = 1 * b * 1 := by ring
      _ ≤ 16384 * b * η^2 := by gcongr <;> [omega; exact Nat.one_le_pow _ _ hη]
  have h2 : 16384 * b ≤ 16384 * b * η^2 := Nat.le_mul_of_pos_right _ (Nat.pow_pos hη)
  nlinarith

lemma d9η_pos (r p d : ℕ) (hp : 2 ≤ p) : 1 ≤ d9η r p d := by
  have hR : 1 ≤ ModFrege.rate p (6*(r+1)) := by
    unfold ModFrege.rate; exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have hLC : 1 ≤ Graded.D9Assembly.LC p := by
    unfold Graded.D9Assembly.LC; exact one_le_mul Nat.one_le_two_pow (by omega)
  unfold d9η; exact one_le_mul hLC (Nat.one_le_pow _ _ hR)

/-- **`slot_col`'s `9b < 7n` at the regime.** -/
theorem d9b_lt_d9n (r p d : ℕ) (hp : 2 ≤ p) : 9 * d9b r p d < 7 * d9n r p d :=
  b_lt_n (Nat.one_le_pow _ _ (by omega)) (d9η_pos r p d hp)

/-- `64·(3k) ≤ 3n` at the regime. -/
theorem d9_3k_le_3n64 (r p d : ℕ) (hp : 2 ≤ p) (hd : 2 ≤ d) : 64 * (3 * d9k r) ≤ 3 * d9n r p d := by
  have hR : 6 * (r+1) ≤ ModFrege.rate p (6*(r+1)) := by
    unfold ModFrege.rate; exact Nat.le_mul_of_pos_right _ (by omega)
  have hLC : 1 ≤ Graded.D9Assembly.LC p := by
    unfold Graded.D9Assembly.LC; exact one_le_mul Nat.one_le_two_pow (by omega)
  have hRp : 1 ≤ ModFrege.rate p (6*(r+1)) := le_trans (by omega) hR
  have hΔ : 6 * (r+1) ≤ d9Δ r p d := by
    unfold d9Δ
    calc 6 * (r+1) ≤ ModFrege.rate p (6*(r+1)) := hR
      _ = ModFrege.rate p (6*(r+1)) ^ 1 := (pow_one _).symm
      _ ≤ ModFrege.rate p (6*(r+1)) ^ (d-1) := Nat.pow_le_pow_right hRp (by omega)
      _ ≤ Graded.D9Assembly.LC p * ModFrege.rate p (6*(r+1)) ^ (d-1) :=
        Nat.le_mul_of_pos_left _ hLC
  have hb : 2^30 * 6 * (r+1) ≤ d9b r p d := by
    unfold d9b
    refine le_trans ?_ (Nat.le_pow_clog (by omega) _)
    have : 2^30 * 6 * (r+1) ≤ 2^30 * (d9Δ r p d) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ hΔ
    exact this.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega)))
  have hη := d9η_pos r p d hp
  have h1 : 16384 * d9b r p d ≤ 16384 * d9b r p d * d9η r p d ^ 2 :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos hη)
  have h2 : 16384 * d9b r p d ≤ d9n r p d := by unfold d9n; nlinarith [h1]
  unfold d9k
  nlinarith [h2, hb]

/-! ## The stages' original union is in `padU Gt₀` -/

lemma unionC_eq {a c : ℕ} : ∀ xs : List (Term a c), unionC xs = xs.toFinset.biUnion (·.C)
  | [] => by simp [unionC]
  | x :: xs => by
    rw [show unionC (x :: xs) = x.C ∪ unionC xs from rfl, unionC_eq xs]
    ext e; simp

theorem unionC_padU {a c : ℕ} {ι : Type} [Fintype ι] (L : ι → Finset (E a c)) (k : ℕ)
    (xs : List (Term a c)) (hlen : xs.length ≤ k + 1)
    (hC : ∀ x ∈ xs, x.C = ∅ ∨ ∃ j, x.C = L j) : unionC xs ∈ TheoremP.Light.padU L k := by
  -- choose an index per term with nonempty `C`
  let f : Term a c → Option ι := fun x => if h : ∃ j, x.C = L j ∧ x.C.Nonempty then
    some (Classical.choose h) else none
  set S : Finset ι := xs.toFinset.biUnion fun x => (f x).toFinset
  have hS : S.card ≤ k + 1 := by
    refine (card_biUnion_le).trans ?_
    calc ∑ x ∈ xs.toFinset, (f x).toFinset.card ≤ ∑ _x ∈ xs.toFinset, 1 :=
          sum_le_sum fun x _ => by cases f x <;> simp
      _ = xs.toFinset.card := by simp
      _ ≤ xs.length := List.toFinset_card_le _
      _ ≤ k + 1 := hlen
  have heq : unionC xs = S.biUnion L := by
    rw [unionC_eq]
    ext e
    simp only [mem_biUnion, S, List.mem_toFinset, Option.mem_toFinset]
    constructor
    · rintro ⟨x, hx, he⟩
      have hne : x.C.Nonempty := ⟨e, he⟩
      rcases hC x hx with h0 | ⟨j, hj⟩
      · rw [h0] at hne; simp at hne
      · have h : ∃ j, x.C = L j ∧ x.C.Nonempty := ⟨j, hj, hne⟩
        refine ⟨Classical.choose h, ⟨x, hx, by simp only [f, dif_pos h]; rfl⟩, ?_⟩
        rw [← (Classical.choose_spec h).1]; exact he
    · rintro ⟨j, ⟨x, hx, hf⟩, he⟩
      refine ⟨x, hx, ?_⟩
      simp only [f] at hf
      split_ifs at hf with h
      · cases hf; rw [(Classical.choose_spec h).1]; exact he
      · simp at hf
  rw [heq]; exact TheoremP.Light.mem_padU L k S hS

open Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF TheoremP.Graded.D9Assembly
  TheoremP.Mobius.NetData TheoremP.Graded.LocalGate MvPolynomial

/-- **δ's link 1**: the union of the stages' originals (drawn from an odd slot of `netBaseD`) is in
`𝒰 = padU Gt₀`, `Gt₀ = lightO`. -/
theorem unionC_orig_padU {p d a b M : ℕ} {σ ι : Type} [Fintype ι] [LinearOrder ι]
    (G : Net p σ ι d) (g : σ → Bool → NetData.Mark (a+b) a) (τ : Restriction (a+b) a (M+b) M)
    (Hb : ι → Finset (Vtx (M+b) M)) (N : ℕ) (i : ι) (q k : ℕ) (xs : List (Term (M+b) M))
    (hxs : ∀ x ∈ xs, x ∈ Leaves.oddFN N (netBaseD G g τ Hb i) q) (hlen : xs.length ≤ k + 1) :
    unionC xs ∈ TheoremP.Light.padU
      (fun j => TheoremP.Light.relab τ.row τ.col (lightO G g τ Hb j)) k := by
  refine unionC_padU _ k xs hlen fun x hx => ?_
  rcases oddFN_C N _ q x (hxs x hx) with h | ⟨z, hz, h⟩
  · exact Or.inl h
  · obtain ⟨j', rfl⟩ := netBaseD_mem G g τ Hb i z hz
    exact Or.inr ⟨j', by rw [h, relab_lightO]⟩

/-! ## The tree's maximum `|P|` -/

section Card
variable {m n : ℕ} (Eset U : Finset (E m n)) (k : ℕ) (Φ : State m n → Prop)

lemma commitSt_card {K : State m n → StList m n} :
    ∀ (es : List (E m n)) (st : State m n),
      (∀ s : State m n, s.P.card ≤ st.P.card + es.length → ∀ x ∈ K s, Φ x) →
      ∀ x ∈ commitSt es st K, Φ x
  | [], st, h => h st (by simp)
  | e :: es, st, h => by
    simp only [commitSt]
    split_ifs
    · exact commitSt_card es st fun s hs => h s (by simp; omega)
    · exact commitSt_card es _ fun s hs => h s (by
        have := card_insert_le e st.P
        simp only [List.length_cons] at hs ⊢; omega)

lemma starBlockSt_card (isSat : Bool) {K : State m n → StList m n} :
    ∀ (ws : List (Vtx m n)) (st : State m n),
      (∀ s : State m n, s.P.card ≤ st.P.card + ws.length → Φ s) →
      (∀ s : State m n, s.P.card ≤ st.P.card + ws.length → ∀ x ∈ K s, Φ x) →
      ∀ x ∈ starBlockSt Eset isSat ws st K, Φ x
  | [], st, _, hK => hK st (by simp)
  | w :: ws, st, hS, hK => by
    by_cases hw : FreeV st.P w
    · simp only [starBlockSt, if_pos hw]
      intro x hx
      obtain ⟨e, -, hx⟩ := List.mem_flatMap.mp hx
      have hc : (insert e st.P).card ≤ st.P.card + 1 := card_insert_le _ _
      by_cases h1 : At w e ∧ ¬ Conflicts e (st.P ∪ Eset)
      · by_cases h2 : e ∈ st.B
        · simp only [if_pos h1, if_pos h2, List.mem_singleton] at hx
          subst hx; exact hS _ (by simp only [List.length_cons]; omega)
        · simp only [if_pos h1, if_neg h2] at hx
          exact starBlockSt_card isSat ws _
            (fun s hs => hS s (by simp only [List.length_cons] at hs ⊢; omega))
            (fun s hs => hK s (by simp only [List.length_cons] at hs ⊢; omega)) x hx
      · simp [if_neg h1] at hx
    · simp only [starBlockSt, if_neg hw]
      exact starBlockSt_card isSat ws st (fun s hs => hS s (by simp only [List.length_cons] at hs ⊢; omega))
        (fun s hs => hK s (by simp only [List.length_cons] at hs ⊢; omega))

lemma testBlockSt_card {K : State m n → StList m n} :
    ∀ (es : List (E m n)) (st : State m n), st.P.card < k →
      (∀ s : State m n, s.P.card ≤ k → Φ s) →
      (∀ s : State m n, s.P.card < k → ∀ x ∈ K s, Φ x) →
      ∀ x ∈ testBlockSt Eset k es st K, Φ x
  | [], st, h0, _, hK => hK st h0
  | e :: es, st, h0, hS, hK => by
    have hnext : ∀ st' : State m n, st'.P.card ≤ k →
        ∀ x ∈ (st' :: (if k ≤ st'.P.card then [] else
          testBlockSt Eset k es { st' with log := .cut st'.P st'.B :: st'.log } K)), Φ x := by
      intro st' h' x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hS _ h'
      · split_ifs at hx with hk
        · simp at hx
        · exact testBlockSt_card es _ (by simpa using hk) hS hK x hx
    have hc : (insert e st.P).card ≤ k := (card_insert_le _ _).trans (by omega)
    simp only [testBlockSt]
    by_cases c1 : e ∈ st.P ∨ e ∈ st.B
    · rw [if_pos c1]; exact testBlockSt_card es st h0 hS hK
    rw [if_neg c1]
    by_cases c2 : e ∈ Eset
    · rw [if_pos c2]; exact hnext _ hc
    rw [if_neg c2]
    by_cases c3 : Conflicts e (st.P ∪ Eset)
    · rw [if_pos c3]; exact hnext _ (by simp; omega)
    rw [if_neg c3]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hnext _ (by simp; omega) x hx
    · exact hnext _ hc x hx

lemma endBlockSt_card {K : State m n → StList m n} (st : State m n) (hS : Φ st)
    (hK : ∀ s : State m n, s.P = st.P → s.P.card < k → ∀ x ∈ K s, Φ x) :
    ∀ x ∈ endBlockSt k K st, Φ x := by
  intro x hx
  simp only [endBlockSt] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hS
  · split_ifs at hx with hk
    · simp at hx
    · exact hK { st with log := .cut st.P st.B :: st.log } rfl (by simpa using hk) x hx

end Card

/-- **The tree's maximum `|P|`.** -/
theorem P_treeSt {m n : ℕ} (Eset U : Finset (E m n)) (k S : ℕ) (fam : List (Term m n))
    (query : State m n → Term m n → List (Vtx m n)) (sat : State m n → List (Vtx m n))
    (hsat : ∀ st, (sat st).length ≤ S) (hq : ∀ st J, (query st J).length ≤ S)
    (hE : Eset.card ≤ S) (hS1 : 1 ≤ S) :
    ∀ (fuel : ℕ) (st0 : State m n), st0.P.card < k →
      ∀ x ∈ treeSt Eset U k fam query sat fuel st0, x.P.card < k + S
  | 0, st0, h0 => by intro x hx; simp [treeSt] at hx; subst hx; omega
  | fuel+1, st0, h0 => by
    set Φ : State m n → Prop := fun s => s.P.card < k + S
    simp only [treeSt]
    refine starBlockSt_card Eset Φ true _ st0
      (fun s hs => by have := hsat st0; simp only [Φ]; omega) ?_
    intro sA hA
    have hA' : sA.P.card ≤ st0.P.card + S := hA.trans (by have := hsat st0; omega)
    refine endBlockSt_card k Φ sA (by simp only [Φ]; omega) ?_
    intro st hst hk x hx
    try dsimp only at hx
    revert hx
    cases candidate Eset U st fam 0 with
    | none => intro hx; simp at hx; subst hx; simp only [Φ]; omega
    | some qq =>
      obtain ⟨i, J⟩ := qq
      intro hx
      try dsimp only at hx
      refine commitSt_card Φ _ _ ?_ x hx
      intro s1 hs1
      have hcov : ((covering Eset J).toList).length ≤ S := by
        rw [length_toList]; exact (card_le_card (filter_subset _ _)).trans hE
      have hs1' : s1.P.card < k + S := by
        have : s1.P.card ≤ st.P.card + S := hs1.trans (by simpa using hcov)
        omega
      refine endBlockSt_card k Φ s1 hs1' ?_
      intro st1 _ hk1
      refine starBlockSt_card Eset Φ false _ st1
        (fun s hs => by have := hq st1 J; simp only [Φ]; omega) ?_
      intro sS hS'
      have hS'' : sS.P.card < k + S := by have := hq st1 J; omega
      refine endBlockSt_card k Φ sS hS'' ?_
      intro st2 _ hk2
      refine testBlockSt_card Eset k Φ _ st2 hk2 (fun s hs => by simp only [Φ]; omega) ?_
      intro sT hT
      refine endBlockSt_card k Φ sT (by simp only [Φ]; omega) ?_
      intro st3 h3 hk3 y hy
      try dsimp only at hy
      split_ifs at hy
      · simp at hy; subst hy; simp only [Φ]; omega
      · exact P_treeSt Eset U k S fam query sat hsat hq hE hS1 fuel _ (by simpa using hk3) y hy

/-- **Every witness state has `|P| < 3k`** (`S = 2k`). -/
theorem P_supWit {n b : ℕ} (ks kt D : ℕ) (fam : List (Term (n+b) n))
    (query : State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : State (n+b) n → List (Vtx (n+b) n)) (hk : ks ≤ 2 * kt) (hkt : 1 ≤ kt)
    (hsat : ∀ st, (sat st).length ≤ 2 * kt) (hq : ∀ st J, (query st J).length ≤ 2 * kt)
    {T : Finset (E (n+b) n)} (hT : T ∈ supportFamily n b ks kt D fam query sat) :
    ∃ p : (Σ _ : Finset (E (n+b) n), Finset (E (n+b) n)) × State (n+b) n,
      p.2 ∈ treeSt p.1.1 p.1.2 kt fam query sat (kt+1) ⟨∅, ∅, 0, [], []⟩ ∧
      T ∈ allSupports kt p.2.P p.2.B ∧ p.2.P.card < 3 * kt := by
  obtain ⟨p, hp, hs, hTs⟩ := exists_cut_of_mem hT
  refine ⟨p, hs, hTs, ?_⟩
  have hE : p.1.1.card ≤ 2 * kt := by
    simp only [smallIdx, mem_sigma, mem_filter, mem_univ, true_and] at hp
    omega
  have := P_treeSt p.1.1 p.1.2 kt (2 * kt) fam query sat hsat hq hE (by omega) (kt+1) _
    (by simp; omega) p.2 hs
  omega

end TheoremP.Mobius.Stage
