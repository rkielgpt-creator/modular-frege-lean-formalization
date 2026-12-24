module

public import TheoremP.SwitchCode
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
Weighted count of the derivative pairs. Adding a discovered positive coordinate
to the restriction costs A, while a negative one is numbered among q possibilities.
The delimiter weight 2(kA+q) handles all block partitions without an extra
polynomial factor.
-/
noncomputable section
open Finset Classical
namespace TheoremP.Switch.DNF
variable {α K : Type} [DecidableEq α] [CommRing K] {l j k q : ℕ}
  {g : DNF α l} {A B : ℝ}

def alphabet (k q : ℕ) : Finset (Option Mark) :=
  insert none (((range k ×ˢ (univ : Finset Bool)).image (fun m => some (true,m))) ∪
               ((range q ×ˢ (univ : Finset Bool)).image (fun m => some (false,m))))

lemma alphabet_ok {a : Option Mark} (h : allowed k q a) : a ∈ alphabet k q := by
  cases a with
  | none => exact mem_insert_self _ _
  | some m =>
    obtain ⟨b,x,y⟩ := m
    apply mem_insert_of_mem
    cases b
    · exact mem_union_right _ (mem_image.mpr ⟨(x,y),mem_product.mpr
        ⟨mem_range.mpr h,mem_univ _⟩,rfl⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨(x,y),mem_product.mpr
        ⟨mem_range.mpr h,mem_univ _⟩,rfl⟩)

def words (k q : ℕ) : ℕ → Finset (List (Option Mark))
  | 0 => {[]}
  | j+1 => (alphabet k q ×ˢ words k q j).image (fun z => z.1 :: z.2)

lemma words_ok {w : List (Option Mark)} (h : ∀ a ∈ w, allowed k q a) :
    w ∈ words k q w.length := by
  induction w with
  | nil => simp [words]
  | cons x w ih =>
    exact mem_image.mpr ⟨(x,w),mem_product.mpr ⟨alphabet_ok (h x (by simp)),
      ih (fun a ha => h a (List.mem_cons_of_mem _ ha))⟩,rfl⟩

def wt (A B : ℝ) : Option Mark → ℝ
  | none => B
  | some (true,_) => A
  | some (false,_) => 1

lemma alphabet_sum (A B : ℝ) :
    ∑ x ∈ alphabet k q, wt A B x = B+2*((k:ℝ)*A+q) := by
  let pos := fun m : ℕ × Bool => some ((true,m) : Mark)
  let neg := fun m : ℕ × Bool => some ((false,m) : Mark)
  have injp : Function.Injective pos := by intro a b h; simpa [pos] using h
  have injn : Function.Injective neg := by intro a b h; simpa [neg] using h
  have hd : Disjoint ((range k ×ˢ (univ : Finset Bool)).image pos)
      ((range q ×ˢ (univ : Finset Bool)).image neg) := by
    apply Finset.disjoint_left.mpr
    intro x h h'
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    obtain ⟨b,_,h⟩ := mem_image.mp h'
    simp [pos,neg] at h
  unfold alphabet
  rw [sum_insert (by simp),sum_union hd,sum_image injp.injOn,sum_image injn.injOn]
  simp [pos,neg,wt]
  ring

def weight (A B : ℝ) (w : List (Option Mark)) :=
  A^(w.filter bit).length * B^(w.filter isSep).length

lemma weight_cons (A B : ℝ) (x : Option Mark) (w : List (Option Mark)) :
    weight A B (x::w) = wt A B x * weight A B w := by
  rcases x with _|⟨b,r⟩
  · simp [weight,wt,List.filter_cons,isSep,bit,pow_succ]; ring
  · cases b <;> simp [weight,wt,List.filter_cons,isSep,bit,pow_succ] ; ring

lemma word_sum (A B : ℝ) (j : ℕ) :
    ∑ w ∈ words k q j, weight A B w = (B+2*((k:ℝ)*A+q))^j := by
  induction j with
  | zero => simp [words,weight]
  | succ j ih =>
    rw [words,sum_image (by
      intro a _ b _ e
      exact Prod.ext (List.cons.inj e).1 (List.cons.inj e).2),sum_product]
    simp only [weight_cons,← mul_sum,ih,← sum_mul,alphabet_sum,pow_succ']

def bin (k q j : ℕ) := (words k q (2*j)).filter (fun w => (w.filter isSep).length = j)

lemma bin_bound {β : Type} {N : ℝ} (bins : ℕ → Finset β)
    (hc : ∀ a, ((bins a).card : ℝ) ≤ N*A^a) (hn : 0 ≤ N) (ha : 0 ≤ A)
    (hb : 0 < 2*((k:ℝ)*A+q)) :
    (((bin k q j).sigma (fun w => bins (w.filter bit).length)).card : ℝ) ≤
      N*(8*((k:ℝ)*A+q))^j := by
  let B := 2*((k:ℝ)*A+q)
  have hB : 0 < B := hb
  apply le_of_mul_le_mul_right _ (pow_pos hB j)
  rw [card_sigma, Nat.cast_sum, sum_mul]
  calc
    _ ≤ ∑ w ∈ bin k q j, N*weight A B w := by
      apply sum_le_sum
      intro w hw
      have hs : (w.filter isSep).length = j := (mem_filter.mp hw).2
      rw [weight,hs,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hc _) (pow_nonneg hB.le _)
    _ ≤ ∑ w ∈ words k q (2*j), N*weight A B w :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by unfold weight; positivity)
    _ = _ := by
      rw [← mul_sum,word_sum,pow_mul,mul_assoc N,← mul_pow]
      unfold B
      ring


/-- An abstract weighted switching bound. The family Bins a contains the
restrictions augmented by a positive coordinates. Each label table is chosen
from the augmented restriction. No bound on the length of the DNF is needed. -/
theorem derivative_count {N : ℝ} (g : DNF α l)
    (pairs : Finset (Finset α × Finset α)) (bins : ℕ → Finset (Finset α))
    (lab : Finset α → Labels g)
    (hpair : ∀ x ∈ pairs, Disjoint x.1 x.2 ∧ x.2.card = j ∧ coeff (g.value K) x.1 x.2 ≠ 0)
    (hcode : ∀ x ∈ pairs, ∀ xs, g.Explains x.1 x.2 xs →
      let Z := x.1 ∪ positives xs
      Z ∈ bins (positives xs).card ∧ Admits (lab Z) xs ∧ Valid g (lab Z) k q)
    (hc : ∀ a, ((bins a).card : ℝ) ≤ N*A^a) (hn : 0 ≤ N) (ha : 0 ≤ A)
    (hb : 0 < 2*((k:ℝ)*A+q)) :
    (pairs.card : ℝ) ≤ N*(8*((k:ℝ)*A+q))^j := by
  have tr (x : ↥pairs) := trace_of_coeff (hpair x.val x.property).2.2
  choose xs hx using tr
  let aug (x : ↥pairs) := x.val.1 ∪ positives (xs x)
  let enc : ↥pairs → (Σ _ : List (Option Mark), Finset α) :=
    fun x => ⟨code (lab (aug x)) j (xs x),aug x⟩
  have ok (x : ↥pairs) := hcode x.val x.property (xs x) (hx x)
  have mem : Set.MapsTo enc ↑pairs.attach
      ↑((bin k q j).sigma (fun w => bins (w.filter bit).length)) := by
    intro x _
    obtain ⟨hbin,hadm,hvalid⟩ := ok x
    have hco := code_cost (hx x) hadm
    rw [(hpair x.val x.property).2.1] at hco
    obtain ⟨hlen,hpos,hsep⟩ := hco
    apply mem_sigma.mpr
    refine ⟨mem_filter.mpr ⟨?_,hsep⟩,?_⟩
    · have hw := words_ok (w:=code (lab (aug x)) j (xs x)) (permitted (hx x) hadm hvalid)
      rw [hlen] at hw
      exact hw
    · change aug x ∈ bins ((code (lab (aug x)) j (xs x)).filter bit).length
      rw [hpos]
      exact hbin
  have inj : Set.InjOn enc ↑pairs.attach := by
    intro x _ y _ he
    have hw : code (lab (aug x)) j (xs x) = code (lab (aug y)) j (xs y) :=
      congrArg Sigma.fst he
    have hz : aug x = aug y := congrArg (fun p => p.2) he
    rw [hz] at hw
    have adm : Admits (lab (aug y)) (xs x) := by rw [← hz]; exact (ok x).2.1
    have eq := code_unique (hx x) (hx y) (hpair x.val x.property).1
      (hpair y.val y.property).1 adm (ok y).2.1 hz hw
    exact Subtype.ext (Prod.ext eq.1 eq.2)
  have h := card_le_card_of_injOn enc mem inj
  rw [card_attach] at h
  exact (Nat.cast_le.mpr h).trans (bin_bound bins hc hn ha hb)

end TheoremP.Switch.DNF
