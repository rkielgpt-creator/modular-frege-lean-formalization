module

public import TheoremP.SwitchTrace
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Encode a trace of j discoveries as a string with j labels and j separator
symbols. Extra separators occupy the last positions. -/
noncomputable section
open Finset Classical
namespace TheoremP.Switch
variable {α : Type} [DecidableEq α] {l : ℕ}

abbrev Tags := Finset (ℕ × Bool) × Finset (ℕ × Bool)
abbrev Mark := Bool × ℕ × Bool

def raw (P : Tags) : List Mark :=
  P.1.toList.map (fun u => (true,u)) ++ P.2.toList.map (fun u => (false,u))

def unraw (ws : List Mark) : Tags :=
  ((ws.filter Prod.fst).map Prod.snd |>.toFinset,
    (ws.filter (fun w => !w.1)).map Prod.snd |>.toFinset)

lemma unraw_raw (P : Tags) : unraw (raw P) = P := by
  have h (x : ℕ × Bool) : (x ∈ (unraw (raw P)).1 ↔ x ∈ P.1) ∧
      (x ∈ (unraw (raw P)).2 ↔ x ∈ P.2) := by
    obtain ⟨x,b⟩ := x
    cases b <;> simp [unraw,raw,List.mem_filter,List.mem_map]
  exact Prod.ext (Finset.ext fun x => (h x).1) (Finset.ext fun x => (h x).2)

def wire : List (List Mark) → List (Option Mark)
  | [] => []
  | ws :: rs => ws.map some ++ none :: wire rs

def read : List (Option Mark) → List (List Mark)
  | [] => []
  | none :: rs => [] :: read rs
  | some u :: rs =>
      match read rs with
      | [] => [[u]]
      | ws :: ss => (u :: ws) :: ss

lemma read_block (ws : List Mark) (rs : List (Option Mark)) :
    read (ws.map some ++ none :: rs) = ws :: read rs := by
  induction ws with
  | nil => rfl
  | cons u ws ih => simp [read,ih]

lemma read_wire (bs : List (List Mark)) (rs : List (Option Mark)) :
    read (wire bs ++ rs) = bs ++ read rs := by
  induction bs with
  | nil => rfl
  | cons ws bs ih => simp [wire,List.append_assoc,read_block,ih]

def serialize (j : ℕ) (bs : List Tags) :=
  wire (bs.map raw) ++ List.replicate (j-bs.length) none

lemma read_serialize (j : ℕ) (bs : List Tags)
    (hn : ∀ b ∈ bs, raw b ≠ []) :
    ((read (serialize j bs)).filter (fun a => !a.isEmpty)).map unraw = bs := by
  have h (i : ℕ) : (read (List.replicate i none)).filter (fun a => !a.isEmpty) = [] := by
    induction i with
    | zero => rfl
    | succ i ih => simp [List.replicate_succ,read,ih]
  have hg : (bs.map raw).filter (fun a => !a.isEmpty) = bs.map raw := by
    apply List.filter_eq_self.mpr
    intro x hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    simp [hn b hb]
  rw [serialize,read_wire,List.filter_append,h,hg,List.append_nil,List.map_map]
  simp [Function.comp_def,unraw_raw]

namespace DNF
variable {g : DNF α l} {lab : Labels g} {F U : Finset α} {xs : List (Block α l)}

lemma record_length {a : α → ℕ} {P Y D : Finset α}
    (inj : ∀ x ∈ D, ∀ y ∈ D, a x = a y → x = y) (h : P ⊆ D) :
    (record a Y P).card = P.card := by
  apply card_image_of_injOn
  intro x hx y hy he
  exact inj x (h hx) y (h hy) (Prod.mk.inj he).1

lemma packed_size {b : Block α l} (hp : b.P ⊆ g.pos b.i) (hq : b.Q ⊆ lab.allow b.i) :
    (raw (pack lab b)).length = b.P.card + b.Q.card ∧
    ((raw (pack lab b)).filter Prod.fst).length = b.P.card := by
  have xp := record_length (Y:=b.Y) (lab.posInj b.i) hp
  have xq := record_length (Y:=b.Y) (lab.negInj b.i) hq
  simp [raw,pack,List.filter_map,xp,xq,Function.comp_def]

lemma packed_nonempty (h : g.Explains F U xs) (ha : Admits lab xs) :
    ∀ tags ∈ xs.map (pack lab), raw tags ≠ [] := by
  induction h with
  | stop => simp
  | @step F U b bs prog _ _ _ hp _ _ _ ih =>
    intro tags ht
    rcases List.mem_cons.mp ht with rfl | ht
    · intro hz
      have hh := (packed_size hp (ha b (by simp))).1
      rw [hz,List.length_nil] at hh
      obtain ⟨x,hx⟩ := prog
      rcases mem_union.mp hx with hx|hx
      · have := card_pos.mpr (show b.P.Nonempty from ⟨x,hx⟩); omega
      · have := card_pos.mpr (show b.Q.Nonempty from ⟨x,hx⟩); omega
    · exact ih (fun a ha' => ha a (List.mem_cons_of_mem _ ha')) tags ht

def bit : Option Mark → Bool
  | some a => a.1
  | none => false

def code (lab : Labels g) (j : ℕ) (xs : List (Block α l)) :=
  serialize j (xs.map (pack lab))

theorem code_unique {F' U' : Finset α} {xs' : List (Block α l)} {j : ℕ}
    (h : g.Explains F U xs) (h' : g.Explains F' U' xs')
    (hd : Disjoint F U) (hd' : Disjoint F' U')
    (ha : Admits lab xs) (ha' : Admits lab xs')
    (aug : F ∪ positives xs = F' ∪ positives xs')
    (key : code lab j xs = code lab j xs') :
    F = F' ∧ U = U' := by
  apply recover_pair h h' hd hd' ha ha' aug
  have e := congrArg (fun rs => ((read rs).filter (fun a => !a.isEmpty)).map unraw) key
  exact (read_serialize j _ (packed_nonempty h ha)).symm.trans
    (e.trans (read_serialize j _ (packed_nonempty h' ha')))


def isSep : Option Mark → Bool
  | none => true
  | some _ => false

def stream (lab : Labels g) (xs : List (Block α l)) :=
  wire ((xs.map (pack lab)).map raw)

theorem stream_cost (h : g.Explains F U xs) (ha : Admits lab xs) :
    let ws := stream lab xs
    ws.length = U.card + xs.length ∧ (ws.filter bit).length = (positives xs).card ∧
    (ws.filter isSep).length = xs.length ∧ xs.length ≤ U.card := by
  induction h with
  | stop => simp [stream,wire,positives]
  | @step F U b bs prog dis _ fresh hp _ _ tail ih =>
    obtain ⟨hlen,hpos,hsep,hle⟩ := ih (fun a ha' => ha a (List.mem_cons_of_mem _ ha'))
    obtain ⟨h1,h2⟩ := packed_size hp (ha b (by simp))
    have hd : Disjoint b.P (positives bs) := fresh.mono
      (show b.P ⊆ b.found from subset_union_left)
      ((positive_subset bs).trans_eq tail.found)
    have hser : stream lab (b::bs) =
        (raw (pack lab b)).map some ++ none :: stream lab bs := rfl
    have hn := card_pos.mpr prog
    rw [Block.found,card_union_of_disjoint dis] at hn
    simp only [hser, List.length_append, List.length_map,List.length_cons,
      List.filter_append, List.filter_map, List.filter_cons, card_union_of_disjoint fresh,
      positives, card_union_of_disjoint hd,h1,hlen]
    simp [Function.comp_def,bit,isSep,hpos,hsep,h2,Block.found,card_union_of_disjoint dis]
    all_goals omega

theorem code_cost (h : g.Explains F U xs) (ha : Admits lab xs) :
    let ws := code lab U.card xs
    ws.length = 2*U.card ∧ (ws.filter bit).length = (positives xs).card ∧
    (ws.filter isSep).length = U.card := by
  obtain ⟨hl,hp,hs,hx⟩ := stream_cost h ha
  have hcode : code lab U.card xs = stream lab xs ++ List.replicate (U.card-xs.length) none :=
    by simp [code,serialize,stream]
  simp [hcode,hl,hp,hs,List.filter_replicate,bit,isSep]
  omega

def Valid (g : DNF α l) (lab : Labels g) (k q : ℕ) :=
  (∀ i, ∀ x ∈ g.pos i, lab.pos i x < k) ∧ (∀ i, ∀ x ∈ lab.allow i, lab.neg i x < q)

def allowed (k q : ℕ) : Option Mark → Prop
  | none => True
  | some (true,i,_) => i<k
  | some (false,i,_) => i<q

lemma permitted (h : g.Explains F U xs) (ha : Admits lab xs) {k q : ℕ} (hv : Valid g lab k q)
    {j} (a) (hmem : a ∈ code lab j xs) : allowed k q a := by
  have hs : ∀ a ∈ stream lab xs, allowed k q a := by
    clear hmem
    induction h with
    | stop => simp [stream,wire]
    | @step F U b bs _ _ _ _ hp _ _ tail ih =>
      intro x hx
      have hser : stream lab (b::bs) =
          (raw (pack lab b)).map some ++ none :: stream lab bs := rfl
      rw [hser] at hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
        rcases List.mem_append.mp hy with hy | hy
        · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hy
          obtain ⟨e,he,rfl⟩ := mem_image.mp (Finset.mem_toList.mp hr)
          exact hv.1 b.i e (hp he)
        · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hy
          obtain ⟨e,he,rfl⟩ := mem_image.mp (Finset.mem_toList.mp hr)
          exact hv.2 b.i e (ha b (by simp) he)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact trivial
        · exact ih (fun b' hb' => ha b' (List.mem_cons_of_mem _ hb')) _ hx
  rcases List.mem_append.mp hmem with hx | hx
  · exact hs _ hx
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx
    exact trivial

end DNF
end TheoremP.Switch
