module

public import Mathlib.Data.Sym.Card
public import Mathlib.Tactic
public import TheoremP.D9Enc
public import TheoremP.D9ScheduleBits
public import TheoremP.D9ScheduleLift
public import TheoremP.D9ClassCover
public import TheoremP.D9PaidImage
public import TheoremP.D9LaterMarks
public import TheoremP.D9ChronoCut
public import TheoremP.D9OrdinaryStage
public import TheoremP.D9WordIdx
public import TheoremP.D9RoleWordCollision
public import TheoremP.D9ResidualAnswer
public import TheoremP.D9SatAnswer
public import TheoremP.D9ImageEndpoint
public import TheoremP.D9OnlyInj

@[expose] public section

/-!
# Causal decoding for the 6d − 9 pigeonhole bound

Port of the #626 continuation at 2527895220800b49dc865f46a763ab021ddf119f.
Each source retains its noncomputable section. Imports have been collected
above. See D9-WRITTEN.md for the exact source map and authorship.
-/


/-! ## D9Schedule -/
/-! #626 H10. Factored chronological schedules with arbitrary zero-length stages.
    Modified from the parallel reader's EmptyStages A. All five lists allow slack.
    We also reserve floor(j/64) additional bits globally. -/
noncomputable section
namespace Schedule626
open Finset Classical
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 512

/-- A multiset of stage indices, with one extra slack bin, plus the roles
    concatenated in stage order. For marks the role alphabet is a singleton. -/
abbrev Queue (h n r : ℕ) := Sym (Fin (h+1)) n × (Fin n → Fin r)

lemma queue (h n r p : ℕ) (hr : r ≤ p) :
    Fintype.card (Queue h n r) * (p-r)^h ≤ p^n * p^h := by
  have hs := single_le_sum (f := fun i => r^i * (p-r)^(n+h-i) * ((n+h).choose i : ℕ))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : n < n+h+1))
  have he := add_pow r (p-r) (n+h)
  simp only [Nat.cast_id, Nat.add_sub_of_le hr] at he
  rw [← he,Nat.add_sub_cancel_left,pow_add] at hs
  rw [Fintype.card_prod,Sym.card_sym_eq_choose,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_fin, show h+1+n-1=n+h by omega]
  exact le_trans (le_of_eq (by ring)) hs

abbrev Core (h a b e u : ℕ) :=
  Queue h e 3 × Queue h a 1 × Queue h b 2 × Queue h a 3 × Queue h u 4

theorem core (h a b e u : ℕ) :
    Fintype.card (Core h a b e u) * 4^h ≤
      8^(a+b+e+u) * 16^e * 32^b * 23^a * 11^h := by
  let D := 125*7*254*20*4
  let N := 128*8*256*23*8
  have hp : 0 < D := by decide
  have h1 : Fintype.card (Core h a b e u) * D^h ≤
      (128^e*8^a*256^b*23^a*8^u) * N^h := by
    simp only [Core,Fintype.card_prod,D,N,mul_pow]
    have aux := Nat.mul_le_mul (queue h e 3 128 (by decide))
      (Nat.mul_le_mul (queue h a 1 8 (by decide))
       (Nat.mul_le_mul (queue h b 2 256 (by decide))
        (Nat.mul_le_mul (queue h a 3 23 (by decide)) (queue h u 4 8 (by decide)))))
    norm_num only [show 128-3=125 by decide,show 8-1=7 by decide,
      show 256-2=254 by decide,show 23-3=20 by decide,show 8-4=4 by decide] at aux
    simp only [Queue,Fintype.card_prod] at aux
    exact le_trans (le_of_eq (by ring)) (le_trans aux (le_of_eq (by ring)))
  have h2 := Nat.pow_le_pow_left (by decide : N*4 ≤ 11*D) h
  rw [mul_pow N 4,mul_pow 11 D] at h2
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp h)
  calc
    _ = Fintype.card (Core h a b e u) * D^h * 4^h := by ring
    _ ≤ (128^e*8^a*256^b*23^a*8^u) * (11^h*D^h) := by
      refine (Nat.mul_le_mul_right _ h1).trans ?_
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ h2
    _ = _ := by
      rw [show 128=8*16 by decide,show 256=8*32 by decide]
      simp only [mul_pow,pow_add]
      ring

lemma spare (j e : ℕ) (hj : 2^20 ≤ j) (he : 256*e ≤ j+1) :
    (j+2)*2^(j/64)*16^e*8*22^j ≤ 23^j := by
  have small (q : ℕ) (hq : 16 ≤ q) : 64*q+65 ≤ 2^q := by
    induction q, hq using Nat.le_induction with
    | base => decide
    | succ q _ ih => rw [pow_succ]; omega
  have ha : j+2 ≤ 2^(j/64) := le_trans (by omega) (small _ (by omega))
  have h1 : (j+2)*2^(j/64)*16^e*8 ≤ 2^(j/16) := by
    refine (Nat.mul_le_mul_right 8 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha))).trans ?_
    rw [show 16 = 2^4 by decide,show 8=2^3 by decide,←pow_mul,←pow_add,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h2 := Nat.pow_le_pow_left (by decide : 2*22^16 ≤ 23^16) (j/16)
  rw [mul_pow,←pow_mul,←pow_mul] at h2
  have h3 := Nat.mul_le_mul h2 (Nat.pow_le_pow_left (by decide : 22 ≤ 23) (j%16))
  rw [mul_assoc,←pow_add,←pow_add,Nat.div_add_mod] at h3
  exact (Nat.mul_le_mul_right _ h1).trans h3
end Schedule626
#print axioms Schedule626.core
#print axioms Schedule626.spare
end

/-! ## D9Route -/

/-! Generic word realization for #626. All choices are per input. -/
noncomputable section
namespace TheoremP.Mobius.Deferred.Route
open Finset Classical Matching
variable {γ : Type} {a c j N L Q : ℕ}
local notation "Y" => Input γ a c (Vtx a c)
abbrev Free (N L Q : ℕ) (τ : Fin j → Fin 4) :=
  (Fin j → Fin 32) × ({i // τ i = 2} → Fin N) × ({i // τ i = 3} → Fin L) ×
  ({i // τ i = 0} → Fin N) × ({i // τ i = 0 ∨ τ i = 1} → Fin Q)

def cap (N L Q : ℕ) (τ : Fin j → Fin 4) : ℕ :=
  32^j * N^(tagCount τ 2) * L^(tagCount τ 3) * N^(tagCount τ 0) *
    Q^(tagCount τ 0 + tagCount τ 1)

lemma card_free (N L Q : ℕ) (τ : Fin j → Fin 4) :
    Fintype.card (Free N L Q τ) = cap N L Q τ := by
  simp only [Free,cap,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_subtype,tagCount]
  rw [filter_or,card_union_of_disjoint]
  · simp only [mul_assoc]
  · exact disjoint_filter.mpr fun i _ h0 h1 => by rw [h0] at h1; exact absurd h1 (by decide)

def unpack (w : WordX j N L Q) : Free N L Q w.1 :=
  (fun i => (w.2.1.1 i).1, w.2.1.2.1,w.2.1.2.2,w.2.2.1,w.2.2.2)

variable (S : TreeSide γ a c (Vtx a c))
abbrev tags (j : ℕ) (y : Y) : Fin j → Fin 4 := tagAt S y

def seeds (j : ℕ) (y : Y) (i : Fin j) : Bool :=
  match (S.order y.1.1 y.1.2)[i.val]? with
  | some e => (S.tag y.1.1 y.1.2 e).2
  | none => false

def peek (w : WordX j N L Q) : (Fin j → Fin 4) × (Fin j → Bool) ×
    (Σ τ : Fin j → Fin 4, Free N L Q τ) :=
  (w.1,fun i => (w.2.1.1 i).2,⟨w.1,unpack w⟩)

variable [NeZero N] [NeZero L] [NeZero Q]
def pack (f : ∀ y : Y, Free N L Q (tags S j y)) : WordParamsX γ a c j N L Q where
  bits y e := if h : (S.order y.1.1 y.1.2).idxOf e < j then (f y).1 ⟨_,h⟩ else 0
  ex y i := if h : tags S j y i = 2 then (f y).2.1 ⟨i,h⟩ else 0
  res y i := if h : tags S j y i = 3 then (f y).2.2.1 ⟨i,h⟩ else 0
  partner y i := if h : tags S j y i = 0 then (f y).2.2.2.1 ⟨i,h⟩ else 0
  cidx y i := if h : tags S j y i = 0 ∨ tags S j y i = 1 then (f y).2.2.2.2 ⟨i,h⟩ else 0

theorem read_pack (f : ∀ y : Y, Free N L Q (tags S j y)) (y : Y)
    (len : (S.order y.1.1 y.1.2).length = j) (nd : (S.order y.1.1 y.1.2).Nodup) :
    peek (mkWordX S (pack S f) y) = (tags S j y, seeds S j y, ⟨tags S j y,f y⟩) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    have hi : i.val < (S.order y.1.1 y.1.2).length := by rw [len]; exact i.isLt
    simp only [peek,mkWordX,mkWord,seeds,List.getElem?_eq_getElem hi]
  · apply congrArg (Sigma.mk (β:=Free N L Q) (tags S j y))
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · funext i
      have hi : i.val < (S.order y.1.1 y.1.2).length := by rw [len]; exact i.isLt
      simp only [unpack,mkWordX,mkWord,pack,List.getElem?_eq_getElem hi]
      rw [dite_eq_left (by rw [nd.idxOf_getElem _ hi]; exact i.isLt)]
      exact congrArg (f y).1 (Fin.ext (nd.idxOf_getElem _ hi))
    all_goals
      funext i
      simp only [unpack,mkWordX,mkWord,pack]
      split
      · rfl
      · rename_i hn; exact (hn i.property).elim

variable {X : Type}
def bucket (Z : Finset Y) (R : Y → X) (x : X) (τ : Fin j → Fin 4) (b : Fin j → Bool) :=
  Z.filter fun y => R y = x ∧ tags S j y = τ ∧ seeds S j y = b

def addr (j : ℕ) (R : Y → X) (y : Y) := (R y,tags S j y,seeds S j y)

theorem realize (Z : Finset Y) (R : Y → X)
    (order : ∀ y ∈ Z, (S.order y.1.1 y.1.2).length = j ∧ (S.order y.1.1 y.1.2).Nodup)
    (room : ∀ x τ b, (bucket S Z R x τ b).card ≤ cap (j:=j) N L Q τ) :
    ∃ Wp : WordParamsX γ a c j N L Q, Set.InjOn (fun y => (R y, mkWordX S Wp y)) ↑Z := by
  classical
  let A := X × (Fin j → Fin 4) × (Fin j → Bool)
  let B : A → Finset Y := fun t => bucket S Z R t.1 t.2.1 t.2.2
  have em (t : A) : Nonempty (↥(B t) ↪ Free N L Q t.2.1) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe,card_free]
    exact room _ _ _
  let f := fun t => Classical.choice (em t)
  let g : ∀ t : A, Y → Free N L Q t.2.1 :=
    fun t y => if h : y ∈ B t then f t ⟨y,h⟩ else default
  let data : ∀ y : Y, Free N L Q (tags S j y) := fun y => g (addr S j R y) y
  refine ⟨pack S data,?_⟩
  intro y hy z hz hh
  obtain ⟨hr, hw⟩ := Prod.mk.inj hh
  have h := congrArg peek hw
  rw [read_pack S data y (order y hy).1 (order y hy).2,
      read_pack S data z (order z hz).1 (order z hz).2] at h
  obtain ⟨ht,hb,he⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
  have ha : addr S j R y = addr S j R z := Prod.ext hr (Prod.ext ht hb)
  have mem (w : Y) (h : w ∈ Z) : w ∈ B (addr S j R w) :=
    mem_filter.mpr ⟨h,rfl,rfl,rfl⟩
  have hy' := mem y hy
  rw [ha] at hy'
  have hh' : (⟨(addr S j R y).2.1,g (addr S j R y) y⟩ : Σ τ, Free N L Q τ) =
      ⟨(addr S j R z).2.1,g (addr S j R z) z⟩ := he
  rw [ha] at hh'
  have hg := eq_of_heq (Sigma.mk.inj hh').2
  simp only [g,dite_eq_left hy',dite_eq_left (mem z hz)] at hg
  exact congrArg Subtype.val ((f _).injective hg)
end TheoremP.Mobius.Deferred.Route
#print axioms TheoremP.Mobius.Deferred.Route.read_pack
#print axioms TheoremP.Mobius.Deferred.Route.card_free
#print axioms TheoremP.Mobius.Deferred.Route.realize
end

/-! ## D9Wide -/
/- #626, private H10. Separate chronology and independent stage profiles. -/
noncomputable section
namespace Wide626
open TheoremP.Mobius.Deferred TheoremP.Mobius.BlockCode
open Finset Classical
set_option maxHeartbeats 4000000
abbrev Mask (j a : ℕ) := ↥((univ : Finset (Fin j)).powersetCard a)
abbrev Bins (j a : ℕ) := Sym (Fin (j+2)) a
abbrev Core (j a b e : ℕ) := (Fin j → Fin 4) × Mask j a × Mask j b × Mask j e ×
    Schedule j a × Bins j j × Bins j a

lemma bins (j a p : ℕ) (hp : 1 ≤ p) :
    Fintype.card (Bins j a) * (p-1)^(j+1) ≤ p^a * p^(j+1) := by
  simpa only [Schedule626.Queue,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    one_pow,mul_one] using Schedule626.queue (j+1) a 1 p hp

lemma mask (j a p : ℕ) (hp : 1 ≤ p) :
    Fintype.card (Mask j a) * (p-1)^(j+1) ≤ p^a * p^(j+1) := by
  refine le_trans (Nat.mul_le_mul_right _ ?_) (bins j a p hp)
  simp only [Mask,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin,
    Bins,Sym.card_sym_eq_choose]
  exact Nat.choose_le_choose _ (by omega)

lemma schedule (j a : ℕ) :
    Fintype.card (Schedule j a) * (5-1)^(j+1) ≤ 5^a * 5^(j+1) := by
  refine le_trans (Nat.mul_le_mul_right _ ?_) (bins j a 5 (by decide))
  simp only [schedule_card,Bins,Sym.card_sym_eq_choose,Fintype.card_fin]
  exact Nat.choose_le_choose _ (by omega)


theorem core (j a b e : ℕ) :
    Fintype.card (Core j a b e) ≤ 240^a*128^b*64^e*29^(j+1) := by
  let D := 7*127*63*4*1*5
  let N := 4*8*128*64*5*2*2*6
  have hv := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.le_succ j))
    (Nat.mul_le_mul (mask j a 8 (by decide)) (Nat.mul_le_mul (mask j b 128 (by decide))
    (Nat.mul_le_mul (mask j e 64 (by decide)) (Nat.mul_le_mul (schedule j a)
    (Nat.mul_le_mul (bins j j 2 (by decide)) (bins j a 6 (by decide)))))))
  have h1 : Fintype.card (Core j a b e)*D^(j+1) ≤ 240^a*128^b*64^e*N^(j+1) := by
    have extend := Nat.mul_le_mul hv (by decide : 1 ≤ 2)
    simp only [Core,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,D,N,mul_pow]
    norm_num only [Nat.succ_eq_add_one,Nat.reduceSub,one_pow,mul_one] at extend
    rw [show 240 = 8*5*6 by decide,mul_pow,mul_pow]
    exact le_trans (le_of_eq (by ring)) (le_trans extend (le_of_eq (by ring)))
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by decide : 0 < D) (j+1))
  refine h1.trans ?_
  rw [mul_assoc _ (29^(j+1)),←mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : N ≤ 29*D) _)


lemma spare {j e t : ℕ} (ht : 0 < t) (hj : 2^20*t ≤ j) (he : 256*e ≤ j+1) :
    64^e*29^(j+1)*(j+2)*2^(j/16)*2^(100*t+99*(50*t)+1) ≤ 32^j := by
  have small (q : ℕ) (hq : 16 ≤ q) : 64*q+65 ≤ 2^q := by
    induction q, hq using Nat.le_induction with
    | base => decide
    | succ q _ ih => rw [pow_succ]; omega
  have ha : j+2 ≤ 2^(j/64) := le_trans (by omega) (small _ (by omega))
  have h1 : 64^e*29*(j+2)*2^(j/16)*2^(100*t+99*(50*t)+1) ≤ 2^(j/8) := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (by decide : 29 ≤ 2^5)) ha))).trans ?_
    rw [show 64 = 2^6 by decide,←pow_mul,←pow_add,←pow_add,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h2 := Nat.pow_le_pow_left (by decide : 2*29^8 ≤ 32^8) (j/8)
  rw [mul_pow,←pow_mul,←pow_mul] at h2
  have h3 := Nat.mul_le_mul h2 (Nat.pow_le_pow_left (by decide : 29 ≤ 32) (j%8))
  rw [mul_assoc,←pow_add,←pow_add,Nat.div_add_mod] at h3
  rw [pow_succ]
  exact le_trans (le_of_eq (by ring)) ((Nat.mul_le_mul_right _ h1).trans h3)


abbrev Packet (j a b e t : ℕ) :=
  Core j a b e × Fin (j+2) × Fin (2^(j/16)) × TerminalBlock t

def fit {j a b e t : ℕ} (ht : 0 < t) (hj : 2^20*t ≤ j) (he : 256*e ≤ j+1) :
    Packet j a b e t ↪ (Fin j → Fin 32) × (Fin a → Fin 240) × (Fin b → Fin 128) := by
  apply Classical.choice
  apply Function.Embedding.nonempty_of_card_le
  simp only [Packet,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  have h := Nat.mul_le_mul (core j a b e) (Nat.mul_le_mul_left (j+2)
    (Nat.mul_le_mul_left (2^(j/16)) (terminalBlock_card_le t)))
  have h' := Nat.mul_le_mul_left (240^a*128^b) (spare ht hj he)
  simp only [Core,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at h
  refine h.trans ?_
  exact le_trans (le_of_eq (by ac_rfl)) (le_trans h' (le_of_eq (by ac_rfl)))

def raw (t : ℕ) : RawSlot t × Fin 240 ↪ RegSlot t := by
  apply Classical.choice
  apply Function.Embedding.nonempty_of_card_le
  simp only [RawSlot,MarkDigit,CenterDigit,PackDigit,RegSlot,Fintype.card_prod,
    Fintype.card_sum,Fintype.card_fin,Fintype.card_bool]
  omega
end Wide626
#print axioms Wide626.fit
#print axioms Wide626.raw
end

/-! ## D9WideHistory -/
/- #626, private H10. Actual ChronoRole words and zero-permitting histograms. -/
noncomputable section
namespace Wide626
open TheoremP.Mobius.Deferred TheoremP.Mobius.BlockCode Finset Classical
variable {j a b e t : ℕ}
set_option maxHeartbeats 3000000

def symbol : ChronoRole → Fin 4
  | .inl u => u.castSucc
  | .inr (.inl u) => if u then 1 else 0
  | .inr (.inr (.inl u)) => u.castSucc
  | .inr (.inr (.inr u)) => u

lemma uniq : ∀ u v : ChronoRole, symbol u = symbol v →
    (chronoTag u = 0 ↔ chronoTag v = 0) → (chronoTag u = 1 ↔ chronoTag v = 1) →
    (chronoTag u = 2 ↔ chronoTag v = 2) → u = v := by
  rintro (x|x|x|x) (y|y|y|y) <;> simp [symbol,chronoTag] ; cases x <;> cases y <;> simp

def select (f : Fin j → ChronoRole) (r : Fin 4)
    (h : tagCount (chronoTag ∘ f) r = a) : Mask j a :=
  ⟨_,mem_powersetCard.mpr ⟨subset_univ _,h⟩⟩

lemma select_eq {f g : Fin j → ChronoRole} {r : Fin 4}
    {hf : tagCount (chronoTag ∘ f) r = a} {hg : tagCount (chronoTag ∘ g) r = a}
    (h : select f r hf = select g r hg) (i : Fin j) :
    chronoTag (f i) = r ↔ chronoTag (g i) = r := by
  have eq := congrArg Subtype.val h
  have e := Finset.ext_iff.mp eq i
  simpa [select] using e

def profile (j a : ℕ) : MarkCounts (j+1) a ↪ Bins j a :=
  (scheduleEmb _ _).trans (Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [schedule_card,Bins,Sym.card_sym_eq_choose,Fintype.card_fin]
    rw [show j+2+a-1=j+1+a by omega])))

structure History (j a b e t : ℕ) where
  roles : Fin j → ChronoRole
  stars : tagCount (chronoTag ∘ roles) 0 = a
  commits : tagCount (chronoTag ∘ roles) 1 = b
  sats : tagCount (chronoTag ∘ roles) 2 = e
  marks : Schedule j a
  endBlock : TerminalBlock t
  frames : Fin (j+2)
  events : MarkCounts (j+1) j
  lengths : MarkCounts (j+1) a
  extra : Fin (2^(j/16))

def packet (x : History j a b e t) : Packet j a b e t :=
  ((symbol ∘ x.roles,select x.roles 0 x.stars,select x.roles 1 x.commits,
    select x.roles 2 x.sats,x.marks,profile j j x.events,profile j a x.lengths),
    x.frames,x.extra,x.endBlock)

lemma inj : Function.Injective (packet (j:=j) (a:=a) (b:=b) (e:=e) (t:=t)) := by
  rintro ⟨x,hx,ix,jx,xm,xt,xf,xv,xl,xx⟩ ⟨y,hy,iy,jy,ym,yt,yf,yv,yl,yx⟩ he
  simp only [packet,Prod.mk.injEq] at he
  rcases he with ⟨⟨h,h0,h1,h2,hm,hv,hl⟩,hf,he,ht⟩
  have hr : x=y := funext fun i => uniq _ _ (congrFun h i)
    (select_eq h0 i) (select_eq h1 i) (select_eq h2 i)
  have := (profile j j).injective hv
  have := (profile j a).injective hl
  subst_vars
  rfl
end Wide626
#print axioms Wide626.inj
end

/-! ## D9WideWord -/
/- #626. Physical WordX, keeping all non-metadata payload. -/
noncomputable section
namespace Wide626
open TheoremP.Mobius.Deferred TheoremP.Mobius.BlockCode Finset Classical
variable {j t N L K : ℕ}
set_option maxHeartbeats 3500000

abbrev Data (τ : Fin j → Fin 4) (t N L K : ℕ) :=
  History j (tagCount τ 0) (tagCount τ 1) (tagCount τ 2) t ×
    (Fin (tagCount τ 0) → RawSlot t) × (Fin (tagCount τ 1) → Fin K) ×
    (Fin j → Bool) × ({i // τ i = 2} → Fin N) × ({i // τ i = 3} → Fin L) ×
    ({i // τ i = 0} → Fin N)

abbrev Slots (τ : Fin j → Fin 4) (t : ℕ) :=
    {i // τ i = 0 ∨ τ i = 1} → RegSlot t

def merge (τ : Fin j → Fin 4) (t : ℕ) :
    ((Fin (tagCount τ 0) → RegSlot t) × (Fin (tagCount τ 1) → RegSlot t)) ≃
      Slots τ t := by
  apply Fintype.equivOfCardEq
  have he : (univ.filter (fun i => τ i = 0 ∨ τ i = 1)) =
      (univ.filter (fun i => τ i = 0)) ∪ (univ.filter (fun i => τ i = 1)) := by
    ext
    simp
  have hd : Disjoint (univ.filter (fun i => τ i = 0)) (univ.filter (fun i => τ i = 1)) := by
    rw [Finset.disjoint_left]
    simp
    intro i hi
    simp [hi]
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun]
  simp only [Slots,RegSlot,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_subtype,he,Finset.card_union_of_disjoint hd,tagCount,pow_add]
  congr 2 <;> exact Fintype.card_fin _

def low (t K : ℕ) (hk : 128*K ≤ 21*2^141*t) : Fin K × Fin 128 ↪ RegSlot t := by
  apply Classical.choice
  apply Function.Embedding.nonempty_of_card_le
  simpa only [RegSlot,Fintype.card_prod,Fintype.card_fin,mul_comm K] using hk

abbrev Payload (τ : Fin j → Fin 4) (t N L : ℕ) :=
  WordData j N L τ × ({i // τ i = 0} → Fin N) × Slots τ t

def store (ht : 0 < t) (hj : 2^20*t ≤ j) (hk : 128*K ≤ 21*2^141*t)
    (τ : Fin j → Fin 4) (he : 256*tagCount τ 2 ≤ j+1)
    (x : Data τ t N L K) : Payload τ t N L :=
  let d := fit ht hj he (packet x.1)
  let v := x.2.2.2
  (((fun i => (d.1 i,v.1 i)),v.2.1,v.2.2.1),v.2.2.2,
   merge τ t ((fun i => raw t (x.2.1 i,d.2.1 i)),fun i => low t K hk (x.2.2.1 i,d.2.2 i)))


lemma recover {A B C D : Type} (f : B × C ↪ D) {x y : A → B} {v w : A → C}
    (h : (fun i => f (x i,v i)) = (fun i => f (y i,w i))) : x=y ∧ v=w :=
  ⟨funext fun i => congrArg Prod.fst (f.injective (congrFun h i)),
   funext fun i => congrArg Prod.snd (f.injective (congrFun h i))⟩

lemma store_inj (ht : 0 < t) (hj : 2^20*t ≤ j) (hk : 128*K ≤ 21*2^141*t)
    (τ : Fin j → Fin 4) (he : 256*tagCount τ 2 ≤ j+1) :
    Function.Injective (store (N:=N) (L:=L) ht hj hk τ he) := by
  rintro ⟨x,a,b,c,d,e,f⟩ ⟨y,i,k,l,m,n,o⟩ h
  simp only [store,Prod.mk.injEq,Equiv.apply_eq_iff_eq] at h
  rcases h with ⟨⟨hb,hd,he'⟩,hf,h1,h2⟩
  obtain ⟨ha,hs⟩ := recover (raw t) h1
  obtain ⟨hk',hc⟩ := recover (low t K hk) h2
  have hcl : c=l := funext fun u => congrArg Prod.snd (congrFun hb u)
  have hxy : x=y := inj ((fit ht hj he).injective
    (Prod.ext (funext fun u => congrArg Prod.fst (congrFun hb u)) (Prod.ext hs hc)))
  subst_vars
  rfl

abbrev Record (j t N L K : ℕ) := Σ τ : Fin j → Fin 4,
  {_x : Data τ t N L K // 256*tagCount τ 2 ≤ j+1}

def encode (ht : 0 < t) (hj : 2^20*t ≤ j) (hk : 128*K ≤ 21*2^141*t)
    (x : Record j t N L K) : WordX j N L (21*2^141*t) :=
  ⟨x.1,store ht hj hk x.1 x.2.2 x.2.1⟩

theorem encode_inj (ht : 0 < t) (hj : 2^20*t ≤ j) (hk : 128*K ≤ 21*2^141*t) :
    Function.Injective (encode (N:=N) (L:=L) ht hj hk) := by
  rintro ⟨τ,x,h⟩ ⟨σ,y,g⟩ he
  have he' : τ=σ := congrArg Sigma.fst he
  subst σ
  have eq := (store_inj ht hj hk τ h) (Sigma.mk.inj_iff.mp he).2.eq
  change x = y at eq
  subst y
  rfl
end Wide626
#print axioms Wide626.encode_inj
end

/-! ## D9WideRestore -/
/- #626. The #991 scheduled word as a function of the new packet.
   Fix the old Boolean delimiters to false. -/
noncomputable section
namespace Wide626
open TheoremP.Mobius TheoremP.Mobius.Deferred TheoremP.Mobius.BlockCode Finset Classical
open TheoremP.Matching
variable {j t N L K : ℕ}
set_option maxHeartbeats 4000000

def ce (τ : Fin j → Fin 4) : Fin (tagCount τ 1) ≃ {i // τ i = 1} :=
  Fintype.equivOfCardEq (by rw [Fintype.card_subtype]; exact Fintype.card_fin _)

def old (ht : 0 < t) (hj : 2^20*t ≤ j) (hk : 128*K ≤ 21*2^141*t)
    (x : Record j t N L K) : WordX j N L (21*2^141*t) :=
  let τ := x.1
  let v := x.2.val
  let u := v.2.2.2
  let p := scheduleBits _ ht hj ((fun i => (false,v.1.roles i)),v.1.endBlock,v.1.marks)
  ⟨τ,((fun i => (p.1 i,u.1 i)),u.2.1,u.2.2.1),u.2.2.2,
    fun i => if h : τ i.1 = 0 then
      let s := (Scheduled.starEnum τ).symm ⟨i.1,h⟩
      scheduleSlot t (v.2.1 s,p.2 s)
    else Fin.castLE (by omega : K ≤ 21*2^141*t)
      (v.2.2.1 ((ce τ).symm ⟨i.1,i.2.resolve_left h⟩))⟩

lemma raw_exists (ht : 0 < t) (τ : Fin j → Fin 4) (f : Fin j → RegSlot t)
    (d : Fin (tagCount τ 0) → Fin 5) :
    ∃ g : Fin (tagCount τ 0) → RawSlot t, ∀ i : Fin j, ∀ h : τ i=0,
      let s := (Scheduled.starEnum τ).symm ⟨i,h⟩
      scheduleSlot t (g s,d s) = Scheduled.put ht τ f d i := by
  have aux (i : {i // τ i=0}) : ∃ v : RawSlot t,
      scheduleSlot t (v,d ((Scheduled.starEnum τ).symm i)) = Scheduled.put ht τ f d i.1 := by
    rw [Scheduled.put,dite_eq_left i.property]
    exact ⟨_,rfl⟩
  choose w hw using aux
  refine ⟨w ∘ Scheduled.starEnum τ,fun i hi => ?_⟩
  dsimp only [Function.comp_apply]
  rw [Equiv.apply_symm_apply]
  exact hw ⟨i,hi⟩

variable {γ : Type} {m n : ℕ}
local notation "Y" => Input γ m n (Vtx m n)
local notation "Prm" => WordParamsX γ m n j N L (21 * 2^141*t)

def clocks (x : Record j t N L K) :=
  let h := x.2.val.1
  (h.frames,h.events.val,h.lengths.val,h.extra)


theorem lift (S : TreeSide γ m n (Vtx m n)) (W : Prm)
    (ht : 0 < t) (hj : 2^20*t ≤ j) (hk : 128*K ≤ 21*2^141*t)
    (roles : Y → Fin j → ChronoRole) (extra : Y → TerminalBlock t)
    (sched : ∀ y : Y, Schedule j (tagCount (tagAt S y (j:=j)) 0))
    (y : Y) (hnd : (S.order y.1.1 y.1.2).Nodup) (hlen : (S.order y.1.1 y.1.2).length=j)
    (he : 256*tagCount (tagAt S y (j:=j)) 2 ≤ j+1)
    (htot : ∀ r, tagCount (chronoTag ∘ roles y) r = tagCount (tagAt S y (j:=j)) r)
    (hc : ∀ i : Fin j, tagAt S y i=1 → (W.cidx y i).val < K)
    (nf : Fin (j+2)) (ev : MarkCounts (j+1) j)
    (fr : MarkCounts (j+1) (tagCount (tagAt S y (j:=j)) 0)) (bits : Fin (2^(j/16))) :
    ∃ x : Record j t N L K, x.1 = tagAt S y ∧ clocks x = (nf,ev.val,fr.val,bits) ∧
      old ht hj hk x = mkWordX S (Scheduled.upgrade S W ht hj
        (fun z i => (false,roles z i)) extra sched) y := by
  let τ := tagAt S y (j:=j)
  let H : History j (tagCount τ 0) (tagCount τ 1) (tagCount τ 2) t :=
    ⟨roles y,htot 0,htot 1,htot 2,sched y,extra y,nf,ev,fr,bits⟩
  let up := Scheduled.upgrade S W ht hj (fun z i => (false,roles z i)) extra sched
  let w := mkWordX S up y
  let p := scheduleBits _ ht hj ((fun i => (false,roles y i)),extra y,sched y)
  obtain ⟨g,hg⟩ := raw_exists ht τ (W.cidx y) p.2
  let u (i : {i // τ i=1}) : Fin K := ⟨(W.cidx y i.val).val,hc _ i.property⟩
  let v : Data τ t N L K := (H,g,u ∘ ce τ,fun i => (w.2.1.1 i).2,w.2.1.2.1,
    w.2.1.2.2,w.2.2.1)
  refine ⟨⟨τ,v,he⟩,rfl,rfl,?_⟩
  refine congrArg (Sigma.mk τ) (Prod.ext (Prod.ext ?_ rfl) (Prod.ext rfl ?_))
  · funext i
    refine Prod.ext ?_ rfl
    change p.1 i = (w.2.1.1 i).1
    have hi : i.1 < (S.order y.1.1 y.1.2).length := by rw [hlen]; exact i.2
    simp only [w,up,mkWordX,mkWord,Scheduled.upgrade,List.getElem?_eq_getElem hi,
      atEdge_read _ _ hnd hlen i,p]
  · funext i
    dsimp only [old,v,H,Function.comp_apply]
    by_cases h : τ i.val=0
    · rw [dite_eq_left h]
      exact hg i.val h
    · rw [dite_eq_right h,Equiv.apply_symm_apply]
      change _ = Scheduled.put ht τ (W.cidx y) p.2 i.val
      rw [Scheduled.put,dite_eq_right h]
      rfl
end Wide626
#print axioms Wide626.lift
end

/-! ## D9WideLift -/
/- #626. The #991 scheduled word as a function of the new packet.
   Fix the old Boolean delimiters to false. -/
noncomputable section
namespace Wide626
open TheoremP.Mobius TheoremP.Mobius.Deferred TheoremP.Mobius.BlockCode Finset Classical
open TheoremP.Matching
variable {j t N L K : ℕ}
set_option maxHeartbeats 4000000
variable {γ : Type} {m n : ℕ}
local notation "Y" => Input γ m n (Vtx m n)
local notation "Prm" => WordParamsX γ m n j N L (21 * 2^141*t)
theorem liftPlus (S : TreeSide γ m n (Vtx m n)) (W : Prm)
    (ht : 0 < t) (hj : 2^20*t ≤ j) (hk : 128*K ≤ 21*2^141*t)
    (roles : Y → Fin j → ChronoRole) (extra : Y → TerminalBlock t)
    (sched : ∀ y : Y, Schedule j (tagCount (tagAt S y (j:=j)) 0))
    (y : Y) (hnd : (S.order y.1.1 y.1.2).Nodup) (hlen : (S.order y.1.1 y.1.2).length=j)
    (he : 256*tagCount (tagAt S y (j:=j)) 2 ≤ j+1)
    (htot : ∀ r, tagCount (chronoTag ∘ roles y) r = tagCount (tagAt S y (j:=j)) r)
    (hc : ∀ i : Fin j, tagAt S y i=1 → (W.cidx y i).val < K)
    (nf : Fin (j+2)) (ev : MarkCounts (j+1) j)
    (fr : MarkCounts (j+1) (tagCount (tagAt S y (j:=j)) 0)) (bits : Fin (2^(j/16))) :
    ∃ x : Record j t N L K, x.1 = tagAt S y ∧ clocks x = (nf,ev.val,fr.val,bits) ∧ x.2.1.1.endBlock = extra y ∧
      old ht hj hk x = mkWordX S (Scheduled.upgrade S W ht hj
        (fun z i => (false,roles z i)) extra sched) y := by
  let τ := tagAt S y (j:=j)
  let H : History j (tagCount τ 0) (tagCount τ 1) (tagCount τ 2) t :=
    ⟨roles y,htot 0,htot 1,htot 2,sched y,extra y,nf,ev,fr,bits⟩
  let up := Scheduled.upgrade S W ht hj (fun z i => (false,roles z i)) extra sched
  let w := mkWordX S up y
  let p := scheduleBits _ ht hj ((fun i => (false,roles y i)),extra y,sched y)
  obtain ⟨g,hg⟩ := raw_exists ht τ (W.cidx y) p.2
  let u (i : {i // τ i=1}) : Fin K := ⟨(W.cidx y i.val).val,hc _ i.property⟩
  let v : Data τ t N L K := (H,g,u ∘ ce τ,fun i => (w.2.1.1 i).2,w.2.1.2.1,
    w.2.1.2.2,w.2.2.1)
  refine ⟨⟨τ,v,he⟩,rfl,rfl,rfl,?_⟩
  refine congrArg (Sigma.mk τ) (Prod.ext (Prod.ext ?_ rfl) (Prod.ext rfl ?_))
  · funext i
    refine Prod.ext ?_ rfl
    change p.1 i = (w.2.1.1 i).1
    have hi : i.1 < (S.order y.1.1 y.1.2).length := by rw [hlen]; exact i.2
    simp only [w,up,mkWordX,mkWord,Scheduled.upgrade,List.getElem?_eq_getElem hi,
      atEdge_read _ _ hnd hlen i,p]
  · funext i
    dsimp only [old,v,H,Function.comp_apply]
    by_cases h : τ i.val=0
    · rw [dite_eq_left h]
      exact hg i.val h
    · rw [dite_eq_right h,Equiv.apply_symm_apply]
      change _ = Scheduled.put ht τ (W.cidx y) p.2 i.val
      rw [Scheduled.put,dite_eq_right h]
      rfl
end Wide626
#print axioms Wide626.liftPlus
end

/-! ## D9WideFrames -/
/- #626. Recover existence, length and cut mode without any earlier source inference. -/
noncomputable section
namespace Wide626
open TheoremP.Matching TheoremP.Mobius.Stage TheoremP.Mobius.Deferred ClassFrame
variable {m b t j a : ℕ} {ι : Type} {Jt : ι → Finset (E (m+b) m)} {θ : ℝ}
local notation "Frm" => ClassFrame Jt θ t
set_option maxHeartbeats 3200000

def hist (n : ℕ) (fs : List Frm) (i : Fin n) : ℕ :=
  ((fs.map fun f => f.cs.length)[i.val]?).getD 0

lemma hist_sum (fs : List Frm) (n : ℕ) (hn : fs.length ≤ n) :
    ∑ i, hist n fs i = (collect fs).length := by
  induction fs generalizing n with
  | nil => simp [hist,collect]
  | cons f fs ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [Fin.sum_univ_succ]
      have h : (fun i : Fin n => hist (n+1) (f::fs) i.succ) = hist n fs := by
        funext i
        simp [hist]
      rw [h,ih n (by simpa using hn)]
      simp [collect,hist]

def frameCounts (fs : List Frm) (hn : fs.length ≤ j+1) (ha : (collect fs).length ≤ a) :
    MarkCounts (j+1) a := ⟨hist _ fs,(hist_sum fs _ hn).le.trans ha⟩

lemma sync (ht : 0 < t) (d d' : Feed m b t)
    (pre pre' : List Frm) (f : Frm) (fs tail' : List Frm) (n r o r' o' : ℕ)
    (hx : Ordered (pre ++ f::fs)) (hy : Ordered (pre' ++ tail'))
    (hpre : pre.length = pre'.length)
    (hn : (pre ++ f::fs).length ≤ n)
    (hl : (pre ++ f::fs).length = (pre' ++ tail').length)
    (hh : hist n (pre ++ f::fs) = hist n (pre' ++ tail'))
    (hs : (spill d ht (pre ++ f::fs) r o).isSome =
          (spill d' ht (pre' ++ tail') r' o').isSome) :
    ∃ (g : Frm) (gs : List Frm), tail' = g::gs ∧
      f.cs.length = g.cs.length ∧ f.z = g.z := by
  induction pre generalizing pre' n r o r' o' with
  | nil =>
    cases pre' with
    | cons => simp at hpre
    | nil =>
      simp only [List.nil_append] at *
      cases tail' with
      | nil => simp at hl
      | cons g gs =>
        refine ⟨g,gs,rfl,?_,?_⟩
        · have h := congrFun hh (⟨0,by simp only [List.length_cons] at hn; omega⟩ : Fin n)
          simpa [hist] using h
        · by_cases h : f.z = 0
          · by_cases k : g.z = 0
            · exact h.trans k.symm
            · have := hy.1.resolve_left k
              subst gs
              cases fs <;> simp [spill,h,k] at hl hs
          · have := hx.1.resolve_left h
            subst fs
            cases gs with
            | cons => simp at hl
            | nil =>
              by_cases k : g.z = 0
              · simp [spill,h,k] at hs
              · exact (f.kind.resolve_left h).trans (g.kind.resolve_left k).symm
  | cons x xs ih =>
    cases pre' with
    | nil => simp at hpre
    | cons y ys =>
      cases n with
      | zero => simp at hn
      | succ n =>
        simp only [List.cons_append] at *
        have hx0 := hx.1.resolve_right (by simp)
        have hy0 := hy.1.resolve_right (by intro h; rw [h] at hl; simp at hl)
        rw [spill,ite_eq_left hx0,spill,ite_eq_left hy0] at hs
        refine ih ys n _ _ _ _ hx.2.2 hy.2.2 (by simpa using hpre)
          (by simpa using hn) (by simpa using hl) ?_ hs
        funext i
        simpa [hist] using congrFun hh i.succ
end Wide626
#print axioms Wide626.sync
#print axioms Wide626.frameCounts
end

/-! ## D9WideActual -/
/- #626. Actual #991 counted layouts. Notation adapted from D9PaidImage. -/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary
open Finset Classical Matching Deferred BlockCode ClassFrame ClassFrame.Source ChronoLane

variable {m n b t : ℕ}
set_option maxHeartbeats 3200000

variable {γ : Type} {r : ℕ}

variable (ks k D : ℕ) (c : MaskCode m n b) (Lb : γ → List (Term (m+b) m))
    (i : γ × Fin (5 * 2^r + 2))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))

local notation "F" => c.family r Lb
local notation "bitF" => witnessSeedBit ks k D F query sat i
local notation "wit" => supWit ks k D (F i) query sat
local notation "tags" => commitTagF ks k D F query sat i
local notation "baseSide" => TreeSide.ofLog (fun ρ _ => F i ρ)
    (fun ρ T => UnionWitness.log (wit (Sigma.mk ρ T))) (fun ρ T => UnionWitness.used₀ (wit (Sigma.mk ρ T))) bitF tags
local notation "Y" => Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n)

local notation "Orig" => Vtx (m+b) m
local notation "Full" => E (m+b) m
local notation "Loc" => Vtx (n+b) n
local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "cs" => fun (y : Y) => centersAux (List.reverse (UnionWitness.log (wit (Sigma.fst y))))
local notation "pool" => budget ks k D c Lb i query sat
local notation "eligible" => Counted ks k D c Lb i query sat

local notation "oriented" => markCenter ks k D c Lb i query sat

variable {j L : ℕ} {Jt : Finset (E (m+b) m) → Finset (E (m+b) m)} {θ : ℝ}

local notation "base" => (fun _ : Y => ())
local notation "Prm" => WordParamsX Rs (n+b) n j (2*n) L (21 * 2^141 * t)
local notation "Frm" => ClassFrame Jt θ t

open Wide626
variable {K : ℕ}

lemma wide_frame_bound {lookup : Term (n+b) n → Finset Full}
    {family : List (Term (n+b) n)} {ev : List (ℕ ⊕ Orig)} {fs : List Frm}
    (ha : Aligned lookup family ev fs) :
    fs.length + (collect fs).length ≤ ev.length := by
  induction ha with
  | nil => simp [collect]
  | cut => simp [collect]
  | frame _ _ _ ih =>
    simp only [collect,List.flatMap_cons,List.length_append,List.length_cons,List.length_map] at *
    omega

lemma wide_totals {τ κ : Fin j → Fin 4} (h : Valid τ κ) (r : Fin 4) :
    tagCount κ r = tagCount τ r := by
  have he : (univ.filter (fun i => κ i = r)).map (route τ κ).toEmbedding =
      univ.filter (fun i => τ i = r) := by
    ext i
    obtain ⟨u,rfl⟩ := (route τ κ).surjective i
    simp [h u]
  exact (Finset.card_map (f := (route τ κ).toEmbedding)).symm.trans (congrArg Finset.card he)

local notation "off" => (fun (_ : Y) (_ : Fin j) => false)
local notation "recF" => RoleWord.records ks k D F query sat i off
local notation "κF" => RoleWord.tags ks k D F query sat i off

theorem wide_actual (ht : 0<t) (hj : 2^20*t ≤ j) (hk : 128*K ≤ 21*2^141*t)
    (W : Prm) (ds : Y → Feed m b t) (layout : Y → List Frm)
    (sched : ∀ y : Y, Schedule j (tagCount (tagAt baseSide y (j:=j)) 0))
    (y : Y) (hy : AtLayout ks k D c Lb i query sat y (layout y))
    (hyj : y.1.2.card = j) (he : 256*tagCount (tagAt baseSide y (j:=j)) 2 ≤ j+1)
    (hK : ∀ u : Fin j, κF y u = 1 → (W.cidx y u).val < K)
    (ev : MarkCounts (j+1) j) (bits : Fin (2^(j/16))) :
    ∃ x : Wide626.Record j t (2*n) L K, x.1 = tagAt baseSide y ∧
      (x.2.1.1.frames).val = (layout y).length ∧
      x.2.1.1.events = ev ∧ x.2.1.1.lengths.val = hist (j+1) (layout y) ∧
      x.2.1.1.extra = bits ∧ x.2.1.1.endBlock = spill (ds y) ht (layout y) 0 0 ∧
      Wide626.old ht hj hk x = mkWordX baseSide
        (RoleWord.assign ks k D F query sat i W ht hj ds layout off sched) y := by
  obtain ⟨hy,_,_,ha⟩ := hy
  have hc := (events_labels _ _).symm.trans ha.labels
  have len := congrArg List.length hc
  rw [List.length_map,List.length_reverse] at len
  have hl := wide_frame_bound ha
  rw [length_events,len] at hl
  have hle : (layout y).length ≤ j+1 := by
    have hh := itinerary_supWit ks k D (F i) query sat y.1 hy.1
    rw [hyj] at hh
    omega
  have hcol : (collect (layout y)).length ≤ tagCount (tagAt baseSide y (j:=j)) 0 := by
    rw [← budget_tagCount ks k D c Lb i query sat bitF y hy hyj,
      budget_card ks k D c Lb i query sat y hy]
    dsimp only
    rw [centersAux_reverse,List.length_reverse,len]
  have hv : Valid (tagAt baseSide y) (κF y) :=
    valid_supWit ks k D F query sat i bitF y hy.1 hyj (off y)
  let placed := place baseSide W κF
  let baseW := overlay baseSide placed (install ht placed ds layout)
  have low : ∀ u : Fin j, tagAt baseSide y u = 1 → (baseW.cidx y u).val < K := by
    intro u hu
    have hu' : κF y ((route (tagAt baseSide y) (κF y)).symm u) = 1 := by
      rw [← hv,Equiv.apply_symm_apply,hu]
    simp only [baseW,overlay,placed,place,hu,ite_false,ite_true,show (1:Fin 4) ≠ 0 by decide]
    exact hK _ hu'

  obtain ⟨x,hx,eq,ex,hw⟩ := liftPlus baseSide baseW ht hj hk (fun z u => (recF z u).2)
    (fun z => spill (ds z) ht (layout z) 0 0) sched y
    (RoleWord.order_spec ks k D F query sat i y hy.1 hyj).1
    (RoleWord.order_spec ks k D F query sat i y hy.1 hyj).2 he
    (wide_totals hv) low ⟨_,Nat.lt_succ_of_le hle⟩ ev (frameCounts _ hle hcol) bits
  simp only [clocks,Prod.mk.injEq] at eq
  exact ⟨x,hx,congrArg Fin.val eq.1,Subtype.ext eq.2.1,eq.2.2.1,eq.2.2.2,ex,hw⟩
end TheoremP.Mobius.Stage.Ordinary
#print axioms TheoremP.Mobius.Stage.Ordinary.wide_actual
end

/-! ## D9WideTimes -/
/- #626. Charge the selected chronological events between consecutive
   ordinary stage markers. Includes initial saturation, zero gaps and cut markers. -/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary
open Finset Classical Matching Deferred
variable {m n j : ℕ}
local notation "Log" => List (Step m n)
set_option maxHeartbeats 2500000

def offset (Q : Finset (E m n)) (l : Log) := (l.filterMap (Chrono.selected Q)).length
def dates (Q : Finset (E m n)) (l : Log) :=
  (itinerary l).map fun p => offset Q p.2

lemma dates_chain (Q : Finset (E m n)) (l : Log) :
    (dates Q l).Pairwise (· ≤ ·) ∧ ∀ v ∈ dates Q l, v ≤ offset Q l := by
  induction l with
  | nil => simp [dates,itinerary]
  | cons s l ih =>
    obtain ⟨h,h'⟩ := ih
    have hl : offset Q l ≤ offset Q (s::l) := by
      simp only [offset,List.filterMap_cons]
      cases Chrono.selected Q s <;> simp
    have aux : ∀ v ∈ dates Q l, v ≤ offset Q (s::l) := fun v hv => (h' v hv).trans hl
    by_cases hs : ∃ i, s = .stage i
    · obtain ⟨i,rfl⟩ := hs
      rw [show dates Q (.stage i::l) = dates Q l ++ [offset Q l] by
        simp [dates,itinerary]]
      refine ⟨List.pairwise_append.mpr ⟨h,by simp,?_⟩,?_⟩
      · intro a ha b hb
        rw [List.mem_singleton.mp hb]
        exact h' a ha
      · intro v hv
        rcases List.mem_append.mp hv with h1|h2
        · exact aux v h1
        · rwa [List.mem_singleton.mp h2]
    · have hx : dates Q (s::l) = dates Q l := by
        cases s <;> simp_all only [dates,itinerary]; grind
      rw [hx]
      exact ⟨h,aux⟩

def deltas : ℕ → List ℕ → List ℕ
  | _,[] => []
  | p,v::vs => (v-p)::deltas v vs

lemma delta_props (xs : List ℕ) (p : ℕ) (hs : xs.Pairwise (· ≤ ·))
    (hlo : ∀ v ∈ xs, p ≤ v) (hhi : ∀ v ∈ xs, v ≤ j) (hp : p ≤ j) :
    (deltas p xs).length = xs.length ∧ (deltas p xs).sum+p ≤ j ∧
    ∀ i v, xs[i]? = some v → ((deltas p xs).take (i+1)).sum+p=v := by
  induction xs generalizing p with
  | nil => simp [deltas,hp]
  | cons v vs ih =>
    rw [List.pairwise_cons] at hs
    have h1 := hlo v List.mem_cons_self
    have h2 := hhi v List.mem_cons_self
    obtain ⟨ha,hb,hc⟩ := ih v hs.2 hs.1 (fun _ hv => hhi _ (List.mem_cons_of_mem _ hv)) h2
    simp only [deltas,List.length_cons,List.sum_cons,ha]
    refine ⟨trivial,by omega,?_⟩
    intro i w hw
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hw
      simp
      omega
    | succ i =>
      rw [List.getElem?_cons_succ] at hw
      rw [List.take_succ_cons,List.sum_cons]
      specialize hc i w hw
      omega


def padClock (xs : List ℕ) (i : Fin (j+1)) := xs[i.val]?.getD 0

lemma padClock_sum (xs : List ℕ) (n : ℕ) :
    ∑ i : Fin n, xs[i.val]?.getD 0 ≤ xs.sum := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      rw [Fin.sum_univ_succ]
      simpa using Nat.add_le_add_left (ih xs) x

def chargeClock (Q : Finset (E m n)) (l : Log) (h : offset Q l ≤ j) :
    MarkCounts (j+1) j := by
  obtain ⟨hs,hl⟩ := dates_chain Q l
  exact ⟨padClock (deltas 0 (dates Q l)),(padClock_sum _ _).trans
    (by simpa using (delta_props (dates Q l) 0 hs (by simp)
      (fun v hv => (hl v hv).trans h) (Nat.zero_le _)).2.1)⟩

theorem recover_clock {Q Q' : Finset (E m n)} {l l' : Log}
    (h : offset Q l ≤ j) (h' : offset Q' l' ≤ j) (i : Fin (j+1))
    (eq : chargeClock Q l h = chargeClock Q' l' h')
    (p p' : ℕ × Log) (hp : (itinerary l)[i.val]? = some p)
    (hp' : (itinerary l')[i.val]? = some p') :
    offset Q p.2 = offset Q' p'.2 := by
  have step (A : Finset (E m n)) (s : Log) (hb : offset A s ≤ j) (u : ℕ × Log)
      (hu : (itinerary s)[i.val]? = some u) :
      let d := deltas 0 (dates A s)
      (d.take (i.val+1)).length = i.val+1 ∧
        (d.take (i.val+1)).sum = offset A u.2 := by
    obtain ⟨hn,ha⟩ := dates_chain A s
    obtain ⟨hx,_,hs⟩ := delta_props (dates A s) 0 hn (by simp)
      (fun v hv => (ha v hv).trans hb) (Nat.zero_le _)
    have hv : (dates A s)[i.val]? = some (offset A u.2) := by simp [dates,hu]
    have hi := List.getElem?_eq_some_iff.mp hv
    refine ⟨?_,by simpa using hs _ _ hv⟩
    rw [List.length_take,hx,min_eq_left (Nat.succ_le_of_lt hi.choose)]
  obtain ⟨hl,hs⟩ := step Q l h p hp
  obtain ⟨hl',hs'⟩ := step Q' l' h' p' hp'
  rw [← hs,← hs']
  apply congrArg List.sum
  apply List.ext_getElem (hl.trans hl'.symm)
  intro k hk hk'
  have hk0 : k < i.val+1 := hl ▸ hk
  have hv := congrFun (congrArg Subtype.val eq) (⟨k,by omega⟩ : Fin (j+1))
  rw [List.getElem_take,List.getElem_take]
  simp only [List.length_take] at hk hk'
  simpa only [chargeClock,padClock,List.getElem?_eq_getElem (lt_min_iff.mp hk).2,
    List.getElem?_eq_getElem (lt_min_iff.mp hk').2,Option.getD_some] using hv
end TheoremP.Mobius.Stage.Ordinary
#print axioms TheoremP.Mobius.Stage.Ordinary.recover_clock
end

/-! ## D9WideParams -/
/- #626 H10. Turn a wide WordX function into genuine WordParamsX.
   The physical seed bits agree because old is an actual word. -/
noncomputable section
namespace Wide626
open TheoremP.Matching TheoremP.Mobius.Deferred Classical
variable {γ : Type} {a c j N L Q K t : ℕ}
local notation "Y" => Input γ a c (Vtx a c)
set_option maxHeartbeats 1800000

def installWord [NeZero N] [NeZero L] [NeZero Q]
    (S : TreeSide γ a c (Vtx a c)) (f : Y → WordX j N L Q) :
    WordParamsX γ a c j N L Q :=
  { bits := fun y => atEdge (S.order y.1.1 y.1.2) (fun i => ((f y).2.1.1 i).1)
    ex := fun y i => if h : (f y).1 i = 2 then (f y).2.1.2.1 ⟨i,h⟩ else 0
    res := fun y i => if h : (f y).1 i = 3 then (f y).2.1.2.2 ⟨i,h⟩ else 0
    partner := fun y i => if h : (f y).1 i = 0 then (f y).2.2.1 ⟨i,h⟩ else 0
    cidx := fun y i => if h : (f y).1 i = 0 ∨ (f y).1 i = 1
      then (f y).2.2.2 ⟨i,h⟩ else 0 }

def seeds (w : WordX j N L Q) (i : Fin j) := (w.2.1.1 i).2

theorem installWord_eq [NeZero N] [NeZero L] [NeZero Q]
    (S : TreeSide γ a c (Vtx a c)) (f : Y → WordX j N L Q)
    (W : WordParamsX γ a c j N L Q) (y : Y)
    (hnd : (S.order y.1.1 y.1.2).Nodup) (hlen : (S.order y.1.1 y.1.2).length=j)
    (ht : (f y).1 = tagAt S y) (hs : seeds (f y) = seeds (mkWordX S W y)) :
    mkWordX S (installWord S f) y = f y := by
  have head : (mkWordX S (installWord S f) y).2.1.1 = (f y).2.1.1 := by
    funext i
    have hi : i.val < (S.order y.1.1 y.1.2).length := by rw [hlen]; exact i.isLt
    apply Prod.ext
    · simp only [mkWordX,mkWord,installWord,List.getElem?_eq_getElem hi,atEdge_read _ _ hnd hlen i]
    · simpa only [seeds,mkWordX,mkWord,List.getElem?_eq_getElem hi] using (congrFun hs i).symm
  simp only [mkWordX,mkWord,installWord] at head ⊢
  rw [head]
  generalize hw : f y = w at ht ⊢
  obtain ⟨τ,v⟩ := w
  change τ = tagAt S y at ht
  subst τ
  refine congrArg (Sigma.mk (tagAt S y)) (Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_))
  all_goals funext i; exact dite_eq_left i.property

/-- All inputs may have unrelated schedules and frame profiles. Only
    the earlier word must be a real mkWordX at the current input. -/
theorem install_record [NeZero N] [NeZero L] [NeZero (21*2^141*t)]
    (S : TreeSide γ a c (Vtx a c)) (f : Y → WordX j N L (21*2^141*t))
    (ht : 0 < t) (hj : 2^20*t ≤ j) (hk : 128*K ≤ 21*2^141*t)
    (y : Y) (hnd : (S.order y.1.1 y.1.2).Nodup)
    (hlen : (S.order y.1.1 y.1.2).length=j)
    (w : Record j t N L K) (W : WordParamsX γ a c j N L (21*2^141*t))
    (hf : f y = encode ht hj hk w) (ho : old ht hj hk w = mkWordX S W y) :
    mkWordX S (installWord S f) y = f y := by
  refine installWord_eq S f W y hnd hlen ?_ ?_
  · rw [hf]
    exact congrArg Sigma.fst ho
  · rw [hf,← ho]
    rfl

end Wide626
#print axioms Wide626.installWord_eq
#print axioms Wide626.install_record
end

/-! ## D9WideDense -/
/- #626, H10. Derive the 819200*t input to paid_word from ImageReady's
   JtR hypothesis. Adapts D9PHP.denseV_card and D9Fb.oddFN_CAvoidH. -/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary
open Finset Classical Matching Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF
  TheoremP.Graded.D9Assembly TheoremP.Mobius.NetData TheoremP.Graded.LocalGate MvPolynomial
  TheoremP.Light TheoremP.Light.Classes
set_option maxHeartbeats 1800000

lemma wide_odd_bound {a c : ℕ} (N : ℕ) (L : List (Term a c)) (t : ℕ)
    (hL : ∀ x ∈ L, x.H.card ≤ t) (i : ℕ) :
    ∀ x ∈ Leaves.oddFN N L i, x.H.card ≤ t := by
  have hget : ∀ j, (L.getD j Leaves.termNil).H.card ≤ t := by
    intro j
    rw [List.getD_eq_getElem?_getD]
    cases h : L[j]? with
    | none => exact Nat.zero_le t
    | some y => exact hL y (List.mem_of_getElem? h)
  intro x hx
  unfold Leaves.oddFN Leaves.oddKind at hx
  split_ifs at hx
  · exact hL x (List.mem_of_mem_take hx)
  · rw [List.mem_singleton.1 hx]; exact hget _
  · rcases List.mem_append.1 hx with h | h
    · exact hL x (List.mem_of_mem_take h)
    · rw [List.mem_singleton.1 h]; exact hget _
  · rcases List.mem_append.1 hx with h | h
    · exact hL x h
    · rw [List.mem_singleton.1 h]; exact hget _
  · rw [List.mem_singleton.1 hx]; exact Nat.zero_le t
  · simp at hx

lemma wide_dense {M B t : ℕ} (hM : 0 < M) (J : Finset (E (M+B) M))
    (hJ : (J ∩ univ ×ˢ univ).card ≤ 4096*t*M) : (denseV J).card ≤ 819200 * t := by
  obtain ⟨h1, -⟩ := dense_le J univ univ hM hJ
  have hc : (denseV J).card ≤ (heavy J univ univ ((M:ℝ)/100)).card +
      (heavyCol J univ univ ((M:ℝ)/100)).card := by
    refine (card_union_le _ _).trans ?_; simp
  have h2 : ((denseV J).card : ℝ) ≤ 819200 * t := le_trans (by exact_mod_cast hc) h1
  exact_mod_cast h2

theorem wide_fixed_bound {p d a b M r t : ℕ} {σ ι : Type} [Fintype ι] [LinearOrder ι]
    (G : Net p σ ι d) (g : σ → Bool → NetData.Mark (a+b) a)
    (τ : Restriction (a+b) a (M+b) M) (hM : 0 < M)
    (hJ : ∀ i ∈ unhit G (mkG G g) τ.fixed,
      (JtR G τ.row τ.col (mkG G g) i ∩ univ ×ˢ univ).card ≤ 4096*t*M)
    (i : ι × Fin (5 * 2^r + 2)) :
    let Hb := HbR G (mkG G g) τ.fixed τ.row τ.col
    ∀ X ∈ fixedList r (netBaseD G g τ Hb) i, X.H.card ≤ 819200*t := by
  intro Hb
  apply wide_odd_bound
  intro z hz
  obtain ⟨u,hu,rfl⟩ := netBaseD_unhit G g τ Hb i.1 z hz
  change (Hb u).card ≤ _
  rw [show Hb u = denseV (JtR G τ.row τ.col (mkG G g) u) from ite_eq_left hu]
  exact wide_dense hM _ (hJ u hu)
end TheoremP.Mobius.Stage.Ordinary
#print axioms TheoremP.Mobius.Stage.Ordinary.wide_fixed_bound
end

/-! ## D9CausalHead -/
/- Private #626. Causal prefix source and commitment rank on the #991 log.
   Uses the context and notation and local proof steps of D9NextPrefix.lean and D9NextViews.lean. -/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary
open Finset Classical Matching Deferred BlockCode ClassFrame ClassFrame.Source

variable {m n b t : ℕ}
set_option maxHeartbeats 1600000

variable {γ W : Type} {r : ℕ}

variable (ks k D : ℕ) (c : MaskCode m n b) (Lb : γ → List (Term (m+b) m))
    (i : γ × Fin (5 * 2^r + 2))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (word : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → W)
    (bit : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)

local notation "F" => c.family r Lb
local notation "wit" => supWit ks k D (F i) query sat
local notation "tags" => commitTagF ks k D F query sat i
local notation "baseSide" => TreeSide.ofLog (fun ρ _ => F i ρ)
    (fun ρ T => UnionWitness.log (wit (Sigma.mk ρ T))) (fun ρ T => UnionWitness.used₀ (wit (Sigma.mk ρ T))) bit tags
local notation "Y" => Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n)

local notation "Orig" => Vtx (m+b) m
local notation "Full" => E (m+b) m
local notation "Loc" => Vtx (n+b) n
local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "cs" => fun (y : Y) => centersAux (List.reverse (UnionWitness.log (wit (Sigma.fst y))))
local notation "pool" => budget ks k D c Lb i query sat
local notation "eligible" => Counted ks k D c Lb i query sat


local notation "oriented" => markCenter ks k D c Lb i query sat


variable {j N₂ L : ℕ} {Jt : Finset (E (m+b) m) → Finset (E (m+b) m)} {θ : ℝ}


local notation "Frm" => ClassFrame Jt θ t


local notation "Board" => Finset Full

theorem same_marker_source {ht : 0 < t} {hj : 2^20*t ≤ j}
    {y z : Y} (hy : eligible y)
    (hL : ∀ q, ∀ J ∈ Lb q, CAvoidH J)
    {bs bs' : List (List (MarkDigit t))} {R R' : Board} {w : SplitWord j N₂ L t}
    (hr : Prefixes ks k D c Lb i query sat word bit ht hj y bs R w)
    (hr' : Prefixes ks k D c Lb i query sat word bit ht hj z bs' R' w)
    {q : ℕ} {p p' : ℕ × List (Step (n+b) n)}
    (hp : (itinerary (wit y.1).log)[q]? = some p)
    (hp' : (itinerary (wit z.1).log)[q]? = some p')
    (hv : (views ks k D c Lb i query sat word bit y).take (q+1) =
          (views ks k D c Lb i query sat word bit z).take (q+1)) :
    ∃ X, sourceAt c Lb i y.1.1 p.1 = some X ∧ sourceAt c Lb i z.1.1 p'.1 = some X := by
  obtain ⟨_,_,_,hY⟩ := hr (q+1)
  obtain ⟨_,_,_,hZ⟩ := hr' (q+1)
  rw [hv,hZ] at hY
  have he := congrArg (fun u => u.2.1[q]?) (Option.some.inj hY)
  dsimp only at he
  simp only [List.getElem?_take,lt_add_one,ite_true,sources,List.getElem?_map,hp,hp',
    Option.map_some,Option.some.injEq] at he
  obtain ⟨_,hl⟩ := itinerary_mem _ _ (List.mem_of_getElem? hp)
  obtain ⟨_,X,_,hx⟩ := at_support ks k D c Lb i query sat word bit hL y hy hl
  exact ⟨X,hx,he.trans hx⟩

theorem causal_commit {K : ℕ} [NeZero K] (y : Y) (hy : eligible y)
    (hK : ∀ X ∈ fixedList r Lb i, X.H.card ≤ K)
    {q : ℕ} {J : Term (n+b) n} {e : E (n+b) n}
    (hj : (F i y.1.1)[q]? = some J)
    (he : e ∈ covering (witnessSeed ks k D F query sat i y.1.1 y.1.2) J)
    (hc : e ∈ cmts (wit y.1).log) :
    let B := (priorView ks k D c Lb i query sat word bit y []).image
    ∃ X k', sourceAt c Lb i y.1.1 q = some X ∧
      ((commitField.read B X (k' : Fin K)).bind (edgeAt B)) = some (y.1.1.edge e) := by
  intro B
  change ((c.originals r Lb i y.1.1).map (Term.pull y.1.1))[q]? = some J at hj
  rw [List.getElem?_map] at hj
  obtain ⟨X,hx,rfl⟩ := Option.map_eq_some_iff.mp hj
  obtain ⟨v,hv,hat,_⟩ := (mem_filter.mp he).2
  have hmem : X.clean ∈ (c.originals r Lb i y.1.1).map Term.clean :=
    List.mem_map_of_mem (List.mem_of_getElem? hx)
  rw [c.clean_originals] at hmem
  obtain ⟨X',hx',heq⟩ := List.mem_map.mp hmem
  have hb : X.clean.H.card ≤ K := by
    rw [← heq]
    exact hK X' (List.mem_filter.mp hx').1
  have hme : y.1.1.edge e ∈ B := by
    dsimp only [B,priorView,observed]
    rw [commit_image ks k D F query sat i word bit y hy.1]
    exact mem_union_right _ (mem_map.mpr ⟨e,mem_union_left _ hc,rfl⟩)
  have hm : IsMatching B := image_matching ks k D c Lb i query sat word bit y hy
  obtain ⟨k',hk,hf⟩ := commit_read hm X.clean ((mem_pullH _ _ _).mp hv) hme
    ((y.1.1.incident e v).mpr hat) hb
  refine ⟨X.clean,k',?_,?_⟩
  · rw [sourceAt,hx,Option.map_some]
  · rw [hk,Option.bind_some,hf]


theorem marker_gap (ρ : Rs) (l : List (Step (n+b) n))
    {lookup : Term (n+b) n → Board} {fam : List (Term (n+b) n)} {fs : List Frm}
    (ha : Aligned lookup fam (events ρ l) fs) :
    (itinerary l).length = fs.length ∨ (itinerary l).length = fs.length+1 := by
  have hh {ev : List (ℕ ⊕ Orig)} {ys : List Frm} (h : Aligned lookup fam ev ys) :
      (ev.filterMap stageNo).length = ys.length ∨
      (ev.filterMap stageNo).length = ys.length+1 := by
    induction h with
    | nil => left; rfl
    | cut => right; rfl
    | frame _ _ _ ih =>
      simp only [List.filterMap_cons, stageNo, List.filterMap_append, no_markers,
        List.nil_append, List.length_cons]
      omega
  have h := hh ha
  rwa [← stageNos,List.length_map] at h

theorem local_paid_frame [NeZero N₂] {ht : 0 < t} {hj : 2^20*t ≤ j}
    {y z : Y} (hy : eligible y) (hz : eligible z)
    {bs bs' : List (List (MarkDigit t))} {R R' : Board} {w : SplitWord j N₂ L t}
    (hr : Prefixes ks k D c Lb i query sat word bit ht hj y bs R w)
    (hr' : Prefixes ks k D c Lb i query sat word bit ht hj z bs' R' w)
    {pre pre' fs gs : List Frm} {f g : Frm} {d d' : Feed m b t}
    (hm : d.marked = R.image (oriented y)) (hm' : d'.marked = R'.image (oriented z))
    (hd : MaskAt c Lb i y.1.1) (hd' : MaskAt c Lb i z.1.1)
    (ha : Aligned c.read (F i y.1.1) (events y.1.1 (wit y.1).log) (pre ++ f::fs))
    (ha' : Aligned c.read (F i z.1.1) (events z.1.1 (wit z.1).log) (pre' ++ g::gs))
    (ho : Ordered (pre ++ f::fs)) (ho' : Ordered (pre' ++ g::gs))
    {T E₁ U₁ T' E₂ U₂ B : Board}
    {r₁ r₂ : Fin j → ChronoField} {u v : Fin j → ℕ}
    (h : BlockReads ht hj w B T E₁ U₁ d (pre ++ f::fs) r₁ u)
    (h' : BlockReads ht hj w B T' E₂ U₂ d' (pre' ++ g::gs) r₂ v)
    (hlen : (collect pre).length = (collect pre').length)
    (hobs : observations T E₁ U₁ pre = observations T' E₂ U₂ pre')
    (hsize : f.cs.length = g.cs.length) (hzf : f.z = g.z)
    (hv : (views ks k D c Lb i query sat word bit y).take (pre.length+1) =
      (views ks k D c Lb i query sat word bit z).take (pre'.length+1)) :
    f.cs.toFinset = g.cs.toFinset ∧
      classAnswers T f.cs.toFinset = classAnswers T' g.cs.toFinset ∧
      classAnswers T f.cs.toFinset ∩ E₁ = classAnswers T' g.cs.toFinset ∩ E₂ ∧
      classAnswers T f.cs.toFinset ∩ U₁ = classAnswers T' g.cs.toFinset ∩ U₂ := by
  have hsg : f.src = g.src := by
    obtain ⟨_,_,_,hY⟩ := hr (pre.length+1)
    obtain ⟨_,_,_,hZ⟩ := hr' (pre'.length+1)
    rw [hv,hZ] at hY
    have hl : pre.length = pre'.length := by
      simpa [observations] using congrArg List.length hobs
    have he := congrArg (fun u => u.2.1) (Option.some.inj hY)
    have hy' := read_mask ks k D c Lb i query sat y hd pre fs f ha
    have hz' := read_mask ks k D c Lb i query sat z hd' pre' gs g ha'
    dsimp only at he
    rw [← he,hl,hz'] at hy'
    exact (Option.some.inj hy').symm
  obtain ⟨P,hP,hsub,he⟩ := pending_paid ks k D c Lb i query sat word bit y hy hr pre fs f ha ho
  obtain ⟨P',hP',hsub',he'⟩ := pending_paid ks k D c Lb i query sat word bit z hz hr' pre' gs g ha' ho'
  have hseen : (collect pre).toFinset = (collect pre').toFinset := by
    ext x
    rw [seen_centers T E₁ U₁,seen_centers T' E₂ U₂,hobs]
  rw [hv,hseen,hP'] at hP
  cases Option.some.inj hP
  rw [← hm] at he
  rw [← hm'] at he'
  exact h.agree h' hlen hsize hzf hsg P hsub he hsub' he'


theorem logged_commit_digit {K : ℕ} [NeZero K] (y : Y) (hy : eligible y)
    (hL : ∀ q, ∀ J ∈ Lb q, CAvoidH J)
    (hK : ∀ X ∈ fixedList r Lb i, X.H.card ≤ K)
    {q : ℕ} {e : E (n+b) n} {newer mid old : List (Step (n+b) n)}
    (hl : (wit y.1).log = newer ++ .commit e :: mid ++ .stage q :: old)
    (hmid : ∀ x ∈ mid, isStageStep x = false) :
    let B := (priorView ks k D c Lb i query sat word bit y []).image
    ∃ X k', sourceAt c Lb i y.1.1 q = some X ∧
      ((commitField.read B X (k' : Fin K)).bind (edgeAt B)) = some (y.1.1.edge e) := by
  obtain ⟨_,X,_,hx⟩ := at_support ks k D c Lb i query sat word bit hL y hy
    (pre := newer ++ .commit e :: mid) (suf := old) (j := q) hl
  rw [sourceAt] at hx
  obtain ⟨Z,hz,_⟩ := Option.map_eq_some_iff.mp hx
  have hj : (F i y.1.1)[q]? = some (Term.pull y.1.1 Z) := by
    change ((c.originals r Lb i y.1.1).map (Term.pull y.1.1))[q]? = _
    rw [List.getElem?_map,hz,Option.map_some]
  obtain ⟨_,x,hs,_,hx'⟩ := commitTagF_witness ks k D F query sat i y.1.1 y.1.2 hy.1
  have cov := (root_inv _ _ _ _ _ _ _ hs).1.2.2.2.2.2.1
  have he := cov newer e mid q old (hx'.trans hl) hmid _ hj
  have hc : e ∈ cmts (wit y.1).log := by
    rw [hl,cmts_concat,cmts_concat]
    exact mem_union_left _ (mem_union_right _ (mem_insert_self _ _))
  exact causal_commit ks k D c Lb i query sat word bit y hy hK hj he hc

end TheoremP.Mobius.Stage.Ordinary
#print axioms TheoremP.Mobius.Stage.Ordinary.same_marker_source
#print axioms TheoremP.Mobius.Stage.Ordinary.causal_commit
#print axioms TheoremP.Mobius.Stage.Ordinary.marker_gap
#print axioms TheoremP.Mobius.Stage.Ordinary.local_paid_frame
#print axioms TheoremP.Mobius.Stage.Ordinary.logged_commit_digit
end

/-! ## D9CausalDates -/
/- #626. An event's marker ordinal is forced by its selected position,
   even for repeated cuts and initial or terminal stretches without markers. -/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary
open Finset Classical Matching Deferred
variable {m n j : ℕ}
local notation "Log" => List (Step m n)
set_option maxHeartbeats 1800000

theorem causal_dates_equal {Q Q' : Finset (E m n)} {l l' : Log}
    (h : offset Q l ≤ j) (h' : offset Q' l' ≤ j)
    (eq : chargeClock Q l h = chargeClock Q' l' h')
    (hsize : (itinerary l).length = (itinerary l').length)
    (hb : (itinerary l).length ≤ j+1) :
    dates Q l = dates Q' l' := by
  apply List.ext_getElem (by simp [dates,hsize])
  intro a ha ha'
  simp only [dates,List.length_map] at ha ha'
  simp only [dates,List.getElem_map]
  exact recover_clock h h' ⟨a,lt_of_lt_of_le ha hb⟩ eq _ _
    (List.getElem?_eq_getElem ha) (List.getElem?_eq_getElem ha')

theorem selected_at (Q : Finset (E m n)) (s : Step m n)
    (newer old : Log) {e : E m n} (he : Chrono.selected Q s = some e) :
    (((newer ++ s::old).filterMap (Chrono.selected Q)).reverse)[offset Q old]? = some e := by
  simp only [List.filterMap_append,List.filterMap_cons,he,List.reverse_append,List.reverse_cons,
    List.append_assoc]
  rw [List.getElem?_append_right (by simp [offset])]
  simp [offset]

theorem selected_from (Q : Finset (E m n)) (l : Log) {u : ℕ} {e : E m n}
    (hu : ((l.filterMap (Chrono.selected Q)).reverse)[u]? = some e) :
    ∃ newer s old, l = newer ++ s::old ∧ Chrono.selected Q s = some e ∧ offset Q old = u := by
  induction l with
  | nil => simp at hu
  | cons s l ih =>
    by_cases h : u < offset Q l
    · have hh : ((l.filterMap (Chrono.selected Q)).reverse)[u]? = some e := by
        cases he : Chrono.selected Q s with
        | none => simpa only [List.filterMap_cons,he] using hu
        | some a =>
          simp only [List.filterMap_cons,he,List.reverse_cons] at hu
          rwa [List.getElem?_append_left (by rw [List.length_reverse]; exact h)] at hu
      obtain ⟨newer,s',old,hl,hs,ho⟩ := ih hh
      exact ⟨s::newer,s',old,by rw [hl,List.cons_append],hs,ho⟩
    · have hl := (List.getElem?_eq_some_iff.mp hu).choose
      rw [List.length_reverse] at hl
      cases he : Chrono.selected Q s with
      | none =>
        simp only [List.filterMap_cons,he] at hl
        exact False.elim (h hl)
      | some a =>
        simp only [List.filterMap_cons,he,List.length_cons] at hl
        have hx : offset Q l = u := by unfold offset at *; omega
        have hh := selected_at Q s [] l he
        rw [List.nil_append,hx,hu] at hh
        exact ⟨[],s,l,rfl,he.trans hh.symm,hx⟩

theorem causal_owner (Q : Finset (E m n)) (s : Step m n)
    (newer old : Log) {e : E m n} (he : Chrono.selected Q s = some e) :
    ((dates Q (newer ++ s::old)).filter (fun d => decide (d ≤ offset Q old))).length =
      (itinerary old).length := by
  have hs : itinerary (s::old) = itinerary old := by
    cases s <;> first | rfl | simp [Chrono.selected,actualEdge] at he
  obtain ⟨ps,hp,hl⟩ := itinerary_suffix (s::old) newer
  have ho : (dates Q old).filter (fun d => decide (d ≤ offset Q old)) = dates Q old := by
    apply List.filter_eq_self.mpr
    exact fun d hd => decide_eq_true ((dates_chain Q old).2 d hd)
  have h₁ : (ps.map (fun p => offset Q p.2)).filter (fun d => decide (d ≤ offset Q old)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro d hd
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hd
    obtain ⟨z,hz⟩ := hl p hp'
    rw [hz]
    simp [offset,List.filterMap_append,he]
    omega
  rw [dates,hp,hs,List.map_append,List.filter_append,h₁,List.append_nil]
  rw [show ((itinerary old).map (fun p => offset Q p.2)) = dates Q old from rfl,ho]
  simp [dates]

theorem same_owner {Q Q' : Finset (E m n)} {l l' newer newer' old old' : Log}
    {s s' : Step m n} {e f : E m n}
    (hl : l = newer ++ s::old) (hl' : l' = newer' ++ s'::old')
    (he : Chrono.selected Q s = some e) (hf : Chrono.selected Q' s' = some f)
    (hd : dates Q l = dates Q' l') (hu : offset Q old = offset Q' old') :
    (itinerary old).length = (itinerary old').length := by
  rw [← causal_owner Q s newer old he,← causal_owner Q' s' newer' old' hf,← hl,← hl',hd,hu]

theorem marker_location (newer mid old : Log) (q : ℕ)
    (hmid : ∀ x ∈ mid, isStageStep x = false) :
    let before := mid ++ .stage q :: old
    (itinerary before).length = (itinerary old).length+1 ∧
      (itinerary (newer ++ before))[(itinerary old).length]? = some (q,old) := by
  intro before
  have hh : itinerary before = itinerary old ++ [(q,old)] := by
    unfold before
    induction mid with
    | nil => rfl
    | cons s mid ih =>
      have hs := hmid s List.mem_cons_self
      specialize ih (fun y hy => hmid _ (List.mem_cons_of_mem _ hy))
      cases s <;> first | exact ih | simp [isStageStep] at hs
  obtain ⟨ps,hp,_⟩ := itinerary_suffix before newer
  rw [hp,hh,List.append_assoc]
  simp

end TheoremP.Mobius.Stage.Ordinary
#print axioms TheoremP.Mobius.Stage.Ordinary.causal_dates_equal
#print axioms TheoremP.Mobius.Stage.Ordinary.selected_at
#print axioms TheoremP.Mobius.Stage.Ordinary.same_owner
#print axioms TheoremP.Mobius.Stage.Ordinary.marker_location
#print axioms TheoremP.Mobius.Stage.Ordinary.selected_from
end

/-! ## D9CausalInduct -/
/- #626. Joint clock induction without a shared parser.
   R q means agreement on the observation, source and view lists taken to q.
   E u means that nonstar positions at selected index u agree. -/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary
open Finset Classical Matching Deferred
variable {m n j : ℕ}
local notation "Log" => List (Step m n)
set_option maxHeartbeats 1800000

def ownedBefore (ds : List ℕ) (u : ℕ) := (ds.filter (fun d => decide (d ≤ u))).length

lemma owner_mono (ds : List ℕ) {u v : ℕ} (hu : u ≤ v) :
    ownedBefore ds u ≤ ownedBefore ds v := by
  induction ds with
  | nil => exact le_rfl
  | cons d ds ih =>
    unfold ownedBefore at *
    simp only [List.filter_cons]
    split_ifs <;> simp_all only [decide_eq_true_eq,List.length_cons] <;> omega

lemma owner_earlier (ds : List ℕ) (hs : ds.Pairwise (· ≤ ·)) {u d q : ℕ}
    (hq : ds[q]? = some d) (hu : u < d) : ownedBefore ds u ≤ q := by
  induction ds generalizing q with
  | nil => simp at hq
  | cons a ds ih =>
    obtain ⟨ha,ht⟩ := List.pairwise_cons.mp hs
    cases q with
    | zero =>
      simp at hq
      subst a
      unfold ownedBefore
      have hf : (d::ds).filter (fun e => decide (e ≤ u)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e he
        have : d ≤ e := by
          rcases List.mem_cons.mp he with rfl | he
          · exact le_rfl
          · exact ha _ he
        simp; omega
      rw [hf]; exact le_rfl
    | succ q =>
      specialize ih ht (q:=q) hq
      unfold ownedBefore at *
      simp only [List.filter_cons]
      split <;> (try simp only [List.length_cons]) <;> omega

lemma close_entries (ds : List ℕ) (R E : ℕ → Prop)
    (hmono : ∀ q p, p ≤ q → R q → R p)
    (he : ∀ u < j, R (ownedBefore ds u) → (∀ v < u, E v) → E u)
    {q : ℕ} (hr : R q) : ∀ u < j, ownedBefore ds u ≤ q → E u := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu ho
    exact he u hu (hmono _ _ ho hr) fun v hv =>
      ih v hv (hv.trans hu) ((owner_mono ds hv.le).trans ho)

theorem causal_induct {Q Q' : Finset (E m n)} {l l' : Log}
    (hd : dates Q l = dates Q' l') (hj : offset Q l ≤ j)
    (R E : ℕ → Prop)
    (hzero : R 0) (hmono : ∀ q p, p ≤ q → R q → R p)
    (hmarker : ∀ q p p', (itinerary l)[q]? = some p → (itinerary l')[q]? = some p' →
      offset Q p.2 = offset Q' p'.2 → R q → (∀ u < offset Q p.2, E u) → R (q+1))
    (hentry : ∀ u < j, R (ownedBefore (dates Q l) u) → (∀ v < u, E v) → E u) :
    R (itinerary l).length ∧ ∀ u < j, E u := by
  have hall : ∀ q ≤ (itinerary l).length, R q := by
    intro q
    induction q with
    | zero => exact fun _ => hzero
    | succ q ih =>
      intro hq
      have hn : q < (itinerary l).length := hq
      have hn' : q < (itinerary l').length := by
        exact hn.trans_eq (show (itinerary l).length = (itinerary l').length by
          simpa [dates] using congrArg List.length hd)
      have hp := List.getElem?_eq_getElem hn
      have hp' := List.getElem?_eq_getElem hn'
      have hdq : (dates Q l)[q]? = some (offset Q (itinerary l)[q].2) := by
        rw [dates,List.getElem?_map,hp]; rfl
      have hdate := hdq
      rw [hd,dates,List.getElem?_map,hp',Option.map_some] at hdate
      have hr := ih hn.le
      apply hmarker q _ _ hp hp' (Option.some.inj hdate.symm) hr
      intro u hu
      have hle := (dates_chain Q l).2 _ (List.mem_of_getElem? hdq)
      exact close_entries _ R E hmono hentry hr u (hu.trans_le (hle.trans hj))
        (owner_earlier _ (dates_chain Q l).1 hdq hu)
  have hr := hall _ le_rfl
  refine ⟨hr,fun u hu => close_entries _ R E hmono hentry hr u hu ?_⟩
  unfold ownedBefore
  exact List.length_filter_le _ _ |>.trans (by simp [dates])

#print axioms causal_induct
end TheoremP.Mobius.Stage.Ordinary
end

/-! ## D9CausalBarrier -/
/- #626, immediate-stop tree. We only need one directional constraint,
   not the complete stage grammar. Tree induction adapted from the
   concurrent reader's D9LateOwner.lean. -/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary.Barrier
open Finset Classical Matching Deferred
variable {m n : ℕ}
local notation "St" => State m n
local notation "Log" => List (Step m n)
local notation "Ed" => E m n
local notation "Tm" => Term m n
local notation "Vs" => Vtx m n
set_option maxHeartbeats 2000000

def late : Step m n → Prop
  | .sat .. | .absent _ | .force _ | .present _ | .stage _ => True
  | _ => False

def Clear (l : Log) : Prop :=
  ∀ mid a old, l = mid ++ a :: old → late a →
    (itinerary old).length < (itinerary l).length

def Safe (st : St) : Prop :=
  ∀ z w e hist, st.log = z ++ .star w e :: hist → Clear hist

variable {st : State m n} {l : List (Step m n)} {K : State m n → StList m n}

lemma Clear.push (h : Clear l) (a : Step m n) (ha : ¬ late a) : Clear (a::l) := by
  intro mid s old he hs
  cases mid with
  | nil =>
    cases (List.cons.inj he).1
    exact False.elim (ha hs)
  | cons b mid =>
    have hy := h mid s old (List.cons.inj he).2 hs
    cases a <;> first | exact hy | exact False.elim (ha trivial)

lemma fresh (i : ℕ) (l : Log) : Clear (.stage i :: l) := by
  intro mid a old he _
  cases mid with
  | nil =>
    rw [← (List.cons.inj he).2]
    simp [itinerary]
  | cons b mid =>
    obtain ⟨ps,hp,_⟩ := itinerary_suffix old (mid ++ [a])
    have hh : l = mid ++ a :: old := (List.cons.inj he).2
    rw [List.append_assoc,List.singleton_append,← hh] at hp
    simp [itinerary,hp]

lemma Safe.push (h : Safe st) {s : St} (a : Step m n) (he : s.log = a :: st.log)
    (ha : ∀ w e, a = .star w e → Clear st.log) : Safe s := by
  intro z w e hist hx
  rw [he] at hx
  cases z with
  | nil =>
    rw [← (List.cons.inj hx).2]
    exact ha w e (List.cons.inj hx).1
  | cons b z => exact h z w e hist (List.cons.inj hx).2

lemma Safe.cut (h : Safe st) :
    Safe {st with log := .cut st.P st.B :: st.log} :=
  h.push (.cut _ _) rfl (by simp)

private lemma commits :
    ∀ es st, Safe st → Clear st.log →
      (∀ s, Safe s → Clear s.log → ∀ x ∈ K s, Safe x) →
      ∀ x ∈ commitSt es st K, Safe x
  | [], st, h, c, hK => hK st h c
  | e :: es, st, h, c, hK => by
    simp only [commitSt]
    split_ifs
    · exact commits es st h c hK
    · exact commits es _ (h.push (.commit e) rfl (by simp)) (c.push (.commit e) (by simp [late])) hK

private lemma finish (k : ℕ) (h : Safe st)
    (hK : ∀ x ∈ K {st with log := .cut st.P st.B :: st.log}, Safe x) :
    ∀ x ∈ endBlockSt k K st, Safe x := by
  intro x hx
  simp only [endBlockSt] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  split_ifs at hx
  · simp at hx
  · exact hK _ hx

private lemma stars (Eset : Finset Ed) (sat : Bool) :
    ∀ ws st, Safe st → (sat = false → Clear st.log) →
      (∀ s, Safe s → ∀ x ∈ K s, Safe x) →
      ∀ x ∈ starBlockSt Eset sat ws st K, Safe x
  | [], st, h, _, hK => hK st h
  | w :: ws, st, h, c, hK => by
    by_cases hw : FreeV st.P w
    · simp only [starBlockSt, ite_eq_left hw]
      intro x hx
      obtain ⟨e, -, hx⟩ := List.mem_flatMap.mp hx
      let z := {st with P := insert e st.P, log := (if sat then Step.sat w e else Step.star w e) :: st.log}
      have hg : Safe z := by
        apply h.push _ rfl
        cases sat
        · exact fun _ _ _ => c rfl
        · simp
      have hz : sat = false → Clear z.log := by
        intro hb
        subst sat
        exact (c rfl).push (.star w e) (by simp [late])
      by_cases h1 : At w e ∧ ¬ Conflicts e (st.P ∪ Eset)
      · by_cases h2 : e ∈ st.B
        · simp only [ite_eq_left h1, ite_eq_left h2, List.mem_singleton] at hx
          exact hx ▸ hg
        · simp only [ite_eq_left h1, ite_eq_right h2] at hx
          exact stars Eset sat ws _ hg hz hK x hx
      · simp [ite_eq_right h1] at hx
    · simp only [starBlockSt, ite_eq_right hw]
      exact stars Eset sat ws _ h c hK

private lemma tests (Eset : Finset Ed) (k : ℕ) :
    ∀ es st, Safe st → (∀ s, Safe s → ∀ x ∈ K s, Safe x) →
      ∀ x ∈ testBlockSt Eset k es st K, Safe x
  | [], st, h, hK => hK st h
  | e :: es, st, h, hK => by
    have hnext : ∀ s, Safe s →
        ∀ x ∈ (s :: (if k ≤ s.P.card then [] else
          testBlockSt Eset k es { s with log := .cut s.P s.B :: s.log } K)), Safe x := by
      intro s hs x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hs
      split_ifs at hx
      · simp at hx
      · exact tests Eset k es _ hs.cut hK x hx
    simp only [testBlockSt]
    by_cases c1 : e ∈ st.P ∨ e ∈ st.B
    · rw [ite_eq_left c1]; exact tests Eset k es st h hK
    rw [ite_eq_right c1]
    by_cases c2 : e ∈ Eset
    · rw [ite_eq_left c2]; refine hnext _ ?_; exact h.push (.force e) rfl (by simp)
    rw [ite_eq_right c2]
    by_cases c3 : Conflicts e (st.P ∪ Eset)
    · rw [ite_eq_left c3]; refine hnext _ ?_; exact h.push (.absent e) rfl (by simp)
    rw [ite_eq_right c3]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · refine hnext _ ?_ x hx; exact h.push (.absent e) rfl (by simp)
    · refine hnext _ ?_ x hx; exact h.push (.present e) rfl (by simp)

theorem safe_tree (Eset U : Finset Ed) (k : ℕ) (fam : List Tm)
    (query : St → Tm → List Vs) (sat : St → List Vs) :
    ∀ fuel st, Safe st → ∀ x ∈ treeSt Eset U k fam query sat fuel st, Safe x
  | 0, st, h => by intro x hx; simp [treeSt] at hx; subst hx; exact h
  | fuel+1, st0, h => by
    simp only [treeSt]
    refine stars Eset true _ _ h (by simp) ?_
    intro sA hA
    refine finish k hA ?_
    let s := {sA with log := .cut sA.P sA.B :: sA.log}
    have hs : Safe s := hA.cut
    cases candidate Eset U s fam 0 with
    | none => simpa only [List.mem_singleton, forall_eq] using hs
    | some q =>
      obtain ⟨a,J⟩ := q
      have hs' : Safe {s with log := .stage a :: s.log} := hs.push (.stage a) rfl (by simp)
      refine commits _ _ hs' (fresh a _) ?_
      intro z hz hc
      refine finish k hz ?_
      refine stars Eset false _ _ hz.cut (fun _ => hc.push (.cut z.P z.B) (by simp [late])) ?_
      intro u hu
      refine finish k hu ?_
      refine tests Eset k _ _ hu.cut ?_
      intro v hv
      refine finish k hv ?_
      intro y hy
      split_ifs at hy
      · simp at hy; subst hy; exact hv.cut
      · exact safe_tree Eset U k fam query sat fuel {v with log := .cut v.P v.B :: v.log, stage := v.stage+1, processed := J :: v.processed} hv.cut y hy
theorem later_stars {b ks k D : ℕ}
    {α : Type} (F : α → List (Term (n+b) n))
    (q : α → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : α → State (n+b) n → List (Vtx (n+b) n))
    {x : Σ _ : α, Finset (E (n+b) n)}
    (ht : x.2 ∈ supportFamily n b ks k D (F x.1) (q x.1) (sat x.1))
    {pre old : List (Step (n+b) n)} {a : Step (n+b) n}
    (hl : (supWit ks k D F q sat x).log = pre ++ a :: old) (he : late a) :
    ∀ z v e mid, pre = z ++ .star v e :: mid →
       (itinerary old).length < (itinerary (mid ++ a :: old)).length := by
  rw [supWit,dite_eq_left ht] at hl
  have hx := (Classical.choose_spec (exists_cut_of_mem ht)).2.1
  have hv := safe_tree _ _ _ _ _ _ _ _ (by simp [Safe]) _ hx
  intro z v e mid hp
  rw [hp,List.append_assoc,List.cons_append] at hl
  exact hv z v e _ hl mid a old rfl he

#print axioms safe_tree
#print axioms later_stars
end TheoremP.Mobius.Stage.Ordinary.Barrier
end

/-! ## D9CausalStar -/
/- Private #626. The completed ordinary star contribution at any marker,
   test or saturation boundary of the #991 log. -/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary
open Finset Classical Matching Deferred ClassFrame ClassFrame.Source
variable {m n b t : ℕ} {ι : Type} {Jt : ι → Finset (E (m+b) m)} {θ : ℝ}
local notation "Orig" => Vtx (m+b) m
local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "Frm" => ClassFrame Jt θ t
local notation "Ev" => ℕ ⊕ Orig
local notation "Log" => List (Step (n+b) n)
local notation "Board" => Finset (E (m+b) m)
set_option maxHeartbeats 2500000

def frameLabels : List Ev → ℕ → List Orig
  | [],_ => []
  | .inl _ :: _,0 => []
  | .inl _ :: l,q+1 => frameLabels l q
  | .inr w :: l,q => w :: frameLabels l q

lemma frameLabels_prepend (cs : List Orig) (ds : List Ev) (q : ℕ) :
    frameLabels (cs.map Sum.inr ++ ds) q = cs ++ frameLabels ds q := by
  induction cs with
  | nil => rfl
  | cons w cs ih => simp only [List.map_cons,List.cons_append,frameLabels,ih]

lemma frameLabels_aligned {ds : List Ev} {fs : List Frm}
    {lookup : Term (n+b) n → ι} {fam : List (Term (n+b) n)}
    (ha : Aligned lookup fam ds fs) (q : ℕ) :
    frameLabels ds q = collect (fs.take q) := by
  induction ha generalizing q with
  | nil => simp [frameLabels,collect]
  | cut i => cases q <;> simp [frameLabels,collect]
  | frame _ _ _ ih =>
    cases q with
    | zero => rfl
    | succ q =>
      rw [frameLabels,frameLabels_prepend,ih,List.take_succ_cons]
      rfl

lemma frameLabels_split (u v : List Ev) :
    frameLabels (u ++ v) (u.filterMap stageNo).length =
      (u.filterMap starLabel) ++ frameLabels v 0 := by
  induction u with
  | nil => rfl
  | cons w u ih =>
    cases w <;> simp only [List.cons_append,List.filterMap_cons,stageNo,starLabel,
      List.length_cons,frameLabels,ih]

lemma app_events (ρ : Rs) (u v : Log) :
    events ρ (u ++ v) = events ρ v ++ events ρ u := by
  rw [← project_events,List.reverse_append,List.filterMap_append,project_events,project_events]

lemma frameLabels_empty_append (ds : List Ev)
    (h : frameLabels ds 0 = []) {x : Ev}
    (hx : ds = [] → ∃ i, x = .inl i) :
    frameLabels (ds ++ [x]) 0 = [] := by
  cases ds with
  | nil =>
    obtain ⟨i,rfl⟩ := hx rfl
    rfl
  | cons s ds =>
    cases s <;> first | rfl | simp [frameLabels] at h

lemma frameLabels_newer (ρ : Rs) (pre old : Log) (a : Step (n+b) n)
    (ha : ∀ v e, a ≠ .star v e)
    (ht : ∀ z v e mid, pre = z ++ Step.star v e :: mid →
      (itinerary old).length < (itinerary (mid ++ a :: old)).length) :
    frameLabels (events ρ (pre ++ [a])) 0 = [] := by
  induction pre with
  | nil => cases a <;> first | rfl | exact False.elim (ha _ _ rfl)
  | cons s pre ih =>
    specialize ih (fun z v e mid he => ht (s::z) v e mid (by rw [he,List.cons_append]))
    cases s with
    | stage i => exact frameLabels_empty_append _ ih (fun _ => ⟨i,rfl⟩)
    | star v e =>
      apply frameLabels_empty_append _ ih
      intro hh
      have hu := ht [] v e pre rfl
      have hx := stageNos ρ ((pre ++ [a]) ++ old)
      rw [app_events,hh,List.append_nil,← stageNos] at hx
      rw [List.append_assoc,List.singleton_append] at hx
      have he := congrArg List.length hx
      simp only [List.length_map] at he
      omega
    | _ => exact ih

theorem prior_frame_centers (ρ : Rs) {pre old l : Log} {a : Step (n+b) n}
    {lookup : Term (n+b) n → ι} {fam : List (Term (n+b) n)} {fs : List Frm}
    (hl : l = pre ++ a::old)
    (h : Aligned lookup fam (events ρ l) fs)
    (ha : ∀ v e, a ≠ .star v e)
    (ht : ∀ z v e mid, pre = z ++ Step.star v e :: mid →
      (itinerary old).length < (itinerary (mid ++ a :: old)).length) :
    (centersAux old.reverse).map ρ.vertex = collect (fs.take (itinerary old).length) := by
  have eq : l = (pre ++ [a]) ++ old := by simp [hl]
  rw [eq,app_events] at h
  have hx := frameLabels_split (events ρ old) (events ρ (pre ++ [a]))
  rw [← stageNos,List.length_map,frameLabels_newer ρ pre old a ha ht,List.append_nil,
    events_labels] at hx
  rw [centersAux_reverse,← hx,frameLabels_aligned h]


lemma starAnswers_of_suffix (ρ : Rs) {newer old l : Log}
    (hl : l = newer ++ old) {T : Finset (E (n+b) n)}
    (hs : ∀ p ∈ starPairs l, p.2 ∈ T ∧ At p.1 p.2)
    (hm : IsMatching (T.map ρ.edge)) :
    (logStars old).toFinset.map ρ.edge =
    classAnswers (T.map ρ.edge) ((centersAux old.reverse).map ρ.vertex).toFinset := by
  have hx (p) (hp : p ∈ starPairs old) : ρ.edge p.2 ∈ T.map ρ.edge ∧
      At (ρ.vertex p.1) (ρ.edge p.2) := by
    rw [hl,starPairs_append] at hs
    obtain ⟨ht,hat⟩ := hs _ (List.mem_append.mpr (.inr hp))
    exact ⟨mem_map.mpr ⟨_,ht,rfl⟩,(ρ.incident _ _).mpr hat⟩
  rw [centersAux_reverse,centersAux_eq,logStars_eq]
  ext f
  constructor
  · intro hf
    obtain ⟨x,hx',rfl⟩ := mem_map.mp hf
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx')
    refine mem_filter.mpr ⟨(hx p hp).1,_,List.mem_toFinset.mpr
      (List.mem_map_of_mem (List.mem_reverse.mpr (List.mem_map_of_mem hp))),(hx p hp).2⟩
  · intro hf
    obtain ⟨hf',v,hv,hvf⟩ := mem_filter.mp hf
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hw)
    exact mem_map.mpr ⟨p.2,List.mem_toFinset.mpr (List.mem_map_of_mem hp),
      at_unique' hm (hx p hp).1 hf' (hx p hp).2 hvf⟩

lemma collected_answers (T : Board) (f : Frm) (fs : List Frm) :
    classAnswers T (collect (f::fs)).toFinset =
      classAnswers T f.cs.toFinset ∪ classAnswers T (collect fs).toFinset := by
  ext e
  simp only [classAnswers,collect,List.flatMap_cons,List.toFinset_append,mem_filter,mem_union]
  grind

lemma observed_collect {T E₁ U₁ T' E₂ U₂ : Board} {fs gs : List Frm}
    (ho : observations T E₁ U₁ fs = observations T' E₂ U₂ gs) :
    let A := classAnswers T (collect fs).toFinset
    let B := classAnswers T' (collect gs).toFinset
    (collect fs).toFinset = (collect gs).toFinset ∧
      A = B ∧ A ∩ E₁ = B ∩ E₂ ∧ A ∩ U₁ = B ∩ U₂ := by
  induction fs generalizing gs with
  | nil =>
    cases gs with
    | nil => simp [collect,classAnswers]
    | cons g gs => simp [observations] at ho
  | cons f fs ih =>
    cases gs with
    | nil => simp [observations] at ho
    | cons g gs =>
      simp only [observations,List.map_cons,List.cons.injEq,Prod.mk.injEq] at ho
      obtain ⟨⟨hC,hA,hE,hU⟩,ht⟩ := ho
      obtain ⟨hcs,hAs,hEs,hUs⟩ := ih ht
      dsimp only
      rw [collected_answers,collected_answers]
      refine ⟨?_,congrArg₂ (· ∪ ·) hA hAs,?_,?_⟩
      · simp only [collect,List.flatMap_cons,List.toFinset_append] at hcs ⊢
        rw [hC,hcs]
      · rw [union_inter_distrib_right,union_inter_distrib_right,hE,hEs]
      · rw [union_inter_distrib_right,union_inter_distrib_right,hU,hUs]

variable {γ : Type}
variable (ks k D : ℕ) (fam : γ → List (Term (n+b) n))
    (query : γ → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : γ → State (n+b) n → List (Vtx (n+b) n))
    (x : Σ _ : γ, Finset (E (n+b) n))

theorem prior_frame_stars (ρ : Rs)
    (hx : x.2 ∈ supportFamily n b ks k D (fam x.1) (query x.1) (sat x.1))
    {pre old : Log} {a : Step (n+b) n}
    {lookup : Term (n+b) n → ι} {fs : List Frm}
    (hl : (supWit ks k D fam query sat x).log = pre ++ a::old)
    (h : Aligned lookup (fam x.1) (events ρ (supWit ks k D fam query sat x).log) fs)
    (hm : IsMatching (x.2.map ρ.edge))
    (ha : ∀ v e, a ≠ .star v e)
    (ht : ∀ z v e mid, pre = z ++ Step.star v e :: mid →
      (itinerary old).length < (itinerary (mid ++ a :: old)).length) :
    (logStars old).toFinset.map ρ.edge =
      classAnswers (x.2.map ρ.edge) (collect (fs.take (itinerary old).length)).toFinset := by
  rw [← prior_frame_centers ρ hl h ha ht]
  have hs : ∀ p ∈ starPairs (supWit ks k D fam query sat x).log, p.2 ∈ x.2 ∧ At p.1 p.2 := by
    obtain ⟨st,hst,hsub,_,hw⟩ := supWit_state ks k D fam query sat x hx
    rw [hw]
    exact fun p hp => ⟨hsub (hst.2 p hp).1,(hst.2 p hp).2⟩
  exact starAnswers_of_suffix ρ (hl.trans (show pre ++ a::old = (pre ++ [a]) ++ old by simp)) hs hm

end TheoremP.Mobius.Stage.Ordinary
#print axioms TheoremP.Mobius.Stage.Ordinary.prior_frame_centers
#print axioms TheoremP.Mobius.Stage.Ordinary.prior_frame_stars
#print axioms TheoremP.Mobius.Stage.Ordinary.observed_collect
end

/-! ## D9CausalObserved -/
/- #626, immediate-stop tree. Restore the actual prior view using only
   earlier nonstar positions and the aggregate prior class observations. -/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary.Past
open Finset Classical Matching Deferred ClassFrame ClassFrame.Source
variable {m n b t : ℕ} {ι : Type} {Jt : ι → Finset (E (m+b) m)} {θ : ℝ}
local notation "Orig" => Vtx (m+b) m
local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "Frm" => ClassFrame Jt θ t
local notation "Ed" => E (n+b) n
local notation "Log" => List (Step (n+b) n)
local notation "Board" => Finset (E (m+b) m)
set_option maxHeartbeats 2400000

def tag (l : Log) (b₁ b₂ : Ed → Bool) (e : Ed) :=
  (tagOf l b₁ (tagRestOf l b₂) e).1

def flags (l : Log) (E₀ U : Finset Ed) (e : Ed) :=
  (decide (e ∈ logP l),decide (e ∈ E₀),decide (e ∈ U))

def cut (T : Finset Ed) (l old : Log) := offset (T \ logP l) old

lemma logP_act (l : Log) (e : Ed) :
    e ∈ logP l ↔ ∃ s ∈ l, actualEdge s = some e := by
  have he : (l.filterMap actualEdge).toFinset = logP l := by
    induction l with
    | nil => rfl
    | cons s l ih =>
      cases s <;> simp only [List.filterMap_cons,actualEdge,logP,List.toFinset_cons,ih]
  rw [← he,List.mem_toFinset,List.mem_filterMap]

lemma prefix_item (T : Finset Ed) {l old pre : Log} (hl : l = pre ++ old)
    {u : ℕ} (hu : u < cut T l old) :
    ∃ e, (Chrono.sequence T l)[u]? = some e := by
  have hx : u < (Chrono.sequence T l).length := by
    unfold Chrono.sequence
    conv => rhs; arg 1; arg 1; arg 2; rw [hl]
    rw [List.length_reverse,List.filterMap_append,List.length_append]
    exact lt_of_lt_of_le hu (Nat.le_add_left _ _)
  exact ⟨_,List.getElem?_eq_getElem hx⟩

lemma logP_cut (T : Finset Ed) {l old pre : Log} (hl : l = pre ++ old) (e : Ed) :
    e ∈ logP old ↔ e ∈ logP l ∧
      ∃ u, u < cut T l old ∧ (Chrono.sequence T l)[u]? = some e := by
  let Q := T \ logP l
  let xs := (old.filterMap (Chrono.selected Q)).reverse
  let ys := (pre.filterMap (Chrono.selected Q)).reverse
  have hh : Chrono.sequence T l = xs ++ ys := by
    change (l.filterMap (Chrono.selected Q)).reverse = _
    conv => lhs; rw [hl,List.filterMap_append,List.reverse_append]
  have hc : cut T l old = xs.length := (List.length_reverse).symm
  rw [hc,hh]
  constructor
  · intro he
    have ho : e ∈ logP l := by rw [hl,logP_append]; exact mem_union_right _ he
    have hx : e ∈ xs := List.mem_reverse.mpr ((Chrono.selected_mem _ _ _).mpr
      (.inl (List.mem_filterMap.mpr ((logP_act _ _).mp he))))
    obtain ⟨u,hu,he'⟩ := List.mem_iff_getElem.mp hx
    exact ⟨ho,u,hu,by rw [List.getElem?_append_left hu,List.getElem?_eq_getElem hu,he']⟩
  · rintro ⟨he,u,hu,he'⟩
    rw [List.getElem?_append_left hu] at he'
    have hx : e ∈ xs := List.mem_of_getElem? he'
    rcases (Chrono.selected_mem _ _ _).mp (List.mem_reverse.mp hx) with h | h
    · exact (logP_act _ _).mpr (List.mem_filterMap.mp h)
    · exact False.elim ((mem_sdiff.mp h.2).2 he)

lemma old_tags {l old pre : Log} (hl : l = pre ++ old)
    (hn : (l.filterMap actualEdge).Nodup) (b₁ b₂ : Ed → Bool) {e : Ed}
    (he : e ∈ logP old) :
    (tag l b₁ b₂ e = 0 ↔ e ∈ logStars old) ∧
    (tag l b₁ b₂ e = 1 ↔ e ∈ cmts old) := by
  obtain ⟨s,hs,hse⟩ := (logP_act _ _).mp he
  have incl (x) (hx : x ∈ old) : x ∈ l := by rw [hl]; exact List.mem_append.mpr (.inr hx)
  have hstar : e ∈ logStars l.reverse ↔ e ∈ logStars old := by
    rw [mem_logStars_iff,mem_logStars_iff]
    constructor
    · rintro ⟨w,hw⟩
      have hh := actual_unique l hn (incl _ hs) (List.mem_reverse.mp hw) hse rfl
      exact ⟨w,hh ▸ hs⟩
    · rintro ⟨w,hw⟩
      exact ⟨w,List.mem_reverse.mpr (incl _ hw)⟩
  have hcm : e ∈ logCommits l ↔ e ∈ cmts old := by
    rw [cmts_eq_logCommits,List.mem_toFinset,Tested.mem_commits,Tested.mem_commits]
    constructor
    · intro h
      have hh := actual_unique l hn (incl _ hs) h hse rfl
      exact hh ▸ hs
    · exact incl _
  have hd : e ∈ logStars l.reverse → e ∉ logCommits l := by
    intro h h'
    obtain ⟨w,hw⟩ := (mem_logStars_iff _ _).mp h
    cases actual_unique l hn (List.mem_reverse.mp hw) ((Tested.mem_commits _ _).mp h')
      (e:=e) rfl rfl
  rw [← hstar,← hcm]
  unfold tag tagOf tagRestOf
  split_ifs <;> simp_all

variable {ρ ρ' : Restriction (m+b) m (n+b) n} {T T' E₁ U₁ E₂ U₂ : Finset (E (n+b) n)} {l l' old old' pre pre' : List (Step (n+b) n)}
  {b₁ b₂ b₃ b₄ : (E (n+b) n) → Bool}

def Transfer (ρ ρ' : Rs) (old old' : Log) (E₁ U₁ E₂ U₂ : Finset Ed) : Prop :=
  ∀ e ∈ logP old, ∃ f ∈ logP old', ρ.edge e = ρ'.edge f ∧
    (e ∈ cmts old ↔ f ∈ cmts old') ∧ (e ∈ E₁ ↔ f ∈ E₂) ∧ (e ∈ U₁ ↔ f ∈ U₂)

theorem transfer (hl : l = pre ++ old) (hl' : l' = pre' ++ old')
    (hn : (l.filterMap actualEdge).Nodup) (hn' : (l'.filterMap actualEdge).Nodup)
    (hc : cut T l old = cut T' l' old')
    (htag : ∀ u : ℕ, u < cut T l old → ∀ e f,
      (Chrono.sequence T l)[u]? = some e → (Chrono.sequence T' l')[u]? = some f →
      tag l b₁ b₂ e = tag l' b₃ b₄ f)
    (hfl : ∀ u : ℕ, u < cut T l old → ∀ e f,
      (Chrono.sequence T l)[u]? = some e → (Chrono.sequence T' l')[u]? = some f →
      flags l E₁ U₁ e = flags l' E₂ U₂ f)
    (hm : ∀ u : ℕ, u < cut T l old → ∀ e f,
      (Chrono.sequence T l)[u]? = some e → (Chrono.sequence T' l')[u]? = some f →
      tag l b₁ b₂ e ≠ 0 → ρ.edge e = ρ'.edge f)
    (hA : (logStars old).toFinset.map ρ.edge = (logStars old').toFinset.map ρ'.edge)
    (hE : (logStars old).toFinset.map ρ.edge ∩ E₁.map ρ.edge =
      (logStars old').toFinset.map ρ'.edge ∩ E₂.map ρ'.edge)
    (hU : (logStars old).toFinset.map ρ.edge ∩ U₁.map ρ.edge =
      (logStars old').toFinset.map ρ'.edge ∩ U₂.map ρ'.edge) :
    Transfer ρ ρ' old old' E₁ U₁ E₂ U₂ := by
  intro e he
  obtain ⟨hs,ht⟩ := old_tags hl hn b₁ b₂ he
  by_cases h0 : tag l b₁ b₂ e = 0
  · have hx : ρ.edge e ∈ (logStars old).toFinset.map ρ.edge :=
      mem_map.mpr ⟨_,List.mem_toFinset.mpr (hs.mp h0),rfl⟩
    have hy := hx
    rw [hA] at hy
    obtain ⟨f,hf,hfe⟩ := mem_map.mp hy
    have hst := List.mem_toFinset.mp hf
    have hp : f ∈ logP old' := by
      obtain ⟨w,hw⟩ := (mem_logStars_iff _ _).mp hst
      exact (logP_act _ _).mpr ⟨_,hw,rfl⟩
    obtain ⟨hs',ht'⟩ := old_tags hl' hn' b₃ b₄ hp
    have h0' := hs'.mpr hst
    refine ⟨f,hp,hfe.symm,?_,?_,?_⟩
    · rw [← ht,← ht',h0,h0']
    · have hm' := (congrArg (fun s : Board => ρ.edge e ∈ s) hE).to_iff
      rw [mem_inter,mem_inter,and_iff_right hx,and_iff_right hy] at hm'
      exact (show e ∈ E₁ ↔ ρ.edge e ∈ E₁.map ρ.edge by simp).trans
        (hm'.trans (by rw [← hfe]; simp))
    · have hm' := (congrArg (fun s : Board => ρ.edge e ∈ s) hU).to_iff
      rw [mem_inter,mem_inter,and_iff_right hx,and_iff_right hy] at hm'
      exact (show e ∈ U₁ ↔ ρ.edge e ∈ U₁.map ρ.edge by simp).trans
        (hm'.trans (by rw [← hfe]; simp))
  · obtain ⟨hp,u,hu,he'⟩ := (logP_cut T hl e).mp he
    have hu' : u < cut T' l' old' := hc ▸ hu
    obtain ⟨f,hf⟩ := prefix_item T' hl' hu'
    have heq := htag _ hu _ _ he' hf
    have hflags := hfl _ hu _ _ he' hf
    simp only [flags,Prod.mk.injEq,decide_eq_decide] at hflags
    have hp' := (logP_cut T' hl' f).mpr ⟨hflags.1.mp hp,u,hu',hf⟩
    refine ⟨f,hp',hm _ hu _ _ he' hf h0,?_,hflags.2⟩
    rw [← ht,← (old_tags hl' hn' b₃ b₄ hp').2,heq]

theorem Transfer.fields (h : Transfer ρ ρ' old old' E₁ U₁ E₂ U₂) :
    (cmts old).map ρ.edge ⊆ (cmts old').map ρ'.edge ∧
    (logP old).map ρ.edge ⊆ (logP old').map ρ'.edge ∧
    (logP old ∩ E₁ ∩ U₁).map ρ.edge ⊆ (logP old' ∩ E₂ ∩ U₂).map ρ'.edge ∧
    ((logP old ∩ E₁) \ U₁).map ρ.edge ⊆ ((logP old' ∩ E₂) \ U₂).map ρ'.edge := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨e,he,rfl⟩ := mem_map.mp hx
    obtain ⟨f,_,hf,hc,_⟩ := h e (cmts_sub_logP _ he)
    exact mem_map.mpr ⟨f,hc.mp he,hf.symm⟩
  · intro x hx
    obtain ⟨e,he,rfl⟩ := mem_map.mp hx
    obtain ⟨f,hp,hf,_⟩ := h e he
    exact mem_map.mpr ⟨f,hp,hf.symm⟩
  · intro x hx
    obtain ⟨e,he,rfl⟩ := mem_map.mp hx
    simp only [mem_inter] at he
    obtain ⟨f,hp,hf,_,hE,hU⟩ := h e he.1.1
    exact mem_map.mpr ⟨f,mem_inter.mpr ⟨mem_inter.mpr ⟨hp,hE.mp he.1.2⟩,hU.mp he.2⟩,hf.symm⟩
  · intro x hx
    obtain ⟨e,he,rfl⟩ := mem_map.mp hx
    simp only [mem_sdiff,mem_inter] at he
    obtain ⟨f,hp,hf,_,hE,hU⟩ := h e he.1.1
    exact mem_map.mpr ⟨f,mem_sdiff.mpr ⟨mem_inter.mpr ⟨hp,hE.mp he.1.2⟩,mt hU.mpr he.2⟩,hf.symm⟩


theorem agree_observed (hl : l = pre ++ old) (hl' : l' = pre' ++ old')
    (hn : (l.filterMap actualEdge).Nodup) (hn' : (l'.filterMap actualEdge).Nodup)
    (hc : cut T l old = cut T' l' old')
    (htag : ∀ u : ℕ, u < cut T l old → ∀ e f,
      (Chrono.sequence T l)[u]? = some e → (Chrono.sequence T' l')[u]? = some f →
      tag l b₁ b₂ e = tag l' b₃ b₄ f)
    (hfl : ∀ u : ℕ, u < cut T l old → ∀ e f,
      (Chrono.sequence T l)[u]? = some e → (Chrono.sequence T' l')[u]? = some f →
      flags l E₁ U₁ e = flags l' E₂ U₂ f)
    (hm : ∀ u : ℕ, u < cut T l old → ∀ e f,
      (Chrono.sequence T l)[u]? = some e → (Chrono.sequence T' l')[u]? = some f →
      tag l b₁ b₂ e ≠ 0 → ρ.edge e = ρ'.edge f)
    (hA : (logStars old).toFinset.map ρ.edge = (logStars old').toFinset.map ρ'.edge)
    (hE : (logStars old).toFinset.map ρ.edge ∩ E₁.map ρ.edge =
      (logStars old').toFinset.map ρ'.edge ∩ E₂.map ρ'.edge)
    (hU : (logStars old).toFinset.map ρ.edge ∩ U₁.map ρ.edge =
      (logStars old').toFinset.map ρ'.edge ∩ U₂.map ρ'.edge)
    (hC : ((centersAux old.reverse).map ρ.vertex).toFinset =
          ((centersAux old'.reverse).map ρ'.vertex).toFinset)
    (B : Board) : observed ρ B E₁ U₁ old = observed ρ' B E₂ U₂ old' := by
  obtain ⟨hc₁,hp₁,ha₁,hz₁⟩ := (transfer hl hl' hn hn' hc htag hfl hm hA hE hU).fields
  have h' : Transfer ρ' ρ old' old E₂ U₂ E₁ U₁ := by
    refine transfer (b₁:=b₃) (b₂:=b₄) (b₃:=b₁) (b₄:=b₂)
      hl' hl hn' hn hc.symm ?_ ?_ ?_ hA.symm hE.symm hU.symm
    · intro u hu f e hf he
      exact (htag u (hc.symm ▸ hu) e f he hf).symm
    · intro u hu f e hf he
      exact (hfl u (hc.symm ▸ hu) e f he hf).symm
    · intro u hu f e hf he hn0
      have hv : u < cut T l old := hc.symm ▸ hu
      exact (hm u hv e f he hf (by rw [htag _ hv _ _ he hf]; exact hn0)).symm
  obtain ⟨hc₂,hp₂,ha₂,hz₂⟩ := h'.fields
  unfold observed
  rw [Finset.Subset.antisymm hc₁ hc₂,hC,Finset.Subset.antisymm hp₁ hp₂,
    Finset.Subset.antisymm ha₁ ha₂,Finset.Subset.antisymm hz₁ hz₂]

variable {γ : Type} {r : ℕ}
variable (ks k D : ℕ) (c : MaskCode m n b) (Lb : γ → List (Term (m+b) m))
    (i : γ × Fin (5 * 2^r + 2))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))

local notation "F" => c.family r Lb
local notation "bitF" => witnessSeedBit ks k D F query sat i
local notation "wit" => supWit ks k D (F i) query sat
local notation "tags" => commitTagF ks k D F query sat i
local notation "side" => TreeSide.ofLog (fun ρ _ => F i ρ)
    (fun ρ T => UnionWitness.log (wit (Sigma.mk ρ T))) (fun ρ T => UnionWitness.used₀ (wit (Sigma.mk ρ T))) bitF tags
local notation "Y" => Input Rs (n+b) n (Vtx (n+b) n)
local notation "base" => (fun _ : Y => ())
local notation "dt" => EncData.ofRestriction (fun ρ T => centersAux (List.reverse (UnionWitness.log (wit (Sigma.mk ρ T))))) base
local notation "seed" => witnessSeed ks k D F query sat i
local notation "active" => witnessActive ks k D F query sat i

theorem witness_nodup (y : Y) (hy : Counted ks k D c Lb i query sat y) :
    ((wit y.1).log.filterMap actualEdge).Nodup := by
  obtain ⟨_,st,hs,_,hl⟩ := commitTagF_witness ks k D F query sat i y.1.1 y.1.2 hy.1
  change st.log = (wit y.1).log at hl
  rw [← hl]
  exact (Actual.treeSt_ind _ _ _ _ _ _ _ _ (by simp [actualOK]) _ hs).2

theorem agree_late (y z : Y) (hy : Counted ks k D c Lb i query sat y)
    (hz : Counted ks k D c Lb i query sat z)
    {a a' : Step (n+b) n}
    (hl : (wit y.1).log = pre ++ a::old)
    (hl' : (wit z.1).log = pre' ++ a'::old')
    (he : Barrier.late a) (he' : Barrier.late a')
    {J : Finset (E (m+b) m) → Finset (E (m+b) m)} {fs gs : List (ClassFrame J θ t)}
    (ha : Aligned (fun J => (c.read J)) (F i y.1.1) (events y.1.1 (wit y.1).log) fs)
    (ha' : Aligned (fun J => (c.read J)) (F i z.1.1) (events z.1.1 (wit z.1).log) gs)
    (hM : IsMatching (y.1.2.map y.1.1.edge)) (hM' : IsMatching (z.1.2.map z.1.1.edge))
    (ho : observations (y.1.2.map y.1.1.edge) ((seed y.1.1 y.1.2).map y.1.1.edge) ((active y.1.1 y.1.2).map y.1.1.edge) (fs.take (itinerary old).length) =
      observations (z.1.2.map z.1.1.edge) ((seed z.1.1 z.1.2).map z.1.1.edge) ((active z.1.1 z.1.2).map z.1.1.edge) (gs.take (itinerary old').length))
    (hB : (enc dt side y).1 = (enc dt side z).1) :
    let l := (wit y.1).log
    let l' := (wit z.1).log
    let u₀ := offset (y.1.2 \ logP l) old
    u₀ = offset (z.1.2 \ logP l') old' →
    (∀ u : ℕ, u < u₀ → ∀ e f,
      (Chrono.sequence y.1.2 l)[u]? = some e → (Chrono.sequence z.1.2 l')[u]? = some f →
      ((side).tag y.1.1 y.1.2 e).1 = ((side).tag z.1.1 z.1.2 f).1) →
    (∀ u : ℕ, u < u₀ → ∀ e f,
      (Chrono.sequence y.1.2 l)[u]? = some e → (Chrono.sequence z.1.2 l')[u]? = some f →
      flags l (seed y.1.1 y.1.2) (active y.1.1 y.1.2) e =
        flags l' (seed z.1.1 z.1.2) (active z.1.1 z.1.2) f) →
    (∀ u : ℕ, u < u₀ → ∀ e f,
      (Chrono.sequence y.1.2 l)[u]? = some e → (Chrono.sequence z.1.2 l')[u]? = some f →
      ((side).tag y.1.1 y.1.2 e).1 ≠ 0 → y.1.1.edge e = z.1.1.edge f) →
    priorView ks k D c Lb i query sat base bitF y old =
      priorView ks k D c Lb i query sat base bitF z old' := by
  intro l l' u₀ hc htag hfl hm
  have hx : ∀ v e, a ≠ .star v e := by rintro v e rfl; exact he
  have hx' : ∀ v e, a' ≠ .star v e := by rintro v e rfl; exact he'
  have ht := Barrier.later_stars (F i) query sat (x:=y.1) hy.1 hl he
  have ht' := Barrier.later_stars (F i) query sat (x:=z.1) hz.1 hl' he'
  have hst := prior_frame_stars ks k D (F i) query sat y.1 y.1.1 hy.1 hl ha hM hx ht
  have hst' := prior_frame_stars ks k D (F i) query sat z.1 z.1.1 hz.1 hl' ha' hM' hx' ht'
  obtain ⟨hC,hA,hE,hU⟩ := observed_collect ho
  have h1 : l = (pre ++ [a]) ++ old := by simp [l,hl]
  have h2 : l' = (pre' ++ [a']) ++ old' := by simp [l',hl']
  unfold priorView
  rw [hB]
  refine agree_observed (T:=y.1.2) (T':=z.1.2)
    (b₁:=bitF y.1.1 y.1.2) (b₂:=bitF y.1.1 y.1.2)
    (b₃:=bitF z.1.1 z.1.2) (b₄:=bitF z.1.1 z.1.2)
    h1 h2 (witness_nodup ks k D c Lb i query sat y hy) (witness_nodup ks k D c Lb i query sat z hz)
    hc htag hfl hm ?_ ?_ ?_ ?_ _
  · rw [hst,hst']; exact hA
  · rw [hst,hst']; exact hE
  · rw [hst,hst']; exact hU
  · rw [prior_frame_centers _ hl ha hx ht,prior_frame_centers _ hl' ha' hx' ht']; exact hC

end TheoremP.Mobius.Stage.Ordinary.Past
#print axioms TheoremP.Mobius.Stage.Ordinary.Past.agree_late
#print axioms TheoremP.Mobius.Stage.Ordinary.Past.agree_observed
end

/-! ## D9CausalAdvance -/
/- #626. Simultaneous observation and source update on real frames. -/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary
open Finset Classical Matching Deferred BlockCode ClassFrame ClassFrame.Source

variable {m n b t : ℕ}
set_option maxHeartbeats 1600000

variable {γ W : Type} {r : ℕ}

variable (ks k D : ℕ) (c : MaskCode m n b) (Lb : γ → List (Term (m+b) m))
    (i : γ × Fin (5 * 2^r + 2))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (word : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → W)
    (bit : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)

local notation "F" => c.family r Lb
local notation "wit" => supWit ks k D (F i) query sat
local notation "tags" => commitTagF ks k D F query sat i
local notation "baseSide" => TreeSide.ofLog (fun ρ _ => F i ρ)
    (fun ρ T => UnionWitness.log (wit (Sigma.mk ρ T))) (fun ρ T => UnionWitness.used₀ (wit (Sigma.mk ρ T))) bit tags
local notation "Y" => Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n)

local notation "Orig" => Vtx (m+b) m
local notation "Full" => E (m+b) m
local notation "Loc" => Vtx (n+b) n
local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "cs" => fun (y : Y) => centersAux (List.reverse (UnionWitness.log (wit (Sigma.fst y))))
local notation "pool" => budget ks k D c Lb i query sat
local notation "eligible" => Counted ks k D c Lb i query sat


local notation "oriented" => markCenter ks k D c Lb i query sat


variable {j N₂ L : ℕ} {Jt : Finset (E (m+b) m) → Finset (E (m+b) m)} {θ : ℝ}


local notation "Frm" => ClassFrame Jt θ t


local notation "Board" => Finset Full

theorem advance_paid [NeZero N₂] {ht : 0 < t} {hj : 2^20*t ≤ j}
    {y z : Y} (hy : eligible y) (hz : eligible z)
    {bs bs' : List (List (MarkDigit t))} {R R' : Board} {w : SplitWord j N₂ L t}
    (hr : Prefixes ks k D c Lb i query sat word bit ht hj y bs R w)
    (hr' : Prefixes ks k D c Lb i query sat word bit ht hj z bs' R' w)
    {ys zs : List Frm} {d d' : Feed m b t}
    (hm : d.marked = R.image (oriented y)) (hm' : d'.marked = R'.image (oriented z))
    (hd : MaskAt c Lb i y.1.1) (hd' : MaskAt c Lb i z.1.1)
    (ha : Aligned c.read (F i y.1.1) (events y.1.1 (wit y.1).log) ys)
    (ha' : Aligned c.read (F i z.1.1) (events z.1.1 (wit z.1).log) zs)
    (ho : Ordered ys) (ho' : Ordered zs)
    {T E₁ U₁ T' E₂ U₂ B : Board}
    {r₁ r₂ : Fin j → ChronoField} {u v : Fin j → ℕ}
    (h : BlockReads ht hj w B T E₁ U₁ d ys r₁ u)
    (h' : BlockReads ht hj w B T' E₂ U₂ d' zs r₂ v)
    (hn : ys.length ≤ j+1) (hl : ys.length = zs.length)
    (hh : Wide626.hist (j+1) ys = Wide626.hist (j+1) zs)
    (hs : (spill d ht ys 0 0).isSome = (spill d' ht zs 0 0).isSome)
    (q : ℕ)
    (hlen : (collect (ys.take q)).length = (collect (zs.take q)).length)
    (hobs : observations T E₁ U₁ (ys.take q) = observations T' E₂ U₂ (zs.take q))
    (hv : (views ks k D c Lb i query sat word bit y).take (q+1) =
      (views ks k D c Lb i query sat word bit z).take (q+1)) :
    (sources ks k D c Lb i query sat y).take (q+1) =
      (sources ks k D c Lb i query sat z).take (q+1) ∧
    (collect (ys.take (q+1))).length = (collect (zs.take (q+1))).length ∧
    observations T E₁ U₁ (ys.take (q+1)) = observations T' E₂ U₂ (zs.take (q+1)) := by
  constructor
  · obtain ⟨_,_,_,hY⟩ := hr (q+1)
    obtain ⟨_,_,_,hZ⟩ := hr' (q+1)
    rw [hv,hZ] at hY
    exact congrArg (fun u => u.2.1) (Option.some.inj hY).symm
  by_cases hq : q < ys.length
  · let pre := ys.take q
    let pre' := zs.take q
    have hp : pre.length = q := by simp [pre,Nat.min_eq_left hq.le]
    have hp' : pre'.length = q := by simp [pre',← hl,Nat.min_eq_left hq.le]
    let f := ys[q]
    let fs := ys.drop (q+1)
    have he : ys = pre ++ f::fs := by
      exact (List.take_append_drop q ys).symm.trans (by rw [List.drop_eq_getElem_cons hq])
    have he' : zs = pre' ++ zs.drop q := (List.take_append_drop q zs).symm
    have hr₁ := ho
    have hr₂ := ho'
    rw [he] at hr₁ hn hl hh hs
    rw [he'] at hr₂ hl hh hs
    obtain ⟨g,gs,hg,hc,hz'⟩ := Wide626.sync ht d d' pre pre' f fs (zs.drop q)
      (j+1) 0 0 0 0 hr₁ hr₂ (hp.trans hp'.symm) hn hl hh hs
    rw [hg] at he'
    rw [he] at ha ho h
    rw [he'] at ha' ho' h'
    obtain ⟨hC,hA,hE,hU⟩ := local_paid_frame ks k D c Lb i query sat word bit
      hy hz hr hr' hm hm' hd hd' ha ha' ho ho' h h' hlen hobs hc hz' (by rw [hp,hp']; exact hv)
    have ht₁ : ys.take (q+1) = pre ++ [f] := by
      conv => lhs; rw [he,← hp,List.take_append]
      simp
    have ht₂ : zs.take (q+1) = pre' ++ [g] := by
      conv => lhs; rw [he',← hp',List.take_append]
      simp
    rw [ht₁,ht₂]
    change (collect pre).length = (collect pre').length at hlen
    change observations T E₁ U₁ pre = observations T' E₂ U₂ pre' at hobs
    constructor
    · simp [collect] at hlen ⊢
      omega
    · simp only [observations,List.map_append,List.map_singleton] at hobs ⊢
      exact congrArg₂ List.append hobs (by simp only [List.cons.injEq,Prod.mk.injEq]; exact
        ⟨⟨hC,hA,hE,hU⟩,trivial⟩)
  · have hyq := Nat.le_of_not_lt hq
    rw [List.take_of_length_le hyq,List.take_of_length_le (hl ▸ hyq : zs.length ≤ q)] at hlen hobs
    rw [List.take_of_length_le (show ys.length ≤ q+1 by omega),
      List.take_of_length_le (show zs.length ≤ q+1 by omega)]
    exact ⟨hlen,hobs⟩

#print axioms advance_paid
end TheoremP.Mobius.Stage.Ordinary
end

/-! ## D9Joint -/
/- #626. Specialize causal_induct to the paid record, including cuts. -/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary
open Finset Classical Matching Deferred BlockCode ClassFrame ClassFrame.Source

variable {m n b t : ℕ}
set_option maxHeartbeats 5000000

variable {γ W : Type} {r : ℕ}

variable (ks k D : ℕ) (c : MaskCode m n b) (Lb : γ → List (Term (m+b) m))
    (i : γ × Fin (5 * 2^r + 2))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (word : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → W)
    (bit : Restriction (m+b) m (n+b) n → Finset (E (n+b) n) → E (n+b) n → Bool)

local notation "F" => c.family r Lb
local notation "wit" => supWit ks k D (F i) query sat
local notation "tags" => commitTagF ks k D F query sat i
local notation "baseSide" => TreeSide.ofLog (fun ρ _ => F i ρ)
    (fun ρ T => UnionWitness.log (wit (Sigma.mk ρ T))) (fun ρ T => UnionWitness.used₀ (wit (Sigma.mk ρ T))) bit tags
local notation "Y" => Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n)

local notation "Orig" => Vtx (m+b) m
local notation "Full" => E (m+b) m
local notation "Loc" => Vtx (n+b) n
local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "cs" => fun (y : Y) => centersAux (List.reverse (UnionWitness.log (wit (Sigma.fst y))))
local notation "pool" => budget ks k D c Lb i query sat
local notation "eligible" => Counted ks k D c Lb i query sat


local notation "oriented" => markCenter ks k D c Lb i query sat


variable {j N₂ L : ℕ} {Jt : Finset (E (m+b) m) → Finset (E (m+b) m)} {θ : ℝ}


local notation "Frm" => ClassFrame Jt θ t


local notation "Board" => Finset Full

local notation "Log" => List (Step (n+b) n)
local notation "pv" => priorView ks k D c Lb i query sat word bit
local notation "src" => sources ks k D c Lb i query sat
local notation "vs" => views ks k D c Lb i query sat word bit
local notation "wl" => (fun x : Y => UnionWitness.log (wit (Sigma.fst x)))
local notation "neg" => (fun x : Y => Sigma.snd (Sigma.fst x) \ logP (wl x))

lemma marker_index {M N : ℕ} (l : List (Step M N)) (q : ℕ)
    (p : ℕ × List (Step M N)) (h : (itinerary l)[q]? = some p) :
    (itinerary p.2).length = q := by
  induction l with
  | nil => simp [itinerary] at h
  | cons s l ih =>
    cases s <;> try exact ih h
    rename_i a
    change (itinerary l ++ [(a,l)])[q]? = some p at h
    by_cases hq : q < (itinerary l).length
    · rw [List.getElem?_append_left hq] at h
      exact ih h
    have hx := (List.getElem?_eq_some_iff.mp h).choose
    simp at hx
    have he : q = (itinerary l).length := by omega
    subst q
    simp at h
    subst p
    rfl

theorem joint_paid [NeZero N₂] {ht : 0 < t} {hj : 2^20*t ≤ j}
    {y z : Y} (hy : eligible y) (hz : eligible z)
    {bs bs' : List (List (MarkDigit t))} {R R' : Board} {w : SplitWord j N₂ L t}
    (hr : Prefixes ks k D c Lb i query sat word bit ht hj y bs R w)
    (hr' : Prefixes ks k D c Lb i query sat word bit ht hj z bs' R' w)
    {ys zs : List Frm} {d d' : Feed m b t}
    (hm : d.marked = R.image (oriented y)) (hm' : d'.marked = R'.image (oriented z))
    (hd : MaskAt c Lb i y.1.1) (hd' : MaskAt c Lb i z.1.1)
    (haFrame : Aligned c.read (F i y.1.1) (events y.1.1 (wit y.1).log) ys)
    (haFrame' : Aligned c.read (F i z.1.1) (events z.1.1 (wit z.1).log) zs)
    (ho : Ordered ys) (ho' : Ordered zs)
    {T E₁ U₁ T' E₂ U₂ B : Board}
    {r₁ r₂ : Fin j → ChronoField} {u v : Fin j → ℕ}
    (h : BlockReads ht hj w B T E₁ U₁ d ys r₁ u)
    (h' : BlockReads ht hj w B T' E₂ U₂ d' zs r₂ v)
    (hn : ys.length ≤ j+1) (hl : ys.length = zs.length)
    (hh : Wide626.hist (j+1) ys = Wide626.hist (j+1) zs)
    (hs : (spill d ht ys 0 0).isSome = (spill d' ht zs 0 0).isSome)
    (hdts : dates (neg y) (wl y) = dates (neg z) (wl z))
    (hbound : offset (neg y) (wl y) ≤ j)
    (Good : ℕ → Prop)
    (hprior : ∀ p p' : ℕ × Log, ∀ pre pre' : Log,
      wl y = pre ++ .stage p.1 :: p.2 → wl z = pre' ++ .stage p'.1 :: p'.2 →
      (itinerary p.2).length = (itinerary p'.2).length →
      offset (neg y) p.2 = offset (neg z) p'.2 →
      observations T E₁ U₁ (ys.take (itinerary p.2).length) =
        observations T' E₂ U₂ (zs.take (itinerary p'.2).length) →
      (∀ u < offset (neg y) p.2, Good u) → pv y p.2 = pv z p'.2)
    (hentry : ∀ a < j, let q := ownedBefore (dates (neg y) (wl y)) a
      (src y).take q = (src z).take q →
      observations T E₁ U₁ (ys.take q) = observations T' E₂ U₂ (zs.take q) →
      (∀ v < a, Good v) → Good a) :
    observations T E₁ U₁ ys = observations T' E₂ U₂ zs ∧ ∀ u < j, Good u := by
  let Both := fun q : ℕ => (vs y).take q = (vs z).take q ∧
    (src y).take q = (src z).take q ∧
    (collect (ys.take q)).length = (collect (zs.take q)).length ∧
    observations T E₁ U₁ (ys.take q) = observations T' E₂ U₂ (zs.take q)
  let All := fun q : ℕ => ∀ p ≤ q, Both p
  have init : All 0 := by
    intro p hp
    have : p = 0 := by omega
    subst p
    simp [Both,collect,observations]
  have mono : ∀ q p, p ≤ q → All q → All p := fun _ _ hp he _ ha => he _ (ha.trans hp)
  have step : ∀ a < j, All (ownedBefore (dates (neg y) (wl y)) a) →
      (∀ v < a, Good v) → Good a := by
    intro a ha hall
    obtain ⟨_,hc,_,ho⟩ := hall _ le_rfl
    exact hentry a ha hc ho
  have next : ∀ q p p', (itinerary (wl y))[q]? = some p →
      (itinerary (wl z))[q]? = some p' →
      offset (neg y) p.2 = offset (neg z) p'.2 → All q →
      (∀ u < offset (neg y) p.2, Good u) → All (q+1) := by
    intro q p p' hp hp' hoff hall hg a ha
    by_cases he : a ≤ q
    · exact hall a he
    have he' : a = q+1 := by omega
    subst a
    obtain ⟨hv,_,hlen,hobs⟩ := hall q le_rfl
    have hi := marker_index _ _ _ hp
    have hi' := marker_index _ _ _ hp'
    obtain ⟨pre,hpre⟩ := itinerary_mem _ _ (List.mem_of_getElem? hp)
    obtain ⟨pre',hpre'⟩ := itinerary_mem _ _ (List.mem_of_getElem? hp')
    have hv₁ := hprior p p' pre pre' hpre hpre' (hi.trans hi'.symm) hoff
      (by rw [hi,hi']; exact hobs) hg
    have hv' : (vs y).take (q+1) = (vs z).take (q+1) := by
      have eq : (vs y)[q]? = (vs z)[q]? := by
        simp only [views,List.getElem?_map,hp,hp',Option.map_some,hv₁]
      rw [List.take_add_one,List.take_add_one,hv,eq]
    exact ⟨hv',advance_paid ks k D c Lb i query sat word bit hy hz hr hr' hm hm'
      hd hd' haFrame haFrame' ho ho' h h' hn hl hh hs q hlen hobs hv'⟩
  obtain ⟨hall,hgood⟩ := causal_induct hdts hbound All Good init mono next step
  have hylen : ys.length ≤ (itinerary (wl y)).length := by
    rcases marker_gap _ _ haFrame with he|he
    · exact he.ge
    · exact (Nat.le_succ _).trans he.ge
  have hzlen := hl.symm.le.trans hylen
  have hf := (hall _ le_rfl).2.2.2
  rw [List.take_of_length_le hylen,List.take_of_length_le hzlen] at hf
  exact ⟨hf,hgood⟩

#print axioms joint_paid
end TheoremP.Mobius.Stage.Ordinary
end

/-! ## D9CausalRoles -/

/- #626. Transport of flags, tags and role-specific indices at fixed
   chronological positions. Final image equality uses aggregate class
   observations and single-position equality only for nonstar roles. -/
noncomputable section
namespace TheoremP.Mobius.Stage.RoleWord
open Finset Classical Matching Deferred BlockCode ChronoLane ClassFrame

set_option maxHeartbeats 2500000
variable {m n b r j t N₂ L : ℕ} {δ ι : Type} {Jt : ι → Finset (E (m+b) m)} {θ : ℝ}
local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "Y" => Input Rs (n+b) n (Vtx (n+b) n)
local notation "Prm" => WordParamsX Rs (n+b) n j N₂ L (21 * 2^141 * t)
local notation "Frm" => ClassFrame Jt θ t

variable (ks k D : ℕ)
    (F : δ × Fin (5 * 2^r + 2) → (Restriction (m+b) m (n+b) n) → List (Term (n+b) n))
    (query : (Restriction (m+b) m (n+b) n) → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : (Restriction (m+b) m (n+b) n) → State (n+b) n → List (Vtx (n+b) n))
    (i : δ × Fin (5 * 2^r + 2))

local notation "wit" => supWit ks k D (F i) query sat
local notation "bitF" => witnessSeedBit ks k D F query sat i
local notation "restF" => commitTagF ks k D F query sat i
local notation "K" => TreeSide.ofLog (fun ρ _ => F i ρ)
    (fun ρ T => UnionWitness.log (wit (Sigma.mk ρ T)))
    (fun ρ T => UnionWitness.used₀ (wit (Sigma.mk ρ T))) bitF restF

variable (W : WordParamsX (Restriction (m+b) m (n+b) n) (n+b) n j N₂ L (21 * 2^141 * t)) (ht : 0 < t) (hj : 2^20*t ≤ j) (ds : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → Feed m b t)
    (layout : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → List (ClassFrame Jt θ t)) (endsGroup : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n) → Fin j → Bool)
    (sched : ∀ y : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n), Schedule j (tagCount (tagAt (TreeSide.ofLog (fun ρ _ => F i ρ)
      (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ,T⟩).log)
      (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ,T⟩).used₀)
      (witnessSeedBit ks k D F query sat i) (commitTagF ks k D F query sat i)) y (j := j)) 0))

local notation "recF" => records ks k D F query sat i endsGroup
local notation "κF" => tags ks k D F query sat i endsGroup
local notation "placed" => place K W κF
local notation "baseW" => overlay K placed (install ht placed ds layout)
local notation "auxF" => (fun y => spill (ds y) ht (layout y) 0 0)

local notation "outW" => assign ks k D F query sat i W ht hj ds layout endsGroup sched

variable (y : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n)) (hy : y.1.2 ∈ supportFamily n b ks k D (F i y.1.1) (query y.1.1) (sat y.1.1))
    (hyj : y.1.2.card = j)


local notation "xs" => (fun v : Y => Chrono.sequence (Sigma.snd (Sigma.fst v))
    (UnionWitness.log (wit (Sigma.fst v))))
local notation "flags" => (fun (v : Y) (e : E (n+b) n) =>
  (decide (e ∈ logP (UnionWitness.log (wit (Sigma.fst v)))),
   decide (e ∈ witnessSeed ks k D F query sat i (Sigma.fst (Sigma.fst v)) (Sigma.snd (Sigma.fst v))),
   decide (e ∈ witnessActive ks k D F query sat i (Sigma.fst (Sigma.fst v)) (Sigma.snd (Sigma.fst v)))))

variable (z : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n)) (hz : z.1.2 ∈ supportFamily n b ks k D (F i z.1.1) (query z.1.1) (sat z.1.1))
    (hzj : z.1.2.card = j)

include hy hyj hz hzj in
theorem transport_at (hw : mkWordX K outW y = mkWordX K outW z) (u : ℕ) (e f : E (n+b) n)
    (he : (xs y)[u]? = some e) (hf : (xs z)[u]? = some f) :
    flags y e = flags z f ∧
    ((K).tag y.1.1 y.1.2 e).1 = ((K).tag z.1.1 z.1.2 f).1 ∧
    ∀ hu : u < j,
      (((K).tag y.1.1 y.1.2 e).1 = 1 → W.cidx y ⟨u,hu⟩ = W.cidx z ⟨u,hu⟩) ∧
      (((K).tag y.1.1 y.1.2 e).1 = 2 → W.ex y ⟨u,hu⟩ = W.ex z ⟨u,hu⟩) ∧
      (((K).tag y.1.1 y.1.2 e).1 = 3 → W.res y ⟨u,hu⟩ = W.res z ⟨u,hu⟩) := by
  have hl : (xs y).length = j := (Chrono.controls_supWit ks k D F query sat i _ _ hy hyj
    (bitF y.1.1 y.1.2) (endsGroup y)).2.2.1
  have hlt : u < j := by
    rw [← hl]
    by_contra! h
    rw [List.getElem?_eq_none h] at he
    contradiction
  obtain ⟨e',f',he',hf',_,hfl,htag,hindices⟩ :=
    collision_at ks k D F query sat i W ht hj ds layout endsGroup sched y hy hyj z hz hzj hw ⟨u,hlt⟩
  have hep : e' = e := Option.some.inj (he'.symm.trans he)
  have hfp : f' = f := Option.some.inj (hf'.symm.trans hf)
  subst e' f'
  exact ⟨hfl,htag,fun _ => hindices⟩

local notation "Board" => Finset (E (m+b) m)

include hy hyj hz hzj in
theorem image_of_observations {E₁ E₂ U₁ U₂ : Board} {ys zs : List Frm}
    (hc : (centersAux (wit y.1).log).reverse.map y.1.1.vertex = collect ys)
    (ho : observations (y.1.2.map y.1.1.edge) E₁ U₁ ys =
      observations (z.1.2.map z.1.1.edge) E₂ U₂ zs)
    (hrest : ∀ u : ℕ, u < j → ∀ e f, (xs y)[u]? = some e → (xs z)[u]? = some f →
      ((K).tag y.1.1 y.1.2 e).1 ≠ 0 → y.1.1.edge e = z.1.1.edge f) :
    y.1.2.map y.1.1.edge = z.1.2.map z.1.1.edge := by
  have hset : (xs y).toFinset = y.1.2 ∧ (xs y).length = j := by
    obtain ⟨_,hs,hl,_⟩ := Chrono.controls_supWit ks k D F query sat i _ _ hy hyj
      (bitF y.1.1 y.1.2) (fun _ => false)
    exact ⟨hs,hl⟩
  obtain ⟨_,hzset,_,hzget⟩ := Chrono.controls_supWit ks k D F query sat i _ _ hz hzj
    (bitF z.1.1 z.1.2) (fun _ => false)
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [card_map,card_map,hyj,hzj])
  intro g hg
  obtain ⟨e,hey,rfl⟩ := mem_map.mp hg
  by_cases h : ((K).tag y.1.1 y.1.2 e).1 = 0
  · have ha := star_in_answers y.1.1 (supWit_star_at ks k D (F i) query sat y.1 hy) hc
      (bitF y.1.1 y.1.2) (restF y.1.1 y.1.2)
      (commitTagF_ne_zero ks k D F query sat i y.1.1 y.1.2) e hey h
    rw [(Ordinary.observed_collect ho).2.1] at ha
    exact (mem_filter.mp ha).1
  have hm : e ∈ xs y := List.mem_toFinset.mp (by rw [hset.1];exact hey)
  obtain ⟨u,hu,hue⟩ := List.getElem_of_mem hm
  have huj := hu.trans_eq hset.2
  have he : (xs y)[u]? = some e := by rw [List.getElem?_eq_getElem hu,hue]
  obtain ⟨f,hf,_⟩ := hzget ⟨u,huj⟩
  refine mem_map.mpr ⟨f,?_,(hrest u huj e f he hf h).symm⟩
  rw [← hzset,List.mem_toFinset]
  exact List.mem_of_getElem? hf

#print axioms transport_at
#print axioms image_of_observations
end TheoremP.Mobius.Stage.RoleWord
end

/-! ## D9CausalClock -/
/- #626. A parity bit disambiguates trailing marker count at equal frame count. -/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary
open Finset Classical Matching Deferred BlockCode ClassFrame ClassFrame.Source

variable {m n b t : ℕ}
set_option maxHeartbeats 3200000

variable {γ : Type} {r : ℕ}

variable (ks k D : ℕ) (c : MaskCode m n b) (Lb : γ → List (Term (m+b) m))
    (i : γ × Fin (5 * 2^r + 2))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))

local notation "F" => c.family r Lb
local notation "bitF" => witnessSeedBit ks k D F query sat i
local notation "wit" => supWit ks k D (F i) query sat
local notation "Y" => Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n)

local notation "eligible" => Counted ks k D c Lb i query sat


variable {j : ℕ} {Jt : Finset (E (m+b) m) → Finset (E (m+b) m)} {θ : ℝ}


local notation "Frm" => ClassFrame Jt θ t

theorem causal_offset {y : Y} (hy : eligible y) (hyj : y.1.2.card = j) :
    offset (y.1.2 \ logP (wit y.1).log) (wit y.1).log = j := by
  obtain ⟨_,_,hs,_⟩ := Chrono.controls_supWit ks k D F query sat i _ _ hy.1 hyj
    (bitF y.1.1 y.1.2) (fun _ => false)
  rw [Chrono.sequence,List.length_reverse] at hs
  exact hs

def causalClock (y : Y) : MarkCounts (j+1) j :=
  let l := (wit y.1).log
  let Q := y.1.2 \ logP l
  if h : offset Q l ≤ j then chargeClock Q l h else ⟨fun _ => 0,by simp⟩

def causalBits (h16 : 16 ≤ j) (y : Y) : Fin (2^(j/16)) :=
  ⟨(itinerary (wit y.1).log).length % 2, by
    have hh : 2^1 ≤ (2:ℕ)^(j/16) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.mod_lt _ (show 0 < 2 by decide)).trans_le hh⟩

theorem causal_agreement (h16 : 16 ≤ j) {y z : Y} {fs gs : List Frm}
    (hy : eligible y) (hz : eligible z) (hyj : y.1.2.card = j) (hzj : z.1.2.card = j)
    (ha : Aligned c.read (F i y.1.1) (events y.1.1 (wit y.1).log) fs)
    (ha' : Aligned c.read (F i z.1.1) (events z.1.1 (wit z.1).log) gs)
    (hlen : fs.length = gs.length)
    (hev : causalClock ks k D c Lb i query sat (j:=j) y = causalClock ks k D c Lb i query sat z)
    (hbits : causalBits ks k D c Lb i query sat h16 y = causalBits ks k D c Lb i query sat h16 z) :
    dates (y.1.2 \ logP (wit y.1).log) (wit y.1).log =
      dates (z.1.2 \ logP (wit z.1).log) (wit z.1).log := by
  have ho := (causal_offset ks k D c Lb i query sat hy hyj).le
  have ho' := (causal_offset ks k D c Lb i query sat hz hzj).le
  simp only [causalClock,dite_eq_left ho,dite_eq_left ho'] at hev
  have hl := itinerary_supWit ks k D (F i) query sat y.1 hy.1
  rw [hyj] at hl
  refine causal_dates_equal ho ho' hev ?_ hl
  have he := congrArg Fin.val hbits
  dsimp only [causalBits] at he
  have hg := marker_gap y.1.1 (wit y.1).log ha
  have hg' := marker_gap z.1.1 (wit z.1).log ha'
  omega

#print axioms causal_offset
#print axioms causal_agreement
end TheoremP.Mobius.Stage.Ordinary
end

/-! ## D9Late -/

/- #626. Local decoding lemmas on the pre-#1000 chronological tree. -/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary.Late
open Finset Classical Matching Deferred
variable {m n b : ℕ} {γ : Type} {r : ℕ}
set_option maxHeartbeats 2200000
local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "Xs" => List (Term (m+b) m)
local notation "St" => State (n+b) n
local notation "Loc" => Term (n+b) n
local notation "Ed" => E (n+b) n
local notation "Full" => E (m+b) m
local notation "Vs" => Vtx (n+b) n
local notation "V" => Vtx (m+b) m
variable (c : MaskCode m n b) (Lb : γ → List (Term (m+b) m)) (i : γ × Fin (5 * 2^r + 2))

theorem checked (ks k D : ℕ) (query : Rs → St → Loc → List Vs)
    (x : Σ _ : Rs, Finset Ed) (hm : MaskAt c Lb i x.1) :
    SweepLog x.1 (c.originals r Lb i x.1)
      (supWit ks k D (c.family r Lb i) query (c.policy k) x).log := by
  refine c.supWit_checked _ _ _ _ _ _ _ rfl ?_
  intro X hX
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.mp hX
  have hf : (c.family r Lb i x.1)[a]? = some (Term.pull x.1 X) := by
    change ((c.originals r Lb i x.1).map (Term.pull x.1))[a]? = _
    rw [List.getElem?_map,ha]; rfl
  have hh := hm _ _ hf
  rw [sourceAt, ha] at hh
  exact (Option.some.inj hh).symm

theorem source_mask (ρ : Rs) {a : ℕ} {X : Term (m+b) m} {J : Loc}
    (hX : sourceAt c Lb i ρ a = some X) (hJ : (c.family r Lb i ρ)[a]? = some J) :
    J ∈ c.family r Lb i ρ ∧ J.C = ρ.residual X.C := by
  refine ⟨List.mem_of_getElem? hJ, ?_⟩
  obtain ⟨Z,hZ,rfl⟩ := Option.map_eq_some_iff.mp hX
  change ((c.originals r Lb i ρ).map (Term.pull ρ))[a]? = some J at hJ
  rw [List.getElem?_map,hZ,Option.map_some,Option.some.injEq] at hJ
  subst J
  rfl

theorem sat_congr {d : ℕ} (R P B : Finset Full)
    (xs : Xs) {cs cs' : List V} (hc : ∀ w, w ∈ cs ↔ w ∈ cs') (u : Fin d) :
    readSatAt R xs P B cs u = readSatAt R xs P B cs' u := by
  have he : peel R B cs = peel R B cs' := by
    ext e
    simp only [peel,mem_filter,hc]
  rw [readSatAt,readSatAt,he]

local notation "Log" => List (Step (n+b) n)

def recovered (ρ : Rs) (l : Log) :=
  (((itinerary l).map (fun p => sourceAt c Lb i ρ p.1)).reverse.filterMap id)

theorem recovered_sources (ρ : Rs) (l : Log) :
    recovered c Lb i ρ l = (stageOrig (c.originals r Lb i ρ) l).map Term.clean := by
  unfold recovered
  induction l with
  | nil => simp [itinerary,stageOrig]
  | cons s l ih =>
    cases s with
    | stage a =>
      cases hx : (c.originals r Lb i ρ)[a]? <;>
        simp only [itinerary, List.map_append, List.map_cons, List.map_nil, List.reverse_append,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
          List.filterMap_cons, id_eq, stageOrig, hx, sourceAt, Option.map_some,
          Option.map_none]
      · exact ih
      · exact congrArg (List.cons _) ih
    | _ => exact ih

theorem recovered_union (ρ : Rs) (l : Log) :
    unionC (recovered c Lb i ρ l) = unionC (stageOrig (c.originals r Lb i ρ) l) := by
  rw [recovered_sources,clean_union]

theorem selected_contains (Q : Finset Ed) (l : Log) :
    logP l ⊆ (l.filterMap (Chrono.selected Q)).toFinset := by
  have he : (l.filterMap actualEdge).toFinset = logP l := by
    induction l with
    | nil => rfl
    | cons s l ih => cases s <;> simp only [List.filterMap_cons,actualEdge,logP,List.toFinset_cons,ih]
  intro e hm
  rw [← he,List.mem_toFinset] at hm
  exact List.mem_toFinset.mpr ((Chrono.selected_mem _ _ _).mpr (.inl hm))

/-- A later selected digit is fresh relative to the frozen prefix. -/
theorem frozen_prefix {s : Step (n+b) n} {e : Ed} {l new mid old : Log}
    {T : Finset Ed} (h : l = new ++ s :: (mid ++ old))
    (hs : Chrono.selected (T \ logP l) s = some e)
    (hn : (Chrono.sequence T l).Nodup) (ht : (Chrono.sequence T l).toFinset = T) :
    e ∈ T ∧ logP old ⊆ T ∧ e ∉ logP old := by
  let g := Chrono.selected (T \ logP l)
  have he : Chrono.sequence T l =
      (new.filterMap g ++ e :: (mid.filterMap g ++ old.filterMap g)).reverse := by
    unfold Chrono.sequence
    change (l.filterMap g).reverse = _
    conv => lhs; rw [h]
    simp only [List.filterMap_append,List.filterMap_cons,show g s = some e from hs]
  rw [he,List.nodup_reverse] at hn
  rw [he,List.toFinset_reverse] at ht
  have hsub := selected_contains (T \ logP l) old
  have hn' := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1
  refine ⟨?_,?_,?_⟩
  · rw [← ht,List.mem_toFinset]
    exact List.mem_append.mpr (.inr List.mem_cons_self)
  · intro f hf
    rw [← ht,List.mem_toFinset]
    exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _
      (List.mem_append.mpr (.inr (List.mem_toFinset.mp (hsub hf))))))
  · intro hf
    exact hn' (List.mem_append.mpr (.inr (List.mem_toFinset.mp (hsub hf))))

#print axioms checked
#print axioms source_mask
#print axioms sat_congr
#print axioms recovered_union
#print axioms frozen_prefix
end TheoremP.Mobius.Stage.Ordinary.Late
end

/-! ## D9LateRead -/
/- #626. Frozen-post-star residual read from a selected suffix. -/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary.Late
open Finset Classical Matching Deferred
variable {m n b : ℕ} {γ : Type} {r : ℕ}
set_option maxHeartbeats 2200000
variable (ks k D : ℕ) (c : MaskCode m n b) (Lb : γ → List (Term (m+b) m))
    (i : γ × Fin (5 * 2^r + 2))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))

local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "St" => State (n+b) n
local notation "Loc" => Term (n+b) n
local notation "Ed" => E (n+b) n
local notation "Full" => E (m+b) m
local notation "Vs" => Vtx (n+b) n
local notation "V" => Vtx (m+b) m
local notation "Log" => List (Step (n+b) n)
local notation "F" => c.family r Lb
local notation "sat" => c.policy k
local notation "bit" => witnessSeedBit ks k D F query sat i
local notation "tags" => commitTagF ks k D F query sat i
local notation "wit" => supWit ks k D (F i) query sat
local notation "S" => TreeSide.ofLog (fun ρ _ => F i ρ)
    (fun ρ T => UnionWitness.log (wit (Sigma.mk ρ T))) (fun ρ T => UnionWitness.used₀ (wit (Sigma.mk ρ T))) bit tags
local notation "Y" => Input Rs (n+b) n Vs
local notation "dt" => EncData.ofRestriction (fun ρ T => centersAux (List.reverse (UnionWitness.log (wit (Sigma.mk ρ T))))) (fun _ : Y => ())

theorem late_residual [NeZero (n/4096)]
    (y : Y) (hy : Counted ks k D c Lb i query sat y)
    (hcap : ClassRemainder (F i y.1.1) (n/4096) (query y.1.1))
    {a : ℕ} {X : Term (m+b) m} {J : Loc}
    (hx : sourceAt c Lb i y.1.1 a = some X) (hj : (F i y.1.1)[a]? = some J)
    {st postS : St} {l mid newer : Log}
    (hs : StarSegment (query y.1.1 st J) st postS l)
    (hc : ∀ w ∈ query y.1.1 st J, ¬ FreeV postS.P w)
    (hp : postS.P = logP postS.log)
    {s : Step (n+b) n} {e : Ed}
    (hl : (wit y.1).log = newer ++ s :: (mid ++ postS.log))
    (he : Chrono.selected (y.1.2 \ logP (wit y.1).log) s = some e)
    (hmem : e ∈ J.C)
    (htag : ((S).tag y.1.1 y.1.2 e).1 = 3) :
    let R := (enc dt S y).1 ∪ postS.P.map y.1.1.edge
    let f := y.1.1.edge e
    resField.read R X.C (resField.idx (n/4096) R X.C f) = some f := by
  obtain ⟨hn,ht,_⟩ := Chrono.controls_supWit ks k D F query sat i _ _ hy.1
      (j := y.1.2.card) rfl (bit y.1.1 y.1.2) (fun _ => false)
  obtain ⟨hm,hsub,hfresh⟩ := frozen_prefix hl he hn ht
  rw [← hp] at hsub hfresh
  obtain ⟨hJ,hC⟩ := source_mask c Lb i _ hx hj
  exact (readResidualAt_supWit ks k D (F i) query sat bit tags (fun _ : Y => ()) y
    hy.1 hy.2 hm htag hcap hJ hC hmem hs hc hsub hfresh).2

theorem late_sat [NeZero (2*n)] (hb : b ≤ n)
    (y : Y) (hy : Counted ks k D c Lb i query sat y)
    (hm : MaskAt c Lb i y.1.1)
    {newer older : Log} {w : Vs} {e : Ed}
    (hs : (wit y.1).log = newer ++ .sat w e :: older)
    (cs : List V) (hcs : ∀ v, v ∈ cs ↔ v ∈ (centersAux older.reverse).map y.1.1.vertex) :
    let R := (enc dt S y).1
    let v := y.1.1.vertex w
    let f := y.1.1.edge e
    let idx := partnerField.idx (2*n) R v (mate v f)
    ((S).tag y.1.1 y.1.2 e).1 = 2 ∧
      readSatAt R (recovered c Lb i y.1.1 older) ((logP older).map y.1.1.edge)
        ((cmts older).map y.1.1.edge) cs idx = some (v,f) := by
  intro R v f idx
  rw [sat_congr _ _ _ _ hcs]
  exact readSatAt_supWit ks k D F query sat i (fun _ : Y => ()) bit y hy.1 hy.2 hb
    (checked c Lb i ks k D query y.1 hm) hs _ (recovered_union c Lb i y.1.1 older)

#print axioms late_residual
#print axioms late_sat
end TheoremP.Mobius.Stage.Ordinary.Late
end

/-! ## D9LateOwner -/
/- #626. Provenance of residuals in the immediate-stop tree. 
   Induction and candidate lookup adapted from D9DelayedTree and D9StarSegment. -/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary.Late
open Finset Classical Matching Deferred
variable {m n : ℕ}
local notation "St" => State m n
local notation "Log" => List (Step m n)
local notation "Ed" => E m n
local notation "Tm" => Term m n
local notation "Vs" => Vtx m n
set_option maxHeartbeats 2500000

def Last (i : ℕ) (l : Log) :=
  ∃ pre, itinerary l = itinerary pre ++ [(i,pre)]

def InTest : Step m n → Prop
  | .cut _ _ | .force _ | .absent _ | .present _ => True
  | _ => False

def Frozen (query : St → Tm → List Vs) (i : ℕ) (J : Tm) (old : Log) :=
  Last i old ∧ ∃ st postS l mid, StarSegment (query st J) st postS l ∧
    (∀ w ∈ query st J, ¬ FreeV postS.P w) ∧ postS.P = logP postS.log ∧
    old = mid ++ postS.log ∧ ∀ step ∈ mid, InTest step

def Owned (fam : List Tm) (query : St → Tm → List Vs) (old : Log) (e : Ed) :=
  ∃ i J, fam[i]? = some J ∧ e ∈ J.C ∧ Frozen query i J old

def Valid (fam : List Tm) (query : St → Tm → List Vs) (s : St) :=
  s.P = logP s.log ∧ ∀ pre a old e, s.log = pre ++ a :: old →
    Tested.trial a = some e → Owned fam query old e

variable {fam : List (Term m n)} {query : State m n → Term m n → List (Vtx m n)}
variable {st : State m n} {i : ℕ} {J : Term m n}

lemma Frozen.push {old : Log} (h : Frozen query i J old) (a : Step m n) (ha : InTest a) :
    Frozen query i J (a :: old) := by
  obtain ⟨⟨pre,hpre⟩,s,z,l,mid,hs,hc,hp,hm,hw⟩ := h
  refine ⟨⟨pre, ?_⟩,s,z,l,a::mid,hs,hc,hp,by rw [hm]; rfl,?_⟩
  · cases a <;> first | exact hpre | cases ha
  · intro w h'
    rcases List.mem_cons.mp h' with rfl|h'
    · exact ha
    · exact hw w h'

lemma Valid.push (h : Valid fam query st) (a : Step m n) (B : Finset Ed)
    (ht : ∀ e, Tested.trial a = some e → Owned fam query st.log e) :
    Valid fam query {st with log := a::st.log, B := B, P := logP (a::st.log)} := by
  refine ⟨rfl,?_⟩
  intro pre z old e he ha
  change a::st.log = pre ++ z::old at he
  cases pre with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj he
    exact ht e ha
  | cons b l => exact h.2 l z old e (List.cons.inj he).2 ha

lemma Valid.next (h : Valid fam query st) (a : Step m n) (P B : Finset Ed)
    (hp : P = logP (a::st.log))
    (ht : ∀ e, Tested.trial a = some e → Owned fam query st.log e) :
    Valid fam query {st with log := a::st.log, B := B, P := P} := by
  subst P
  exact h.push a B ht

lemma Valid.cut (h : Valid fam query st) :
    Valid fam query {st with log := .cut st.P st.B :: st.log} :=
  h.next (.cut _ _) _ _ (by rw [logP,h.1]) (by simp [Tested.trial])

private lemma candidate_get (Eset U : Finset Ed) (st : St) :
    ∀ (L : List Tm) (k i : ℕ) (J : Tm),
      candidate Eset U st L k = some (i, J) → k ≤ i ∧ L[i-k]? = some J
  | [], _, _, _, h => by simp [candidate] at h
  | J :: Js, k, i, K, h => by
    rw [candidate] at h
    split_ifs at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp
    · obtain ⟨hi,hj⟩ := candidate_get Eset U st Js (k+1) i K h
      refine ⟨by omega, ?_⟩
      rw [show i-k = i-(k+1)+1 by omega]
      simpa using hj

local notation "OK" => Valid fam query
variable {K : State m n → StList m n}

private lemma doCommit :
    ∀ es st, OK st → Last i st.log →
      (∀ s, OK s → Last i s.log → ∀ x ∈ K s, OK x) →
      ∀ x ∈ commitSt es st K, OK x
  | [], st, h, hL, hK => hK st h hL
  | e :: es, st, h, hL, hK => by
    simp only [commitSt]
    split_ifs
    · exact doCommit es st h hL hK
    · exact doCommit es _ (h.next (.commit e) _ st.B
        (by rw [logP,← h.1]) (by simp [Tested.trial])) hL hK

private lemma doEnd (k : ℕ) (h : OK st)
    (hK : ∀ x ∈ K {st with log := .cut st.P st.B :: st.log}, OK x) :
    ∀ x ∈ endBlockSt k K st, OK x := by
  intro x hx
  simp only [endBlockSt] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  split_ifs at hx
  · simp at hx
  · exact hK _ hx

private lemma doStars (Eset : Finset Ed) (sat : Bool) :
    ∀ ws st, OK st →
      (∀ s, OK s → itinerary s.log = itinerary st.log →
       (sat = false → ∃ l, StarSegment ws st s l) → st.P ⊆ s.P →
       (∀ w ∈ ws, ¬ FreeV s.P w) → ∀ x ∈ K s, OK x) →
      ∀ x ∈ starBlockSt Eset sat ws st K, OK x
  | [], st, h, hK => hK st h rfl (fun _ => ⟨[],.empty [] st⟩) Subset.rfl (by simp)
  | w :: ws, st, h, hK => by
    by_cases hw : FreeV st.P w
    · simp only [starBlockSt, ite_eq_left hw]
      intro x hx
      obtain ⟨e, -, hx⟩ := List.mem_flatMap.mp hx
      let z := {st with P := insert e st.P, log := (if sat then Step.sat w e else Step.star w e) :: st.log}
      have hg : OK z :=
        h.next _ _ _ (by cases sat <;> simp [logP,h.1]) (by cases sat <;> simp [Tested.trial])
      by_cases h1 : At w e ∧ ¬ Conflicts e (st.P ∪ Eset)
      · by_cases h2 : e ∈ st.B
        · simp only [ite_eq_left h1, ite_eq_left h2, List.mem_singleton] at hx
          exact hx ▸ hg
        · simp only [ite_eq_left h1, ite_eq_right h2] at hx
          refine doStars Eset sat ws _ hg ?_ x hx
          intro y hy he hs hsub hrest
          refine hK y hy (he.trans ?_) ?_ ((subset_insert e st.P).trans hsub) ?_
          · cases sat <;> rfl
          · intro hb
            obtain ⟨l,hl⟩ := hs hb
            subst sat
            exact ⟨_,hl.push hw h1.1⟩
          · intro v hv
            rcases List.mem_cons.mp hv with rfl | hv
            · exact fun hf => hf e (hsub (mem_insert_self _ _)) h1.1
            · exact hrest _ hv
      · simp [ite_eq_right h1] at hx
    · simp only [starBlockSt, ite_eq_right hw]
      refine doStars Eset sat ws _ h ?_
      intro y hy he hs hsub hrest
      refine hK y hy he ?_ hsub ?_
      · intro hb
        obtain ⟨l,hl⟩ := hs hb
        exact ⟨_,hl.skip w⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact fun hf => hw (fun e he => hf e (hsub he))
        · exact hrest _ hv

private lemma doTests (Eset : Finset Ed) (k : ℕ) (hj : fam[i]? = some J) :
    ∀ es st, (∀ e ∈ es, e ∈ J.C) → OK st → Frozen query i J st.log →
      (∀ s, OK s → ∀ x ∈ K s, OK x) →
      ∀ x ∈ testBlockSt Eset k es st K, OK x
  | [], st, _, h, _, hK => hK st h
  | e :: es, st, hmem, h, hf, hK => by
    have htail : ∀ f ∈ es, f ∈ J.C := fun f hu => hmem _ (List.mem_cons_of_mem _ hu)
    have hown : Owned fam query st.log e := ⟨i,J,hj,hmem _ List.mem_cons_self,hf⟩
    have hnext : ∀ s, OK s → Frozen query i J s.log →
        ∀ x ∈ (s :: (if k ≤ s.P.card then [] else
          testBlockSt Eset k es { s with log := .cut s.P s.B :: s.log } K)), OK x := by
      intro s hs hz x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hs
      split_ifs at hx
      · simp at hx
      · exact doTests Eset k hj es _ htail hs.cut (hz.push (.cut _ _) trivial) hK x hx
    simp only [testBlockSt]
    by_cases c1 : e ∈ st.P ∨ e ∈ st.B
    · rw [ite_eq_left c1]; exact doTests Eset k hj es st htail h hf hK
    rw [ite_eq_right c1]
    have hh (a : Step m n) (ha : Tested.trial a = some e) :
        ∀ f, Tested.trial a = some f → Owned fam query st.log f :=
      fun _ hh' => (Option.some.inj (ha.symm.trans hh')) ▸ hown
    by_cases c2 : e ∈ Eset
    · rw [ite_eq_left c2]
      exact hnext _ (h.next (.force e) _ st.B (by rw [logP,← h.1]) (hh _ rfl))
        (hf.push _ trivial)
    rw [ite_eq_right c2]
    by_cases c3 : Conflicts e (st.P ∪ Eset)
    · rw [ite_eq_left c3]
      exact hnext _ (h.next (.absent e) _ (insert e st.B) h.1 (hh _ rfl)) (hf.push _ trivial)
    rw [ite_eq_right c3]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hnext _ (h.next (.absent e) _ (insert e st.B) h.1 (hh _ rfl)) (hf.push _ trivial) x hx
    · exact hnext _ (h.next (.present e) _ st.B (by rw [logP,← h.1]) (hh _ rfl))
        (hf.push _ trivial) x hx

theorem valid_tree (Eset U : Finset Ed) (k : ℕ) (sat : St → List Vs) :
    ∀ fuel st, OK st → ∀ x ∈ treeSt Eset U k fam query sat fuel st, OK x
  | 0, st, h => by intro x hx; simp [treeSt] at hx; subst hx; exact h
  | fuel+1, st0, h => by
    simp only [treeSt]
    refine doStars Eset true _ _ h ?_
    intro sA hA _ _ _ _
    refine doEnd k hA ?_
    let s := {sA with log := .cut sA.P sA.B :: sA.log}
    have hs : OK s := hA.cut
    cases hcan : candidate Eset U s fam 0 with
    | none => simpa only [List.mem_singleton, forall_eq] using hs
    | some q =>
      obtain ⟨a,J⟩ := q
      have hj : fam[a]? = some J := by simpa using (candidate_get Eset U s fam 0 a J hcan).2
      have hs' : OK {s with log := .stage a :: s.log} :=
        hs.next (.stage _) _ _ hs.1 (by simp [Tested.trial])
      refine doCommit _ _ hs' (i:=a) ⟨s.log,rfl⟩ ?_
      intro z hz hL
      refine doEnd k hz ?_
      refine doStars Eset false _ _ hz.cut ?_
      intro u hu huL hf _ hc
      have hu' : Last a u.log := by rw [Last,huL]; exact hL
      obtain ⟨l,hl⟩ := hf rfl
      have hf' : Frozen query a J u.log :=
        ⟨hu',_,u,l,[],hl,hc,hu.1,rfl,by simp⟩
      refine doEnd k hu ?_
      refine doTests Eset k hj _ _ (fun _ he => Finset.mem_toList.mp he)
        hu.cut (hf'.push _ trivial) ?_
      intro v hv
      refine doEnd k hv ?_
      intro y hy
      split_ifs at hy
      · simp at hy; subst hy; exact hv.cut
      · exact valid_tree Eset U k sat fuel {v with log := .cut v.P v.B :: v.log, stage := v.stage+1, processed := J :: v.processed} hv.cut y hy

theorem owned_supWit {b ks k D : ℕ}
    {α : Type} (F : α → List (Term (n+b) n))
    (q : α → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : α → State (n+b) n → List (Vtx (n+b) n))
    {x : Σ _ : α, Finset (E (n+b) n)}
    (ht : x.2 ∈ supportFamily n b ks k D (F x.1) (q x.1) (sat x.1))
    {pre old : List (Step (n+b) n)} {a : Step (n+b) n} {e : E (n+b) n}
    (hl : (supWit ks k D F q sat x).log = pre ++ a :: old)
    (he : Tested.trial a = some e) :
    Owned (F x.1) (q x.1) old e := by
  rw [supWit,dite_eq_left ht] at hl
  have hx := (Classical.choose_spec (exists_cut_of_mem ht)).2.1
  have hv := valid_tree _ _ _ _ _ _ ⟨rfl,by simp⟩ _ hx
  exact hv.2 pre a old e hl he

#print axioms valid_tree
#print axioms owned_supWit
end TheoremP.Mobius.Stage.Ordinary.Late
end

/-! ## D9Running -/
/- #626. Frozen-post-star residual read from a selected suffix. -/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary.Late
open Finset Classical Matching Deferred
variable {m n b : ℕ} {γ : Type} {r : ℕ}
set_option maxHeartbeats 2200000
variable (ks k D : ℕ) (c : MaskCode m n b) (Lb : γ → List (Term (m+b) m))
    (i : γ × Fin (5 * 2^r + 2))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))

local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "St" => State (n+b) n
local notation "Loc" => Term (n+b) n
local notation "Ed" => E (n+b) n
local notation "Full" => E (m+b) m
local notation "Vs" => Vtx (n+b) n
local notation "V" => Vtx (m+b) m
local notation "Log" => List (Step (n+b) n)
local notation "F" => c.family r Lb
local notation "sat" => c.policy k
local notation "bit" => witnessSeedBit ks k D F query sat i
local notation "tags" => commitTagF ks k D F query sat i
local notation "wit" => supWit ks k D (F i) query sat
local notation "S" => TreeSide.ofLog (fun ρ _ => F i ρ)
    (fun ρ T => UnionWitness.log (wit (Sigma.mk ρ T))) (fun ρ T => UnionWitness.used₀ (wit (Sigma.mk ρ T))) bit tags
local notation "Y" => Input Rs (n+b) n Vs
local notation "dt" => EncData.ofRestriction (fun ρ T => centersAux (List.reverse (UnionWitness.log (wit (Sigma.mk ρ T))))) (fun _ : Y => ())

/-- Adapted from D9ResidualRoles, now at a specific selected position. -/
theorem selected_trial (l : Log) (s : Step (n+b) n) (e : Ed) (Q : Finset Ed)
    (hs : s ∈ l) (he : Chrono.selected Q s = some e) (u v : Ed → Bool)
    (ht : (tagOf l u (tagRestOf l v) e).1 = 3) :
    Tested.trial s = some e := by
  rcases (Chrono.local_choice Q s e).mp he with ha | hx
  · have hh : e ∉ logStars l.reverse ∧ e ∉ logCommits l ∧ e ∉ logSats l := by
      unfold tagOf tagRestOf at ht
      split_ifs at ht with h₀ h₁ h₂
      · simp at ht
      · simp at ht
      · simp at ht
      · exact ⟨h₀,h₁,h₂⟩
    rw [mem_logStars_iff, Tested.mem_commits, Tested.mem_sats] at hh
    cases s <;> simp only [actualEdge, Option.some.injEq, reduceCtorEq] at ha
    all_goals subst e
    all_goals first | rfl | exact False.elim (hh.2.1 hs) |
      exact False.elim (hh.2.2 ⟨_,hs⟩) | exact False.elim (hh.1 ⟨_,List.mem_reverse.mpr hs⟩)
  · exact hx.1

theorem itinerary_split (older newer : Log) :
    ∃ ds, itinerary (newer ++ older) = itinerary older ++ ds := by
  induction newer with
  | nil => exact ⟨[], by simp⟩
  | cons a l ih =>
    obtain ⟨ds,hd⟩ := ih
    cases a with
    | stage k => exact ⟨ds ++ [(k,l ++ older)], by rw [List.cons_append,itinerary,hd,List.append_assoc]⟩
    | _ => exact ⟨_,hd⟩

theorem last_marker {a : ℕ} {older newer : Log} (h : Last a older) :
    0 < (itinerary older).length ∧
    ∃ pre, (itinerary (newer ++ older))[(itinerary older).length - 1]? = some (a,pre) := by
  obtain ⟨pre,hpre⟩ := h
  obtain ⟨ds,hd⟩ := itinerary_split older newer
  rw [hd,hpre]
  simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel,List.append_assoc]
  exact ⟨Nat.zero_lt_succ _,pre,by simp⟩

/-- Directly read each residual from the board of *all* prior positives.
    The post-star segment is used only for the upper bound on the list.
    Adapts D9ResidualAnswer.readResidualAt_supWit to a later prefix. -/
theorem running_read [NeZero (n/4096)]
    (y : Y) (hy : Counted ks k D c Lb i query sat y)
    (hcap : ClassRemainder (F i y.1.1) (n/4096) (query y.1.1))
    {newer older : Log} {s : Step (n+b) n} {e : Ed}
    (hl : (wit y.1).log = newer ++ s :: older)
    (he : Chrono.selected (y.1.2 \ logP (wit y.1).log) s = some e)
    (htag : ((S).tag y.1.1 y.1.2 e).1 = 3) :
    let R := (enc dt S y).1 ∪ (logP older).map y.1.1.edge
    let f := y.1.1.edge e
    let q := (itinerary older).length
    0 < q ∧ ∃ X, (sources ks k D c Lb i query sat y)[q-1]? = some (some X) ∧
      resField.read R X.C (resField.idx (n/4096) R X.C f) = some f := by
  intro R f q
  have htrial := selected_trial (wit y.1).log s e _ (by rw [hl]; simp)
    he (bit y.1.1 y.1.2) (bit y.1.1 y.1.2) htag
  obtain ⟨a,J,hj,hmem,hL,st,postS,l,mid,hs,hc,hp,hmid,_⟩ :=
    owned_supWit (F i) query sat (x:=y.1) hy.1 hl htrial
  have h' := hj
  change ((c.originals r Lb i y.1.1).map (Term.pull y.1.1))[a]? = some J at h'
  rw [List.getElem?_map] at h'
  obtain ⟨X,hx,_⟩ := Option.map_eq_some_iff.mp h'
  have hx' : sourceAt c Lb i y.1.1 a = some X.clean := by
    rw [sourceAt,hx]; rfl
  obtain ⟨hq,pre,hpre⟩ := last_marker (newer:=newer ++ [s]) hL
  rw [List.append_assoc,List.singleton_append,← hl] at hpre
  refine ⟨hq,X.clean,?_,?_⟩
  · simp only [sources,List.getElem?_map,q,hpre,Option.map_some,hx']
  obtain ⟨hn,ht,_⟩ := Chrono.controls_supWit ks k D F query sat i _ _ hy.1
      (j := y.1.2.card) rfl (bit y.1.1 y.1.2) (fun _ => false)
  obtain ⟨hm,hsub,hfresh⟩ := frozen_prefix (mid:=[]) (old:=older) hl he hn ht
  obtain ⟨hJ,hC⟩ := source_mask c Lb i _ hx' hj
  have hf := noninserted_supWit ks k D (F i) query sat bit tags (fun _ : Y => ()) y
      hy.1 hy.2 hm (by rw [htag]; decide) (by rw [htag]; decide) (logP older) hsub hfresh
  have hfix : y.1.1.fixed ⊆ (enc dt S y).1 :=
    fun _ h => mem_union_left _ (mem_union_left _ h)
  have ha : y.1.1.extend postS.P ⊆ R := by
    refine union_subset_union hfix ?_
    rw [hp,hmid,logP_append]
    exact Finset.map_subset_map.mpr subset_union_right
  have hlen := resCands_after_class hcap hJ hC hs hc ha
  rw [hC, mem_residual] at hmem
  exact residual_read_uninserted (m := m) (b := b) hmem hf hlen

#print axioms running_read
end TheoremP.Mobius.Stage.Ordinary.Late
end

/-! ## D9RunningSat -/
/- #626. Frozen-post-star residual read from a selected suffix. -/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary.Late
open Finset Classical Matching Deferred
variable {m n b : ℕ} {γ : Type} {r : ℕ}
set_option maxHeartbeats 2200000
variable (ks k D : ℕ) (c : MaskCode m n b) (Lb : γ → List (Term (m+b) m))
    (i : γ × Fin (5 * 2^r + 2))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))

local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "St" => State (n+b) n
local notation "Loc" => Term (n+b) n
local notation "Ed" => E (n+b) n
local notation "Full" => E (m+b) m
local notation "Vs" => Vtx (n+b) n
local notation "V" => Vtx (m+b) m
local notation "Log" => List (Step (n+b) n)
local notation "F" => c.family r Lb
local notation "sat" => c.policy k
local notation "bit" => witnessSeedBit ks k D F query sat i
local notation "tags" => commitTagF ks k D F query sat i
local notation "wit" => supWit ks k D (F i) query sat
local notation "S" => TreeSide.ofLog (fun ρ _ => F i ρ)
    (fun ρ T => UnionWitness.log (wit (Sigma.mk ρ T))) (fun ρ T => UnionWitness.used₀ (wit (Sigma.mk ρ T))) bit tags
local notation "Y" => Input Rs (n+b) n Vs
local notation "dt" => EncData.ofRestriction (fun ρ T => centersAux (List.reverse (UnionWitness.log (wit (Sigma.mk ρ T))))) (fun _ : Y => ())

/-- The occurrence witness depends only on the selected digit, via
    nodup. This is D9CommitBridge.actual_unique with a general filter. -/
lemma selected_unique {α β : Type} (g : α → Option β) (l : List α)
    (h : (l.filterMap g).Nodup) {s t : α} (hs : s ∈ l) (ht : t ∈ l) {e : β}
    (he : g s = some e) (hf : g t = some e) : s = t := by
  induction l with
  | nil => simp at hs
  | cons x l ih =>
    have hnd : (l.filterMap g).Nodup := by
      rw [List.filterMap_cons] at h
      split at h
      · exact h
      · exact (List.nodup_cons.mp h).2
    rcases List.mem_cons.mp hs with rfl | hs <;> rcases List.mem_cons.mp ht with rfl | ht
    · rfl
    · simp only [List.filterMap_cons, he, List.nodup_cons] at h
      exact False.elim (h.1 (List.mem_filterMap.mpr ⟨_,ht,hf⟩))
    · simp only [List.filterMap_cons, hf, List.nodup_cons] at h
      exact False.elim (h.1 (List.mem_filterMap.mpr ⟨_,by assumption,he⟩))
    · exact ih hnd hs ht

theorem recovered_take (y : Y) {pre older : Log} (hl : (wit y.1).log = pre ++ older) :
    recovered c Lb i y.1.1 older =
      (((sources ks k D c Lb i query sat y).take (itinerary older).length).reverse.filterMap id) := by
  obtain ⟨ds,hd⟩ := itinerary_split older pre
  simp only [sources,hl,hd,List.map_append]
  unfold recovered
  rw [← List.length_map (f := fun p : ℕ × Log => sourceAt c Lb i y.1.1 p.1)
    (as := itinerary older),List.take_left]

theorem running_sat [NeZero (2*n)] (hb : b ≤ n)
    (y : Y) (hy : Counted ks k D c Lb i query sat y)
    (hm : MaskAt c Lb i y.1.1)
    {newer older : Log} {s : Step (n+b) n} {e : Ed}
    (hl : (wit y.1).log = newer ++ s :: older)
    (he : Chrono.selected (y.1.2 \ logP (wit y.1).log) s = some e)
    (htag : ((S).tag y.1.1 y.1.2 e).1 = 2) :
    let R := (enc dt S y).1
    let q := (itinerary older).length
    let xs := (((sources ks k D c Lb i query sat y).take q).reverse.filterMap id)
    ∃ idx : Fin (2*n), ∀ cs : List V, (∀ v, v ∈ cs ↔ v ∈ (centersAux older.reverse).map y.1.1.vertex) →
      (readSatAt R xs ((logP older).map y.1.1.edge) ((cmts older).map y.1.1.edge) cs idx).map
        Prod.snd = some (y.1.1.edge e) := by
  intro R q xs
  have hs : e ∈ logSats (wit y.1).log := by
    change (tagOf (wit y.1).log (bit y.1.1 y.1.2)
      (tagRestOf (wit y.1).log (bit y.1.1 y.1.2)) e).1 = 2 at htag
    unfold tagOf tagRestOf at htag
    split_ifs at htag <;> first | assumption | simp at htag
  obtain ⟨w,hw⟩ := (Tested.mem_sats _ _).mp hs
  obtain ⟨hn,_⟩ := Chrono.controls_supWit ks k D F query sat i _ _ hy.1
      (j := y.1.2.card) rfl (bit y.1.1 y.1.2) (fun _ => false)
  rw [Chrono.sequence,List.nodup_reverse] at hn
  have hse : s = .sat w e := selected_unique _ _ hn (by rw [hl]; simp) hw he rfl
  subst s
  refine ⟨partnerField.idx (2*n) R (y.1.1.vertex w) (mate (y.1.1.vertex w) (y.1.1.edge e)), ?_⟩
  intro cs hcs
  have hx : xs = recovered c Lb i y.1.1 older :=
    (recovered_take ks k D c Lb i query y (pre:=newer ++ [.sat w e])
       (older:=older) (by rw [List.append_assoc,List.singleton_append,hl])).symm
  rw [hx]
  exact congrArg (Option.map Prod.snd)
    (late_sat ks k D c Lb i query hb y hy hm hl cs hcs).2

#print axioms running_sat
end TheoremP.Mobius.Stage.Ordinary.Late
end

/-! ## D9RunningCommit -/
/- #626. Commitments use the latest source. Tree induction adapted
   from D9CausalBarrier and D9LateOwner. -/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary.Late.CommitOrigin
open Finset Classical Matching Deferred
variable {m n : ℕ}
local notation "St" => State m n
local notation "Log" => List (Step m n)
local notation "Ed" => E m n
local notation "Tm" => Term m n
local notation "Vs" => Vtx m n
set_option maxHeartbeats 2000000

def Clear (l : Log) : Prop :=
  ∃ mid i old, l = mid ++ .stage i :: old ∧
    (∀ x ∈ mid, isStageStep x = false) ∧ Last i l

def Safe (st : St) : Prop :=
  ∀ z e hist, st.log = z ++ .commit e :: hist → Clear hist

variable {st : State m n} {l : List (Step m n)} {K : State m n → StList m n}

lemma Clear.push (h : Clear l) (e : Ed) : Clear (.commit e::l) := by
  obtain ⟨mid,i,old,hh,hm,hl⟩ := h
  refine ⟨.commit e::mid,i,old,by rw [hh]; rfl,?_,hl⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · rfl
  · exact hm x hx

lemma fresh (i : ℕ) (l : Log) : Clear (.stage i :: l) :=
  ⟨[],i,l,rfl,by simp,⟨l,rfl⟩⟩

lemma Safe.push (h : Safe st) {s : St} (a : Step m n) (he : s.log = a :: st.log)
    (ha : ∀ e, a = .commit e → Clear st.log) : Safe s := by
  intro z e hist hx
  rw [he] at hx
  cases z with
  | nil =>
    rw [← (List.cons.inj hx).2]
    exact ha e (List.cons.inj hx).1
  | cons b z => exact h z e hist (List.cons.inj hx).2

lemma Safe.cut (h : Safe st) :
    Safe {st with log := .cut st.P st.B :: st.log} :=
  h.push (.cut _ _) rfl (by simp)

private lemma commits :
    ∀ es st, Safe st → Clear st.log →
      (∀ s, Safe s → Clear s.log → ∀ x ∈ K s, Safe x) →
      ∀ x ∈ commitSt es st K, Safe x
  | [], st, h, c, hK => hK st h c
  | e :: es, st, h, c, hK => by
    simp only [commitSt]
    split_ifs
    · exact commits es st h c hK
    · exact commits es _ (h.push (.commit e) rfl (fun _ _ => c)) (c.push e) hK

private lemma finish (k : ℕ) (h : Safe st)
    (hK : ∀ x ∈ K {st with log := .cut st.P st.B :: st.log}, Safe x) :
    ∀ x ∈ endBlockSt k K st, Safe x := by
  intro x hx
  simp only [endBlockSt] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  split_ifs at hx
  · simp at hx
  · exact hK _ hx

private lemma stars (Eset : Finset Ed) (sat : Bool) :
    ∀ ws st, Safe st →
      (∀ s, Safe s → ∀ x ∈ K s, Safe x) →
      ∀ x ∈ starBlockSt Eset sat ws st K, Safe x
  | [], st, h, hK => hK st h
  | w :: ws, st, h, hK => by
    by_cases hw : FreeV st.P w
    · simp only [starBlockSt, ite_eq_left hw]
      intro x hx
      obtain ⟨e, -, hx⟩ := List.mem_flatMap.mp hx
      let z := {st with P := insert e st.P, log := (if sat then Step.sat w e else Step.star w e) :: st.log}
      have hg : Safe z := by
        apply h.push _ rfl
        cases sat <;> simp
      by_cases h1 : At w e ∧ ¬ Conflicts e (st.P ∪ Eset)
      · by_cases h2 : e ∈ st.B
        · simp only [ite_eq_left h1, ite_eq_left h2, List.mem_singleton] at hx
          exact hx ▸ hg
        · simp only [ite_eq_left h1, ite_eq_right h2] at hx
          exact stars Eset sat ws _ hg hK x hx
      · simp [ite_eq_right h1] at hx
    · simp only [starBlockSt, ite_eq_right hw]
      exact stars Eset sat ws _ h hK

private lemma tests (Eset : Finset Ed) (k : ℕ) :
    ∀ es st, Safe st → (∀ s, Safe s → ∀ x ∈ K s, Safe x) →
      ∀ x ∈ testBlockSt Eset k es st K, Safe x
  | [], st, h, hK => hK st h
  | e :: es, st, h, hK => by
    have hnext : ∀ s, Safe s →
        ∀ x ∈ (s :: (if k ≤ s.P.card then [] else
          testBlockSt Eset k es { s with log := .cut s.P s.B :: s.log } K)), Safe x := by
      intro s hs x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hs
      split_ifs at hx
      · simp at hx
      · exact tests Eset k es _ hs.cut hK x hx
    simp only [testBlockSt]
    by_cases c1 : e ∈ st.P ∨ e ∈ st.B
    · rw [ite_eq_left c1]; exact tests Eset k es st h hK
    rw [ite_eq_right c1]
    by_cases c2 : e ∈ Eset
    · rw [ite_eq_left c2]; refine hnext _ ?_; exact h.push (.force e) rfl (by simp)
    rw [ite_eq_right c2]
    by_cases c3 : Conflicts e (st.P ∪ Eset)
    · rw [ite_eq_left c3]; refine hnext _ ?_; exact h.push (.absent e) rfl (by simp)
    rw [ite_eq_right c3]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · refine hnext _ ?_ x hx; exact h.push (.absent e) rfl (by simp)
    · refine hnext _ ?_ x hx; exact h.push (.present e) rfl (by simp)

theorem safe_tree (Eset U : Finset Ed) (k : ℕ) (fam : List Tm)
    (query : St → Tm → List Vs) (sat : St → List Vs) :
    ∀ fuel st, Safe st → ∀ x ∈ treeSt Eset U k fam query sat fuel st, Safe x
  | 0, st, h => by intro x hx; simp [treeSt] at hx; subst hx; exact h
  | fuel+1, st0, h => by
    simp only [treeSt]
    refine stars Eset true _ _ h ?_
    intro sA hA
    refine finish k hA ?_
    let s := {sA with log := .cut sA.P sA.B :: sA.log}
    have hs : Safe s := hA.cut
    cases candidate Eset U s fam 0 with
    | none => simpa only [List.mem_singleton, forall_eq] using hs
    | some q =>
      obtain ⟨a,J⟩ := q
      have hs' : Safe {s with log := .stage a :: s.log} := hs.push (.stage a) rfl (by simp)
      refine commits _ _ hs' (fresh a _) ?_
      intro z hz _
      refine finish k hz ?_
      refine stars Eset false _ _ hz.cut ?_
      intro u hu
      refine finish k hu ?_
      refine tests Eset k _ _ hu.cut ?_
      intro v hv
      refine finish k hv ?_
      intro y hy
      split_ifs at hy
      · simp at hy; subst hy; exact hv.cut
      · exact safe_tree Eset U k fam query sat fuel {v with log := .cut v.P v.B :: v.log, stage := v.stage+1, processed := J :: v.processed} hv.cut y hy
end TheoremP.Mobius.Stage.Ordinary.Late.CommitOrigin

namespace TheoremP.Mobius.Stage.Ordinary.Late
open Finset Classical Matching Deferred
variable {m n b : ℕ} {γ : Type} {r : ℕ}
set_option maxHeartbeats 2200000
variable (ks k D : ℕ) (c : MaskCode m n b) (Lb : γ → List (Term (m+b) m))
    (i : γ × Fin (5 * 2^r + 2))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))

local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "St" => State (n+b) n
local notation "Loc" => Term (n+b) n
local notation "Ed" => E (n+b) n
local notation "Full" => E (m+b) m
local notation "Vs" => Vtx (n+b) n
local notation "V" => Vtx (m+b) m
local notation "Log" => List (Step (n+b) n)
local notation "F" => c.family r Lb
local notation "sat" => c.policy k
local notation "bit" => witnessSeedBit ks k D F query sat i
local notation "tags" => commitTagF ks k D F query sat i
local notation "wit" => supWit ks k D (F i) query sat
local notation "S" => TreeSide.ofLog (fun ρ _ => F i ρ)
    (fun ρ T => UnionWitness.log (wit (Sigma.mk ρ T))) (fun ρ T => UnionWitness.used₀ (wit (Sigma.mk ρ T))) bit tags
local notation "Y" => Input Rs (n+b) n Vs
local notation "dt" => EncData.ofRestriction (fun ρ T => centersAux (List.reverse (UnionWitness.log (wit (Sigma.mk ρ T))))) (fun _ : Y => ())


theorem running_commit {K : ℕ} [NeZero K]
    (y : Y) (hy : Counted ks k D c Lb i query sat y)
    (hL : ∀ q, ∀ J ∈ Lb q, CAvoidH J)
    (hK : ∀ X ∈ fixedList r Lb i, X.H.card ≤ K)
    {newer older : Log} {s : Step (n+b) n} {e : Ed}
    (hl : (wit y.1).log = newer ++ s :: older)
    (he : Chrono.selected (y.1.2 \ logP (wit y.1).log) s = some e)
    (htag : ((S).tag y.1.1 y.1.2 e).1 = 1) :
    let R := (enc dt S y).1
    let q := (itinerary older).length
    0 < q ∧ ∃ X u, (sources ks k D c Lb i query sat y)[q-1]? = some (some X) ∧
      ((commitField.read R X (u : Fin K)).bind (edgeAt R)) = some (y.1.1.edge e) := by
  intro R q
  have hs : e ∈ logCommits (wit y.1).log := by
    change (tagOf (wit y.1).log (bit y.1.1 y.1.2)
      (tagRestOf (wit y.1).log (bit y.1.1 y.1.2)) e).1 = 1 at htag
    unfold tagOf tagRestOf at htag
    split_ifs at htag <;> first | assumption | simp at htag
  have hw := (Tested.mem_commits _ _).mp hs
  obtain ⟨hn,_⟩ := Chrono.controls_supWit ks k D F query sat i _ _ hy.1
      (j := y.1.2.card) rfl (bit y.1.1 y.1.2) (fun _ => false)
  rw [Chrono.sequence,List.nodup_reverse] at hn
  have hse : s = .commit e := selected_unique _ _ hn (by rw [hl]; simp) hw he rfl
  subst s
  obtain ⟨_,x,hx,_,hx'⟩ := commitTagF_witness ks k D F query sat i y.1.1 y.1.2 hy.1
  have hv := CommitOrigin.safe_tree _ _ _ _ _ _ _ _ (by simp [CommitOrigin.Safe]) _ hx
  obtain ⟨mid,a,old,hmid,hno,hla⟩ := hv newer e older (hx'.trans hl)
  obtain ⟨hq,pre,hpre⟩ := last_marker (newer:=newer ++ [.commit e]) hla
  rw [List.append_assoc,List.singleton_append,← hl] at hpre
  obtain ⟨X,u,hX,hr⟩ := logged_commit_digit ks k D c Lb i query sat (fun _ : Y => ())
      bit y hy hL hK (newer:=newer) (q:=a) (old:=old) (e:=e)
      (by rw [hl,hmid,List.append_assoc,List.cons_append]) hno
  refine ⟨hq,X,u,?_,hr⟩
  simp only [sources,List.getElem?_map,q,hpre,Option.map_some,hX]

#print axioms CommitOrigin.safe_tree
#print axioms running_commit
end TheoremP.Mobius.Stage.Ordinary.Late
end

/-! ## D9AllLate -/
/- #626. One causal reader per selected nonstar event. -/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary.Late
open Finset Classical Matching Deferred
variable {m n b : ℕ} {γ : Type} {r : ℕ}
set_option maxHeartbeats 650000
variable (ks k D : ℕ) (c : MaskCode m n b) (Lb : γ → List (Term (m+b) m))
    (i : γ × Fin (5 * 2^r + 2))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))

local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "St" => State (n+b) n
local notation "Loc" => Term (n+b) n
local notation "Ed" => E (n+b) n
local notation "Full" => E (m+b) m
local notation "Vs" => Vtx (n+b) n
local notation "V" => Vtx (m+b) m
local notation "Log" => List (Step (n+b) n)
local notation "F" => c.family r Lb
local notation "sat" => c.policy k
local notation "bit" => witnessSeedBit ks k D F query sat i
local notation "tags" => commitTagF ks k D F query sat i
local notation "wit" => supWit ks k D (F i) query sat
local notation "S" => TreeSide.ofLog (fun ρ _ => F i ρ)
    (fun ρ T => UnionWitness.log (wit (Sigma.mk ρ T))) (fun ρ T => UnionWitness.used₀ (wit (Sigma.mk ρ T))) bit tags
local notation "Y" => Input Rs (n+b) n Vs
local notation "dt" => EncData.ofRestriction (fun ρ T => centersAux (List.reverse (UnionWitness.log (wit (Sigma.mk ρ T))))) (fun _ : Y => ())


abbrev Digits (K n : ℕ) := Fin K × Fin (2*n) × Fin (n/4096)

def cRead {K : ℕ} (B : Finset Full) (xs : List (Option (Term (m+b) m))) (u : Fin K) :=
  (xs[xs.length-1]?.join).bind fun X => (commitField.read B X u).bind (edgeAt B)

def rRead (v : View (m+b) m) (xs : List (Option (Term (m+b) m))) (u : Fin (n/4096)) :=
  (xs[xs.length-1]?.join).bind fun X => resField.read (v.image ∪ v.answers) X.C u

def sRead (v : View (m+b) m) (xs : List (Option (Term (m+b) m))) (u : Fin (2*n)) :=
  (readSatAt v.image (xs.reverse.filterMap id) v.answers v.commits v.centers.toList u).map Prod.snd

variable {K : ℕ}

def Decodes (v : View (m+b) m) (xs : List (Option (Term (m+b) m)))
    (s : Step (n+b) n) (e : Full) (τ : Fin 4) (d : Digits K n) : Prop :=
  (τ = 1 → cRead v.image xs d.1 = some e) ∧
  (τ = 2 → Barrier.late s ∧ sRead (n:=n) v xs d.2.1 = some e) ∧
  (τ = 3 → Barrier.late s ∧ rRead (n:=n) v xs d.2.2 = some e)

theorem Decodes.agree {v w : View (m+b) m} {xs ys : List (Option (Term (m+b) m))}
    {s t : Step (n+b) n} {e f : Full} {τ : Fin 4} {d d' : Digits K n}
    (h : Decodes v xs s e τ d) (h' : Decodes w ys t f τ d')
    (hτ : τ ≠ 0) (hb : v.image = w.image) (hx : xs = ys)
    (hv : Barrier.late s → Barrier.late t → v = w)
    (hu : τ = 1 → d.1 = d'.1) (hs : τ = 2 → d.2.1 = d'.2.1)
    (hr : τ = 3 → d.2.2 = d'.2.2) : e = f := by
  subst ys
  by_cases hc : τ = 1
  · have he := h.1 hc
    rw [hb,hu hc,h'.1 hc] at he
    exact (Option.some.inj he).symm
  by_cases ha : τ = 2
  · obtain ⟨hl,he⟩ := h.2.1 ha
    obtain ⟨hl',he'⟩ := h'.2.1 ha
    rw [hv hl hl',hs ha,he'] at he
    exact (Option.some.inj he).symm
  have ha' : τ = 3 := by omega
  obtain ⟨hl,he⟩ := h.2.2 ha'
  obtain ⟨hl',he'⟩ := h'.2.2 ha'
  rw [hv hl hl',hr ha',he'] at he
  exact (Option.some.inj he).symm

lemma take_lookup {α : Type} {a : List (Option α)} {q : ℕ} {X : α}
    (hq : 0 < q) (hx : a[q-1]? = some (some X)) :
    ((a.take q)[(a.take q).length-1]?).join = some X := by
  have hh := (List.getElem?_eq_some_iff.mp hx).choose
  have hle : q ≤ a.length := by omega
  rw [List.length_take,min_eq_left hle,List.getElem?_take_of_lt (by omega),hx]
  rfl

lemma trial_late {s : Step m n} {e : E m n} (h : Tested.trial s = some e) :
    Barrier.late s := by
  cases s <;> trivial

local notation "pv" => priorView ks k D c Lb i query sat (fun _ : Y => ()) bit
local notation "src" => sources ks k D c Lb i query sat

theorem all_late [NeZero K] [NeZero (2*n)] [NeZero (n/4096)] (hb : b ≤ n)
    (hL : ∀ q, ∀ J ∈ Lb q, CAvoidH J)
    (hK : ∀ X ∈ fixedList r Lb i, X.H.card ≤ K)
    (y : Y) (hy : Counted ks k D c Lb i query sat y)
    (hm : MaskAt c Lb i y.1.1)
    (hcap : ClassRemainder (F i y.1.1) (n/4096) (query y.1.1))
    {newer older : Log} {s : Step (n+b) n} {e : Ed}
    (hl : (wit y.1).log = newer ++ s :: older)
    (he : Chrono.selected (y.1.2 \ logP (wit y.1).log) s = some e) :
    ∃ d : Digits K n, Decodes (pv y older) ((src y).take (itinerary older).length)
      s (y.1.1.edge e) ((S).tag y.1.1 y.1.2 e).1 d := by
  let q := (itinerary older).length
  let τ := ((S).tag y.1.1 y.1.2 e).1
  by_cases ht : τ = 1
  · obtain ⟨hq,X,u,hx,hu⟩ := running_commit ks k D c Lb i query y hy hL hK hl he ht
    refine ⟨(u,0,0),fun _ => ?_,fun h => ?_,fun h => ?_⟩
    · rw [cRead,take_lookup hq hx,Option.bind_some]
      exact hu
    · exact False.elim ((by decide : (1:Fin 4) ≠ 2) (ht.symm.trans h))
    · exact False.elim ((by decide : (1:Fin 4) ≠ 3) (ht.symm.trans h))
  by_cases hs : τ = 2
  · obtain ⟨u,hu⟩ := running_sat ks k D c Lb i query hb y hy hm hl he hs
    have hh : e ∈ logSats (wit y.1).log := by
      change (tagOf (wit y.1).log (bit y.1.1 y.1.2)
        (tagRestOf (wit y.1).log (bit y.1.1 y.1.2)) e).1 = 2 at hs
      unfold tagOf tagRestOf at hs
      split_ifs at hs <;> first | assumption | simp at hs
    obtain ⟨w,hw⟩ := (Tested.mem_sats _ _).mp hh
    obtain ⟨hn,_⟩ := Chrono.controls_supWit ks k D F query sat i _ _ hy.1
        (j := y.1.2.card) rfl (bit y.1.1 y.1.2) (fun _ => false)
    rw [Chrono.sequence,List.nodup_reverse] at hn
    have hse : s = .sat w e := selected_unique _ _ hn (by rw [hl]; simp) hw he rfl
    refine ⟨(0,u,0),fun h => False.elim (ht h),fun _ => ⟨by rw [hse]; trivial,?_⟩,
      fun h => False.elim ((by decide : (2:Fin 4) ≠ 3) (hs.symm.trans h))⟩
    exact hu ((pv y older).centers.toList) (by simp [priorView,observed])
  by_cases hr : τ = 3
  · obtain ⟨hq,X,hx,hu⟩ := running_read ks k D c Lb i query y hy hcap hl he hr
    have htrial := selected_trial (wit y.1).log s e _ (by rw [hl]; simp)
      he (bit y.1.1 y.1.2) (bit y.1.1 y.1.2) hr
    let u := resField.idx (n/4096) ((enc dt S y).1 ∪ (logP older).map y.1.1.edge) X.C (y.1.1.edge e)
    refine ⟨(0,0,u),fun h => False.elim (ht h),fun h => False.elim (hs h),fun _ => ⟨?_,?_⟩⟩
    · exact trial_late htrial
    · rw [rRead,take_lookup hq hx,Option.bind_some]
      exact hu
  exact ⟨(0,0,0),fun h => False.elim (ht h),fun h => False.elim (hs h),fun h => False.elim (hr h)⟩

#print axioms all_late
#print axioms Decodes.agree
end TheoremP.Mobius.Stage.Ordinary.Late
end

/-! ## D9DigitFamily -/
/- #626. Selecting one nonstar digit per chronological position. -/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary.Late
open Finset Classical Matching Deferred
variable {m n b : ℕ} {γ : Type} {r : ℕ}
set_option maxHeartbeats 2200000
variable (ks k D : ℕ) (c : MaskCode m n b) (Lb : γ → List (Term (m+b) m))
    (i : γ × Fin (5 * 2^r + 2))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))

local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "St" => State (n+b) n
local notation "Loc" => Term (n+b) n
local notation "Ed" => E (n+b) n
local notation "Full" => E (m+b) m
local notation "Vs" => Vtx (n+b) n
local notation "V" => Vtx (m+b) m
local notation "Log" => List (Step (n+b) n)
local notation "F" => c.family r Lb
local notation "sat" => c.policy k
local notation "bit" => witnessSeedBit ks k D F query sat i
local notation "tags" => commitTagF ks k D F query sat i
local notation "wit" => supWit ks k D (F i) query sat
local notation "S" => TreeSide.ofLog (fun ρ _ => F i ρ)
    (fun ρ T => UnionWitness.log (wit (Sigma.mk ρ T))) (fun ρ T => UnionWitness.used₀ (wit (Sigma.mk ρ T))) bit tags
local notation "Y" => Input Rs (n+b) n Vs
local notation "dt" => EncData.ofRestriction (fun ρ T => centersAux (List.reverse (UnionWitness.log (wit (Sigma.mk ρ T))))) (fun _ : Y => ())


variable {K : ℕ}
local notation "pv" => priorView ks k D c Lb i query sat (fun _ : Y => ()) bit
local notation "src" => sources ks k D c Lb i query sat

theorem digit_family {j : ℕ} [NeZero K] [NeZero (2*n)] [NeZero (n/4096)] (hb : b ≤ n)
    (hL : ∀ q, ∀ J ∈ Lb q, CAvoidH J)
    (hK : ∀ X ∈ fixedList r Lb i, X.H.card ≤ K)
    (y : Y) (hy : Counted ks k D c Lb i query sat y)
    (hm : MaskAt c Lb i y.1.1)
    (hcap : ClassRemainder (F i y.1.1) (n/4096) (query y.1.1)) :
    ∃ digits : Fin j → Digits K n, ∀ u : Fin j, ∀ e : Ed,
      (Chrono.sequence y.1.2 (wit y.1).log)[u.val]? = some e →
      ∃ newer s older, (wit y.1).log = newer ++ s :: older ∧
        Chrono.selected (y.1.2 \ logP (wit y.1).log) s = some e ∧
        offset (y.1.2 \ logP (wit y.1).log) older = u.val ∧
        Decodes (pv y older) ((src y).take (itinerary older).length)
          s (y.1.1.edge e) ((S).tag y.1.1 y.1.2 e).1 (digits u) := by
  apply (Classical.skolem (p := fun (u : Fin j) (d : Digits K n) => ∀ e : Ed,
      (Chrono.sequence y.1.2 (wit y.1).log)[u.val]? = some e →
      ∃ newer s older, (wit y.1).log = newer ++ s :: older ∧
        Chrono.selected (y.1.2 \ logP (wit y.1).log) s = some e ∧
        offset (y.1.2 \ logP (wit y.1).log) older = u.val ∧
        Decodes (pv y older) ((src y).take (itinerary older).length)
          s (y.1.1.edge e) ((S).tag y.1.1 y.1.2 e).1 d)).mp
  intro u
  cases hx : (Chrono.sequence y.1.2 (wit y.1).log)[u.val]? with
  | none => exact ⟨(0,0,0),fun _ h => by cases h⟩
  | some e =>
    obtain ⟨newer,s,older,hl,he,ho⟩ :=
      selected_from (y.1.2 \ logP (wit y.1).log) (wit y.1).log hx
    obtain ⟨d,hd⟩ := all_late ks k D c Lb i query hb hL hK y hy hm hcap hl he
    refine ⟨d,fun e' h => ?_⟩
    cases Option.some.inj h
    exact ⟨newer,s,older,hl,he,ho,hd⟩

#print axioms digit_family
end TheoremP.Mobius.Stage.Ordinary.Late
end

/-! ## D9Pair -/
/- #626. Joint observations and nonstar image agreement. -/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary
open Finset Classical Matching Deferred BlockCode ClassFrame ClassFrame.Source

variable {m n b t : ℕ}
set_option maxHeartbeats 5000000

variable {γ W : Type} {r : ℕ}

variable (ks k D : ℕ) (c : MaskCode m n b) (Lb : γ → List (Term (m+b) m))
    (i : γ × Fin (5 * 2^r + 2))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
local notation "sat" => c.policy k
local notation "F" => c.family r Lb
local notation "bit" => witnessSeedBit ks k D F query sat i
local notation "wit" => supWit ks k D (F i) query sat
local notation "tags" => commitTagF ks k D F query sat i
local notation "baseSide" => TreeSide.ofLog (fun ρ _ => F i ρ)
    (fun ρ T => UnionWitness.log (wit (Sigma.mk ρ T))) (fun ρ T => UnionWitness.used₀ (wit (Sigma.mk ρ T))) bit tags
local notation "Y" => Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n)

local notation "Orig" => Vtx (m+b) m
local notation "Full" => E (m+b) m
local notation "Loc" => Vtx (n+b) n
local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "cs" => fun (y : Y) => centersAux (List.reverse (UnionWitness.log (wit (Sigma.fst y))))
local notation "pool" => budget ks k D c Lb i query sat
local notation "eligible" => Counted ks k D c Lb i query sat


local notation "oriented" => markCenter ks k D c Lb i query sat


variable {j N₂ L : ℕ} {Jt : Finset (E (m+b) m) → Finset (E (m+b) m)} {θ : ℝ}


local notation "Frm" => ClassFrame Jt θ t


local notation "Board" => Finset Full

local notation "Log" => List (Step (n+b) n)
local notation "word" => (fun _ : Y => ())
local notation "pv" => priorView ks k D c Lb i query sat word bit
local notation "src" => sources ks k D c Lb i query sat
local notation "vs" => views ks k D c Lb i query sat word bit
local notation "wl" => (fun x : Y => UnionWitness.log (wit (Sigma.fst x)))
local notation "neg" => (fun x : Y => Sigma.snd (Sigma.fst x) \ logP (wl x))
local notation "dt" => EncData.ofRestriction (fun ρ T => centersAux (List.reverse (UnionWitness.log (wit (Sigma.mk ρ T))))) word
local notation "seed" => witnessSeed ks k D F query sat i
local notation "active" => witnessActive ks k D F query sat i
local notation "Ed" => E (n+b) n
local notation "seqF" => (fun a : Y => Chrono.sequence (Sigma.snd (Sigma.fst a)) (wl a))
set_option quotPrecheck false
local notation "tagF" => (fun (a : Y) e => Prod.fst ((baseSide).tag a.1.1 a.1.2 e))
local notation "flagF" => (fun a : Y => Past.flags (wl a) (seed a.1.1 a.1.2) (active a.1.1 a.1.2))
local notation "Ob" => (fun (a : Y) => observations (a.1.2.map a.1.1.edge)
  ((seed a.1.1 a.1.2).map a.1.1.edge) ((active a.1.1 a.1.2).map a.1.1.edge))

def Certifies {K : ℕ} (y : Y) (digits : Fin j → Late.Digits K n) : Prop :=
  ∀ u : Fin j, ∀ e : Ed, (seqF y)[u.val]? = some e →
      ∃ newer s older, wl y = newer ++ s :: older ∧
        Chrono.selected (neg y) s = some e ∧ offset (neg y) older = u.val ∧
        Late.Decodes (pv y older) ((src y).take (itinerary older).length)
          s (y.1.1.edge e) (tagF y e) (digits u)

theorem joint_pair [NeZero N₂] {ht : 0 < t} {hj : 2^20*t ≤ j}
    {y z : Y} (hy : eligible y) (hz : eligible z)
    {bs bs' : List (List (MarkDigit t))} {R R' : Board} {w : SplitWord j N₂ L t}
    (hr : Prefixes ks k D c Lb i query sat word bit ht hj y bs R w)
    (hr' : Prefixes ks k D c Lb i query sat word bit ht hj z bs' R' w)
    {ys zs : List Frm} {d d' : Feed m b t}
    (hm : d.marked = R.image (oriented y)) (hm' : d'.marked = R'.image (oriented z))
    (hd : MaskAt c Lb i y.1.1) (hd' : MaskAt c Lb i z.1.1)
    (haFrame : Aligned c.read (F i y.1.1) (events y.1.1 (wit y.1).log) ys)
    (haFrame' : Aligned c.read (F i z.1.1) (events z.1.1 (wit z.1).log) zs)
    (ho : Ordered ys) (ho' : Ordered zs)
    {B : Board}
    {r₁ r₂ : Fin j → ChronoField} {u v : Fin j → ℕ}
    (h : BlockReads ht hj w B (y.1.2.map y.1.1.edge) ((seed y.1.1 y.1.2).map y.1.1.edge) ((active y.1.1 y.1.2).map y.1.1.edge) d ys r₁ u)
    (h' : BlockReads ht hj w B (z.1.2.map z.1.1.edge) ((seed z.1.1 z.1.2).map z.1.1.edge) ((active z.1.1 z.1.2).map z.1.1.edge) d' zs r₂ v)
    (hn : ys.length ≤ j+1) (hl : ys.length = zs.length)
    (hh : Wide626.hist (j+1) ys = Wide626.hist (j+1) zs)
    (hs : (spill d ht ys 0 0).isSome = (spill d' ht zs 0 0).isSome)
    (hdts : dates (neg y) (wl y) = dates (neg z) (wl z))
    (hbound : offset (neg y) (wl y) ≤ j)
    (hB : (enc dt baseSide y).1 = (enc dt baseSide z).1)
    {K : ℕ} {a a' : Fin j → Late.Digits K n}
    (ha : Certifies ks k D c Lb i query y a) (ha' : Certifies ks k D c Lb i query z a')
    (hrole : ∀ u e f, (seqF y)[u]? = some e → (seqF z)[u]? = some f →
      flagF y e = flagF z f ∧ tagF y e = tagF z f ∧
      ∀ hu : u < j,
        (tagF y e = 1 → (a ⟨u,hu⟩).1 = (a' ⟨u,hu⟩).1) ∧
        (tagF y e = 2 → (a ⟨u,hu⟩).2.1 = (a' ⟨u,hu⟩).2.1) ∧
        (tagF y e = 3 → (a ⟨u,hu⟩).2.2 = (a' ⟨u,hu⟩).2.2)) :
    Ob y ys = Ob z zs ∧ ∀ u < j, ∀ e f, (seqF y)[u]? = some e → (seqF z)[u]? = some f →
      tagF y e ≠ 0 → y.1.1.edge e = z.1.1.edge f := by
  let Good := fun u : ℕ => ∀ e f, (seqF y)[u]? = some e → (seqF z)[u]? = some f →
      tagF y e ≠ 0 → y.1.1.edge e = z.1.1.edge f
  refine joint_paid ks k D c Lb i query sat word bit hy hz hr hr' hm hm' hd hd'
    haFrame haFrame' ho ho' h h' hn hl hh hs hdts hbound Good ?_ ?_
  · intro p p' pre pre' hp hp' _ hcut hobs hprev
    exact Past.agree_late ks k D c Lb i query sat y z hy hz hp hp' trivial trivial
      haFrame haFrame' h.matching h'.matching hobs hB hcut
      (fun u _ e f he hf => (hrole u e f he hf).2.1)
      (fun u _ e f he hf => (hrole u e f he hf).1) hprev
  intro u hu q hsrc hobs hprev e f he hf htau
  obtain ⟨pre,s,old,hp,hsel,hcut,hy'⟩ := ha ⟨u,hu⟩ e he
  obtain ⟨pre',s',old',hp',hsel',hcut',hz'⟩ := ha' ⟨u,hu⟩ f hf
  obtain ⟨_,htag,hdec⟩ := hrole u e f he hf
  have hq : (itinerary old).length = q := by
    rw [← causal_owner _ s pre old hsel,← hp,hcut]
    rfl
  have hq' : (itinerary old').length = q := by
    rw [← causal_owner _ s' pre' old' hsel',← hp',← hdts,hcut']
    rfl
  have hu' : offset (neg y) old = u := hcut
  have hc := hcut.trans hcut'.symm
  rw [← htag] at hz'
  obtain ⟨h1,h2,h3⟩ := hdec hu
  refine Late.Decodes.agree hy' hz' htau hB (by rw [hq,hq']; exact hsrc) ?_ h1 h2 h3
  intro hv hv'
  exact Past.agree_late ks k D c Lb i query sat y z hy hz hp hp' hv hv'
    haFrame haFrame' h.matching h'.matching (by rw [hq,hq']; exact hobs) hB hc
    (fun u _ e f he hf => (hrole u e f he hf).2.1)
    (fun u _ e f he hf => (hrole u e f he hf).1) (fun v hv => hprev v (hv.trans_eq hu'))

#print axioms joint_pair
end TheoremP.Mobius.Stage.Ordinary
end

/-! ## D9WideDomain -/

/- #626 private H10. Precise domain transport for the causal image reader.
   No claim here of the outstanding generic collision argument. -/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary
open Finset Classical Matching Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF
  TheoremP.Graded.D9Assembly TheoremP.Mobius.NetData TheoremP.Graded.LocalGate MvPolynomial
  TheoremP.Light TheoremP.Light.Classes
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 512

section
variable {γ : Type} {m n b r : ℕ}
local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "Y" => Input Rs (n+b) n (Vtx (n+b) n)
variable (ks k D j t : ℕ) (c : MaskCode m n b) (Lb : γ → List (Term (m+b) m))
    (i : γ × Fin (5 * 2^r + 2))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))

def WideDomain (y : Y) : Prop :=
  let F := c.family r Lb
  let S := witnessSide ks k D (F i) query sat (witnessSeedBit ks k D F query sat i)
    (commitTagF ks k D F query sat i)
  y.1.2.card = j ∧ 256 * tagCount (tagAt S y (j := j)) 2 ≤ j+1 ∧
    SweepLog y.1.1 (c.originals r Lb i y.1.1)
      (supWit ks k D (F i) query sat y.1).log ∧
    ClassRemainder (F i y.1.1) (n/4096) (query y.1.1) ∧
    ∃ fs : List (ClassFrame (id : Finset (E (m+b) m) → Finset (E (m+b) m))
      ((m:ℝ)/(2^51*t)) t), AtLayout ks k D c Lb i query sat y fs

lemma wide_transcript (y : Y) :
    let F := c.family r Lb
    let S := witnessSide ks k D (F i) query sat (witnessSeedBit ks k D F query sat i)
      (commitTagF ks k D F query sat i)
    let s := s₀U (F i) (supWit ks k D (F i) query sat) y.1
    y.2 ∈ S.fictSet y.1.1 y.1.2 → y.2 ∈ transcripts CState.opts CState.next
       s.slots.length s := by
  intro F S s h
  exact h

def WideSlice (Wp : WordParamsX Rs (n+b) n j (2*n) (n/4096) (21*2^141*t)) : Prop :=
  let F := c.family r Lb
  let S := witnessSide ks k D (F i) query sat (witnessSeedBit ks k D F query sat i)
    (commitTagF ks k D F query sat i)
  let A := EncData.ofRestriction (witnessCenters ks k D (F i) query sat) (mkWordX S Wp)
  ∀ y z : Y, WideDomain ks k D j t c Lb i query sat y →
    WideDomain ks k D j t c Lb i query sat z →
    enc A S y = enc A S z → y.1.2.map y.1.1.edge = z.1.2.map z.1.1.edge

/-- The only nonempty-slice statement needed. No graph, ambient good event,
    or global decoder is required. -/
def WideReader : Prop :=
  ∀ {γ : Type} {m n b r ks k D j t : ℕ} (c : MaskCode m n b)
    (Lb : γ → List (Term (m+b) m)) (i : γ × Fin (5 * 2^r + 2))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n)),
    sat = c.policy k → 4096 ≤ n → b ≤ n → n ≤ m → 0 < t → 2^20*t ≤ j →
    (∀ q, ∀ J ∈ Lb q, CAvoidH J) →
    (∀ X ∈ fixedList r Lb i, X.H.card ≤ 819200*t) →
    ∃ Wp, WideSlice ks k D j t c Lb i query sat Wp

theorem WideReader.including_empty (hr : WideReader) (hsat : sat = c.policy k)
    (hn : 4096 ≤ n) (hb : b ≤ n) (hnm : n ≤ m) (ht : 0 < t)
    (hk : 2^20*t ≤ k) (hL : ∀ q, ∀ J ∈ Lb q, CAvoidH J)
    (hQ : ∀ X ∈ fixedList r Lb i, X.H.card ≤ 819200*t) :
    ∃ Wp, WideSlice ks k D j t c Lb i query sat Wp := by
  by_cases hj : 2^20*t ≤ j
  · exact hr c Lb i query sat hsat hn hb hnm ht hj hL hQ
  have hq : 0 < 21 * 2^141 * t := by positivity
  refine ⟨{ bits := fun _ _ => 0, ex := fun _ _ => ⟨0,by omega⟩,
            res := fun _ _ => ⟨0,by omega⟩, partner := fun _ _ => ⟨0,by omega⟩,
            cidx := fun _ _ => ⟨0,hq⟩ }, ?_⟩
  intro y z hy
  obtain ⟨he,_,_,_,fs,hc,_⟩ := hy
  exact False.elim (hj (hk.trans ((mem_supportFamily hc.1).2.1.trans_eq he)))
end

lemma wide_tag {γ : Type} {a c j N L Q : ℕ}
    {S : TreeSide γ a c (Vtx a c)} {Wp : WordParamsX γ a c j N L Q}
    {y : Input γ a c (Vtx a c)} (h : mkWordX S Wp y ∈ wordsX j N L Q) :
    256 * tagCount (tagAt S y (j := j)) 2 ≤ j+1 := by
  exact (mem_filter.mp (mem_sigma.mp (mem_filter.mp h).2).1).2

/-! Generic domain-reading interfaces. The concrete good restriction set and
    the network construction are parameters, not repeatedly unfolded terms. -/
section
variable {γ : Type} {m n b r : ℕ}
local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "Y" => Input Rs (n+b) n (Vtx (n+b) n)
variable (ks k D j : ℕ) (c : MaskCode m n b) (Lb : γ → List (Term (m+b) m))
    (i : γ × Fin (5 * 2^r + 2))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (Ω : Finset Rs)

def ReaderInputsR {γ : Type} {m n b r : ℕ}
    (ks k D j : ℕ) (c : MaskCode m n b)
    (Lb : γ → List (Term (m+b) m)) (i : γ × Fin (5*2^r+2))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (Ω : Finset (Restriction (m+b) m (n+b) n)) :
    Set (Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n)) := by
  classical
  exact
    let F := c.family r Lb
    let S := witnessSide ks k D (F i) query sat (witnessSeedBit ks k D F query sat i)
      (commitTagF ks k D F query sat i)
    let Z := Ω.sigma fun ρ => (supportFamily n b ks k D
      (F i ρ) (query ρ) (sat ρ)).filter fun T => T.card = j
    Inputs S ↑Z

def ReaderPackedR {γ : Type} {m n b r : ℕ}
    (ks k D j : ℕ) (c : MaskCode m n b)
    (Lb : γ → List (Term (m+b) m)) (i : γ × Fin (5*2^r+2))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (Ω : Finset (Restriction (m+b) m (n+b) n)) :
    Finset (Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n)) := by
  classical
  exact
    let F := c.family r Lb
    (Ω.sigma fun ρ => (supportFamily n b ks k D
        (F i ρ) (query ρ) (sat ρ)).filter fun T => T.card = j).sigma
      (fun x => transcripts CState.opts CState.next
        (s₀U (F i) (supWit ks k D (F i) query sat) x).slots.length
        (s₀U (F i) (supWit ks k D (F i) query sat) x))

lemma readerInputs_factsR {γ : Type} {m n b r : ℕ}
    (ks k D j : ℕ) (c : MaskCode m n b)
    (Lb : γ → List (Term (m+b) m)) (i : γ × Fin (5*2^r+2))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
    (sat : Restriction (m+b) m (n+b) n → State (n+b) n → List (Vtx (n+b) n))
    (omegaSet : Finset (Restriction (m+b) m (n+b) n))
    (y : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n))
    (hy : y ∈ ReaderInputsR ks k D j c Lb i query sat omegaSet) :
    y.1.1 ∈ omegaSet ∧ y.1.2.card = j ∧ Counted ks k D c Lb i query sat y ∧
      y ∈ ReaderPackedR ks k D j c Lb i query sat omegaSet := by
  have hρ : y.1.1 ∈ omegaSet := (mem_sigma.mp hy.1).1
  obtain ⟨hsup,hcard⟩ := mem_filter.mp (mem_sigma.mp hy.1).2
  have htr := wide_transcript ks k D c Lb i query sat y hy.2
  exact ⟨hρ,hcard,⟨hsup,htr⟩,mem_sigma.mpr ⟨hy.1,htr⟩⟩

variable (t : ℕ)
lemma readerLayout_introR
    {Jt : Finset (E (m+b) m) → Finset (E (m+b) m)} {θ : ℝ}
    (y : Y) (fs : List (ClassFrame Jt θ t))
    (hcount : Counted ks k D c Lb i query sat y)
    (hm : MaskAt c Lb i y.1.1)
    (ho : ClassFrame.Ordered fs)
    (ha : ClassFrame.Source.Aligned c.read (c.family r Lb i y.1.1)
        (ClassFrame.Source.events y.1.1
          (supWit ks k D (c.family r Lb i) query sat y.1).log) fs) :
    AtLayout ks k D c Lb i query sat y fs :=
  ⟨hcount,hm,ho,ha⟩

lemma readerDomain_introR
    (Wp : WordParamsX Rs (n+b) n j (2*n) (n/4096) (21*2^141*t))
    (y : Y) (hcard : y.1.2.card = j) :
    let F := c.family r Lb
    let S := TreeSide.ofLog (fun ρ _ => F i ρ)
      (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ,T⟩).log)
      (fun ρ T => (supWit ks k D (F i) query sat ⟨ρ,T⟩).used₀)
      (witnessSeedBit ks k D F query sat i) (commitTagF ks k D F query sat i)
    mkWordX S Wp y ∈ wordsX j (2*n) (n/4096) (21*2^141*t) →
    SweepLog y.1.1 (c.originals r Lb i y.1.1) (supWit ks k D (F i) query sat y.1).log →
    ClassRemainder (F i y.1.1) (n/4096) (query y.1.1) →
    (∃ fs : List (ClassFrame (id : Finset (E (m+b) m) → Finset (E (m+b) m))
      ((m:ℝ)/(2^51*t)) t), AtLayout ks k D c Lb i query sat y fs) →
    WideDomain ks k D j t c Lb i query sat y := by
  intro F S hword hlog hrem hLayout
  exact ⟨hcard,wide_tag (S := S) (Wp := Wp) hword,hlog,hrem,hLayout⟩
end

theorem readsImage_of_readerDomainR {γ : Type} {m n b : ℕ}
    (c : MaskCode m n b) (r k Δ : ℕ)
    (Lb : γ → List (Term (m+b) m)) (Ω : Finset (Restriction (m+b) m (n+b) n))
    (Wp : γ × Fin (5 * 2^r + 2) → ∀ j, WordParamsX
      (Restriction (m+b) m (n+b) n) (n+b) n j (2*n) (n/4096) (21 * 2^141 * (6*(r+1))))
    (hs : ∀ i j, WideSlice (2*k) k (16*Δ) j (6*(r+1)) c Lb i (c.query (6*(r+1))) (c.policy k) (Wp i j))
    (hd : ∀ (i : γ × Fin (5*2^r+2)) (j : ℕ) (y : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n)), y ∈ ReaderInputsR (2*k) k (16*Δ) j c Lb i (c.query (6*(r+1))) (c.policy k) Ω →
      WideDomain (2*k) k (16*Δ) j (6*(r+1)) c Lb i (c.query (6*(r+1))) (c.policy k) y) :
    c.ReadsImage r k Δ Lb Ω := by
  let bit := witnessSeedBit (2*k) k (16*Δ) (c.family r Lb) (c.query (6*(r+1))) (c.policy k)
  refine ⟨bit,Wp,?_⟩
  intro i j S Z A y hy z hz he
  exact hs i j y z (hd i j y hy) (hd i j z hz) he

lemma reads_of_wideReader {m n b a p d r Δ : ℕ} {ι σ : Type} [Fintype ι] [LinearOrder ι]
    (G : Net p σ ι d) (g : σ → Bool → NetData.Mark (a+b) a)
    (τ : Restriction (a+b) a (m+b) m) (hnm : n ≤ m)
    (hn : 4096 ≤ n) (hb : b ≤ n) (hkn : 64*(3*d9k r) ≤ 3*n)
    (hk : 1 ≤ d9k r) (hr : WideReader) :
    let Hb := HbR G (mkG G g) τ.fixed τ.row τ.col
    let L := fun i => TheoremP.Light.relab τ.row τ.col (lightO G g τ Hb i)
    let L₀ := fun i => TheoremP.Light.relab τ.row τ.col
      (lowO G g τ Hb ((m:ℝ)/(2^51*(6*(r+1):ℕ))) i)
    let Ω := goodΩ hnm (SBad (n := n)
      (unhit G (mkG G g) τ.fixed) (CtR G (mkG G g) τ.fixed τ.row τ.col) L₀
      (padU L (d9k r)) (6*(r+1)))
    ∀ c : MaskCode m n b, SweepData c (netBaseD G g τ Hb) L →
      (∀ i ∈ unhit G (mkG G g) τ.fixed,
        (JtR G τ.row τ.col (mkG G g) i ∩ univ ×ˢ univ).card ≤ 4096*(6*(r+1))*m) →
      c.ReadsImage r (d9k r) Δ (netBaseD G g τ Hb) Ω := by
  intro Hb L L₀ Ω c hdata hJ
  have hnp : 0 < n := by omega
  let t := 6*(r+1)
  let k := d9k r
  let D := 16*Δ
  let Lb := netBaseD G g τ Hb
  let F := c.family r Lb
  let query := c.query t
  let sat := c.policy k
  let bit := witnessSeedBit (2*k) k D F query sat
  have ht : 0 < t := by unfold t; omega
  have hQ := wide_fixed_bound (r := r) G g τ (by omega) hJ
  have per (i : ι × Fin (5*2^r+2)) (j : ℕ) :=
    WideReader.including_empty (2*k) k D j t c Lb i query sat hr rfl hn hb hnm ht
      le_rfl (net_avoids G g τ Hb) (hQ i)
  choose Wp hWp using per
  obtain ⟨hql, hw⟩ := sweep_query_words G g τ hnm r t hn
    hb ht (padU L k) hJ k (2*k) D c hdata _ _ _ bit Wp
  specialize hw (fun i ρ hρ T _ => MaskCode.sat_degree hdata r _ _ _ le_rfl hk hkn _ hql i ρ hρ T)
  have dom (i : ι × Fin (5*2^r+2)) (j : ℕ)
      (y : Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n))
      (hy : y ∈ ReaderInputsR (2*k) k D j c Lb i query sat Ω) :
      WideDomain (2*k) k D j t c Lb i query sat y := by
    obtain ⟨hρ,hcard,hcount,hpacked⟩ := readerInputs_factsR (2*k) k D j c Lb i query sat Ω y hy
    have hword := hw i (mem_univ _) j y hpacked
    have hlog := c.supWit_family r (2*k) k D Lb hnp
      (fun q J h => ⟨(hdata q J h).1,(hdata q J h).2.1⟩) query i y.1
    have hrem := sweep_remainder G g τ c hdata (hnm := hnm) r t hnp hb ht
      (padU L k) hJ i y.1.1 hρ
    obtain ⟨fs,ho,_,ha⟩ := sweep_source_trace G g τ c hdata (hnm := hnm)
      hnp r t (padU L k) i (2*k) k D y.1 hρ
    have hLayout := readerLayout_introR (ks := 2*k) (k := k) (D := D) (c := c)
      (Lb := Lb) (i := i) (query := query) (sat := sat) (t := t)
      y fs hcount (sweep_mask_at G g τ c hdata hnp r i y.1.1) ho ha
    exact readerDomain_introR (2*k) k D j c Lb i query sat t (Wp i j) y hcard
      hword hlog hrem ⟨fs,hLayout⟩
  exact readsImage_of_readerDomainR c r k Δ Lb Ω Wp hWp dom

theorem image_of_wideReader {r p d K : ℕ} (hK : 2^162 ≤ K)
    (hp₂ : 2 ≤ p) (hd : 2 ≤ d) (hr : WideReader) : ImageReady r p d K hK := by
  intro P Q ι _ _ _ _ G hs g τ Hb L L₀ Ω c hdata hJ
  have hkn := d9_3k_le_3n64 r p d hp₂ hd
  have hbn := d9b_lt_d9n r p d hp₂
  have hb : d9b r p d ≤ d9n r p d := by omega
  have hnm := d9_nm r p d K hK
  have hk : 1 ≤ d9k r := by unfold d9k; omega
  have hn : 4096 ≤ d9n r p d := by unfold d9k at hkn; omega
  exact reads_of_wideReader G g τ hnm hn hb hkn hk hr c hdata hJ

end TheoremP.Mobius.Stage.Ordinary
#print axioms TheoremP.Mobius.Stage.Ordinary.image_of_wideReader
end

/-! ## D9VerifiedReader -/
/- #626. Causal image proof on #991 3e0f0fa0. -/
noncomputable section
namespace TheoremP.Mobius.Stage.Ordinary
open Finset Classical Matching Deferred BlockCode ClassFrame ClassFrame.Source ChronoLane

variable {m n b t : ℕ}
set_option maxHeartbeats 14000000

variable {γ : Type} {r : ℕ}

variable (ks k D : ℕ) (c : MaskCode m n b) (Lb : γ → List (Term (m+b) m))
    (i : γ × Fin (5 * 2^r + 2))
    (query : Restriction (m+b) m (n+b) n → State (n+b) n → Term (n+b) n → List (Vtx (n+b) n))
local notation "sat" => c.policy k
local notation "F" => c.family r Lb
local notation "bitF" => witnessSeedBit ks k D F query sat i
local notation "wit" => supWit ks k D (F i) query sat
local notation "tags" => commitTagF ks k D F query sat i
local notation "baseSide" => TreeSide.ofLog (fun ρ _ => F i ρ)
    (fun ρ T => UnionWitness.log (wit (Sigma.mk ρ T))) (fun ρ T => UnionWitness.used₀ (wit (Sigma.mk ρ T))) bitF tags
local notation "Y" => Input (Restriction (m+b) m (n+b) n) (n+b) n (Vtx (n+b) n)

local notation "Orig" => Vtx (m+b) m
local notation "Full" => E (m+b) m
local notation "Loc" => Vtx (n+b) n
local notation "Rs" => Restriction (m+b) m (n+b) n
local notation "cs" => fun (y : Y) => centersAux (List.reverse (UnionWitness.log (wit (Sigma.fst y))))
local notation "pool" => budget ks k D c Lb i query sat
local notation "eligible" => Counted ks k D c Lb i query sat

local notation "oriented" => markCenter ks k D c Lb i query sat
variable {j : ℕ}
local notation "centersF" => (fun ρ T =>
  centersAux (List.reverse (UnionWitness.log (wit (Sigma.mk ρ T)))))

local notation "off" => (fun (_ : Y) (_ : Fin j) => false)
local notation "recF" => RoleWord.records ks k D F query sat i off
local notation "κF" => RoleWord.tags ks k D F query sat i off

local notation "Frm" => ClassFrame (id : Finset Full → Finset Full) ((m:ℝ)/(2^51*t)) t
local notation "Dom" => WideDomain ks k D j t c Lb i query sat
local notation "Prm" => WordParamsX Rs (n+b) n j (2*n) (n/4096) (21*2^141*t)
local notation "Dgt" => Late.Digits (819200*t) n
set_option exponentiation.threshold 512

theorem causal_slice (hn : 4096 ≤ n) (hb : b ≤ n) (ht : 0 < t) (hj : 2^20*t ≤ j)
    (hL : ∀ q, ∀ J ∈ Lb q, CAvoidH J)
    (hQ : ∀ X ∈ fixedList r Lb i, X.H.card ≤ 819200*t) :
    ∃ Wp, WideSlice ks k D j t c Lb i query sat Wp := by
  let _ : NeZero (2*n) := ⟨by omega⟩
  let _ : NeZero (n/4096) := ⟨by omega⟩
  let _ : NeZero (819200*t) := ⟨by omega⟩
  let _ : NeZero (21*2^141*t) := ⟨by positivity⟩
  have h16 : 16 ≤ j := by omega
  have hk : 128*(819200*t) ≤ 21*2^141*t := by omega
  have get : ∀ y : Y, ∃ (fs : List Frm) (a : Fin j → Dgt),
      Dom y → AtLayout ks k D c Lb i query sat y fs ∧ Certifies ks k D c Lb i query y a := by
    intro y
    by_cases h : Dom y
    · obtain ⟨_,_,_,hcap,fs,hf⟩ := h
      obtain ⟨a,ha⟩ := Late.digit_family (j:=j) ks k D c Lb i query hb hL hQ y hf.1 hf.2.1 hcap
      exact ⟨fs,a,fun _ => ⟨hf,ha⟩⟩
    · exact ⟨[],fun _ => (0,0,0),fun hy => False.elim (h hy)⟩
  choose layout a hg using get
  let W : Prm := { bits := fun _ _ => 0, partner := fun _ _ => 0
                   ex := fun y u => (a y u).2.1, res := fun y u => (a y u).2.2
                   cidx := fun y u => ⟨(a y u).1.val, (a y u).1.isLt.trans_le (by omega)⟩ }
  let E₀ := fun y : Y => (witnessSeed ks k D F query sat i y.1.1 y.1.2).map y.1.1.edge
  let U := fun y : Y => (witnessActive ks k D F query sat i y.1.1 y.1.2).map y.1.1.edge
  let placed := place baseSide W κF
  obtain ⟨ds,u,hpay⟩ := paid_word ks k D c Lb i query sat bitF hb ht hj hL hQ
    placed E₀ U layout recF
  let feed := withFlags E₀ U ds layout
  let supportAt := fun y : Y => y.1.2.map y.1.1.edge
  let orig := installPartners W (visibleAt ks k D (F i) query sat bitF tags placed) supportAt layout
  let sched := fun y : Y => scheduleEmb j _ (u y)
  let prior := RoleWord.assign ks k D F query sat i orig ht hj feed layout off sched
  let oldWord := mkWordX baseSide prior
  let ev := causalClock (j:=j) ks k D c Lb i query sat
  let bits := causalBits ks k D c Lb i query sat h16
  have all (y : Y) (hy : Dom y) :=
    wide_actual ks k D c Lb i query sat ht hj hk orig feed layout sched y
      (hg y hy).1 hy.1 hy.2.1 (fun v _ => (a y v).1.isLt) (ev y) (bits y)
  choose recd hr using all
  let out := fun y : Y => if hy : Dom y then Wide626.encode ht hj hk (recd y hy)
    else oldWord y
  let finalW := Wide626.installWord baseSide out
  have eq (y : Y) (hy : Dom y) : mkWordX baseSide finalW y =
      Wide626.encode ht hj hk (recd y hy) := by
    obtain ⟨hd,hl⟩ := RoleWord.order_spec ks k D F query sat i y (hg y hy).1.1.1 hy.1
    have he : out y = Wide626.encode ht hj hk (recd y hy) := dite_eq_left hy
    exact (Wide626.install_record baseSide out ht hj hk y hd hl _ prior he
      (hr y hy).2.2.2.2.2.2).trans he
  refine ⟨finalW,?_⟩
  intro y z hy hz henc
  have hw : mkWordX baseSide finalW y = mkWordX baseSide finalW z := congrArg Prod.snd henc
  rw [eq y hy,eq z hz] at hw
  have hrec := Wide626.encode_inj ht hj hk hw
  obtain ⟨_,hfy,hey,hly,hby,hsy,howy⟩ := hr y hy
  obtain ⟨_,hfz,hez,hlz,hbz,hsz,howz⟩ := hr z hz
  rw [hrec] at hfy hey hly hby hsy howy
  have hw0 : oldWord y = oldWord z := howy.symm.trans howz
  have hfixed := congrArg Prod.fst henc
  obtain ⟨⟨cy,dy,oy,ay⟩,gy⟩ := hg y hy
  obtain ⟨⟨cz,dz,oz,az⟩,gz⟩ := hg z hz
  have hc := (events_labels _ _).symm.trans ay.labels
  have hc' := (events_labels _ _).symm.trans az.labels
  have hlen := hfy.symm.trans hfz
  have hdates := causal_agreement ks k D c Lb i query sat h16 cy cz hy.1 hz.1 ay az
    hlen (hey.symm.trans hez) (hby.symm.trans hbz)
  have hsize : (layout y).length ≤ j+1 := by
    rw [← hfy]
    exact Nat.le_of_lt_succ (recd z hz).2.1.1.frames.isLt
  have hrole := RoleWord.transport_at ks k D F query sat i orig ht hj feed layout off sched
    y cy.1 hy.1 z cz.1 hz.1 hw0
  have heq : fullWord ks k D (F i) query sat bitF tags placed ht hj E₀ U ds layout recF u = prior := rfl
  dsimp only at hpay
  rw [heq] at hpay
  obtain ⟨by₁,bs,R,_,hm,_,hp⟩ := hpay y cy hy.1 oy hc
  obtain ⟨bz₁,bs',R',_,hm',_,hp'⟩ := hpay z cz hz.1 oz hc'
  have hbw : mkWordX baseSide prior y = mkWordX baseSide prior z := hw0
  have hv : visibleAt ks k D (F i) query sat bitF tags prior y =
      visibleAt ks k D (F i) query sat bitF tags prior z := hfixed
  rw [← hbw,← hv] at bz₁
  rw [← hbw] at hp'
  have pair := joint_pair ks k D c Lb i query cy cz hp hp'
    (d:=feed y) (d':=feed z) hm hm' dy dz ay az oy oz by₁ bz₁ hsize hlen
    (hly.symm.trans hlz) (congrArg Option.isSome (hsy.symm.trans hsz)) hdates
    (causal_offset ks k D c Lb i query sat cy hy.1).le hfixed gy gz (by
      intro w e f he hf
      obtain ⟨hflag,htag,hpos⟩ := hrole w e f he hf
      refine ⟨hflag,htag,fun hu => ?_⟩
      obtain ⟨hcmt,hsat,hres⟩ := hpos hu
      exact ⟨fun h => Fin.ext (congrArg (fun d : Fin (21*2^141*t) => d.val) (hcmt h)),hsat,hres⟩)
  exact RoleWord.image_of_observations ks k D F query sat i y cy.1 hy.1 z cz.1 hz.1 hc pair.1 pair.2

theorem causal_reader : WideReader := by
  intro γ m n b r ks k D j t c Lb i query policy0 hs hn hb _ ht hj hL hQ
  subst policy0
  exact causal_slice ks k D c Lb i query hn hb ht hj hL hQ

#print axioms causal_reader
end TheoremP.Mobius.Stage.Ordinary
end

/-! ## D9Endpoint626 -/
/- #626. Private H10. On the written ModTree.Script convention of #991. -/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical Matching Graded Graded.Tail Switch RankApprox ModFrege Deferred Switch.DNF
  TheoremP.Graded.D9Assembly TheoremP.Mobius.NetData TheoremP.Graded.LocalGate MvPolynomial
  TheoremP.Light TheoremP.Light.Classes

set_option maxHeartbeats 8000000
set_option exponentiation.threshold 512


variable {r p d N B K : ℕ} [Fact p.Prime]

theorem causal_image (hd : 2 ≤ d) (hK : 2^162 ≤ K) : ImageReady r p d K hK :=
  Ordinary.image_of_wideReader hK (Fact.out : p.Prime).two_le hd Ordinary.causal_reader

theorem causal_injection (hd : 2 ≤ d) (hK : 2^162 ≤ K) : InjectionReady r p d K hK :=
  injection_of_image (hK:=hK) (causal_image hd hK)

theorem causal_surplus (hd : 2 ≤ d) (hK : 2^162 ≤ K) (hK' : K ≤ 2^230)
    {F : CNF (Fin (N+B) × Fin N)} (hF : F ⊆ FPHPT (Fin (N+B)) (Fin N))
    {l : ModTree.Script p (Fin (N+B) × Fin N)}
    (ref : ModTree.Refutes F l) (limit : ModTree.depth l ≤ d) :
    let t := 6*(Nat.clog 2 (ModTree.size l)+1)
    N < A9 p d K * t^(6*d-9) + (B-1) * (U9 p d K * t^(5*d-8)) :=
  d9_surplus_of_injection hd hK hK' hF ref limit (causal_injection hd hK)

theorem causal_fphp (hd : 2 ≤ d) (hK : 2^162 ≤ K) (hK' : K ≤ 2^230)
    {F : CNF (Var N)} (hF : F ⊆ FPHP N)
    {l : ModTree.Script p (Var N)} (ref : ModTree.Refutes F l)
    (limit : ModTree.depth l ≤ d) :
    ((N:ℝ) / (A9 p d K : ℝ))^(((6*d-9 : ℕ) : ℝ)⁻¹) / 6 - 2 <
      Real.logb 2 (ModTree.size l) :=
  d9_fphp_of_injection hd hK hK' hF ref limit (causal_injection hd hK)

theorem causal_php (hd : 2 ≤ d) (hK : 2^162 ≤ K) (hK' : K ≤ 2^230)
    {l : ModTree.Script p (Var N)} (ref : ModTree.Refutes (PHP N) l)
    (limit : ModTree.depth l ≤ d) :
    ((N:ℝ) / (A9 p d K : ℝ))^(((6*d-9 : ℕ) : ℝ)⁻¹) / 6 - 2 <
      Real.logb 2 (ModTree.size l) :=
  d9_php_of_injection hd hK hK' ref limit (causal_injection hd hK)

#print axioms causal_image
#print axioms causal_injection
#print axioms causal_surplus
#print axioms causal_fphp
#print axioms causal_php
end TheoremP.Mobius.Stage
end

/-! ## D9Envelope -/
/- #626. Explicit dependence, including simultaneously varying prime and depth. -/
noncomputable section
namespace TheoremP.Mobius.Stage
open TheoremP.Graded.D9Assembly
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2800000

theorem explicit_costs (p d t : ℕ) (hd : 2 ≤ d) :
    A9 p d (2^162)*t^(6*d-9) =
      2^492 * p^2 * (p-1)^5 * (d+1)^2 * ((p-1)*t)^(6*d-9) ∧
    U9 p d (2^162)*t^(5*d-8) =
      2^422 * p * (p-1)^4 * (d+1) * ((p-1)*t)^(5*d-8) := by
  obtain ⟨q,rfl⟩ : ∃ q, d = q+2 := ⟨d-2, by omega⟩
  unfold A9 U9 C9 LC
  rw [show q+2-1 = q+1 by omega, show q+2-2 = q by omega,
      show 6*(q+2)-9 = q*6+3 by omega, show 5*(q+2)-8 = q*5+2 by omega]
  simp only [mul_pow,pow_add,pow_mul]
  constructor <;> ring

end TheoremP.Mobius.Stage
end

/-! ## D9Tradeoff -/
/- #626. Written size with uniform depth and prime dependence.
   A single large term is necessary. -/
noncomputable section
namespace TheoremP.Mobius.Stage
open ModFrege
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2000000
variable {N B p d : ℕ} [Fact p.Prime]

theorem causal_tradeoff (hd : 2 ≤ d)
    {F : CNF (Fin (N+B) × Fin N)} (hF : F ⊆ FPHPT (Fin (N+B)) (Fin N))
    {l : ModTree.Script p (Fin (N+B) × Fin N)}
    (ref : ModTree.Refutes F l) (limit : ModTree.depth l ≤ d) :
    let t := 6*(Nat.clog 2 (ModTree.size l)+1)
    let x := (p-1)*t
    let A := 2^492 * p^2 * (p-1)^5 * (d+1)^2 * x^(6*d-9)
    let U := 2^422 * p * (p-1)^4 * (d+1) * x^(5*d-8)
    N < A + (B-1)*U ∧ (N < 2*A ∨ N < 2*((B-1)*U)) := by
  intro t x A U
  have h := causal_surplus hd (K:=2^162) le_rfl
    (Nat.pow_le_pow_right (by decide) (by decide)) hF ref limit
  change N < A9 p d (2^162)*t^(6*d-9) + (B-1) * (U9 p d (2^162) * t^(5*d-8)) at h
  rw [(explicit_costs p d t hd).1,(explicit_costs p d t hd).2] at h
  change N < A + (B-1)*U at h
  exact ⟨h,by omega⟩

#print axioms causal_tradeoff
end TheoremP.Mobius.Stage
end

/-! ## D9Forest626 -/
/- #626. Preserve the shared forest / net gate count, before charging
   it to the total written tree size. Adapts D9Script and the padding
   argument of TheoremP.NetScript.functional_padded. -/
noncomputable section
namespace TheoremP.Mobius.Stage
open Finset Classical ModFrege Graded TheoremP.Mobius.NetData
set_option exponentiation.threshold 512
set_option maxHeartbeats 2400000
variable {r p d K N B : ℕ} [Fact p.Prime]

theorem causal_net {P Q ι : Type} [Fintype P] [Fintype Q] [Fintype ι]
    (hd : 2 ≤ d) (hK : 2^162 ≤ K) (hK' : K ≤ 2^230)
    (G : Net p (P × Q) ι d)
    (hk : 1 ≤ B) (hq : B*(2*d9m r p d K) ≤ Fintype.card Q)
    (hp : Fintype.card P ≤ Fintype.card Q + B*d9b r p d)
    {F : CNF (P × Q)} (hF : F ⊆ FPHPT P Q) (ref : Refutation G F) :
    2^r < Fintype.card ι := by
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  let U := Fin (Fintype.card Q + B*d9b r p d)
  obtain ⟨f⟩ : Nonempty (P ↪ U) := Function.Embedding.nonempty_of_card_le (by simpa [U] using hp)
  have hcard : Fintype.card U = Fintype.card Q + B*d9b r p d := Fintype.card_fin _
  have hl : 2*d9m r p d K+d9b r p d ≤ Fintype.card U := by
    rw [hcard]
    exact Nat.add_le_add ((Nat.le_mul_of_pos_left _ hk).trans hq) (Nat.le_mul_of_pos_left _ hk)
  by_contra! hs
  exact tileBarrier_of_injection hd hK hK' (causal_injection hd hK) (padNet f G) hs
    hk hq hl hcard.le (pad_refutation f G hF ref)

theorem causal_net_surplus {P Q ι : Type} [Fintype P] [Fintype Q] [Fintype ι]
    (hd : 2 ≤ d) (hK : 2^162 ≤ K) (hK' : K ≤ 2^230)
    (G : Net p (P × Q) ι d)
    {F : CNF (P × Q)} (hF : F ⊆ FPHPT P Q) (ref : Refutation G F) :
    let r := Nat.clog 2 (Fintype.card ι)
    let t := 6*(r+1)
    let s := Fintype.card P - Fintype.card Q
    Fintype.card Q < cutoff9 r p d K s ∧
      Fintype.card Q < A9 p d K * t^(6*d-9) + (s-1)*(U9 p d K * t^(5*d-8)) := by
  intro r t s
  have hlt : Fintype.card Q < cutoff9 r p d K s := by
    by_contra! h
    obtain ⟨hk,hb⟩ := copies9_spec r p d s
    have hp : Fintype.card P ≤ Fintype.card Q + copies9 r p d s*d9b r p d := by
      unfold s at *; omega
    exact (not_lt_of_ge (Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card ι)))
      (causal_net hd hK hK' G hk h hp hF ref)
  exact ⟨hlt,hlt.trans_le (cutoff9_le r p d K s hd)⟩

theorem causal_forest (hd : 2 ≤ d) (hK : 2^162 ≤ K) (hK' : K ≤ 2^230)
    {F : CNF (Fin (N+B) × Fin N)} (hF : F ⊆ FPHPT (Fin (N+B)) (Fin N))
    {l : ModTree.Script p (Fin (N+B) × Fin N)}
    (ref : ModTree.Refutes F l) (limit : ModTree.depth l ≤ d) :
    let r := Nat.clog 2 (ModTree.forest l).card
    let t := 6*(r+1)
    N < cutoff9 r p d K B ∧
      N < A9 p d K * t^(6*d-9) + (B-1)*(U9 p d K * t^(5*d-8)) := by
  obtain ⟨G,hG,_⟩ := ref.compile limit
  simpa only [Fintype.card_fin,Fintype.card_coe,Nat.add_sub_cancel_left] using
    causal_net_surplus hd hK hK' G hF hG


/-- Real-log conversion adapted from D9Script.d9_limit. -/
theorem causal_net_log {P Q ι : Type} [Fintype P] [Fintype Q] [Fintype ι]
    (hd : 2 ≤ d) (hK : 2^162 ≤ K) (hK' : K ≤ 2^230)
    (G : Net p (P × Q) ι d) (hp : Fintype.card P ≤ Fintype.card Q + 1)
    {F : CNF (P × Q)} (hF : F ⊆ FPHPT P Q) (ref : Refutation G F) :
    ((Fintype.card Q : ℝ) / (A9 p d K : ℝ))^(((6*d-9 : ℕ) : ℝ)⁻¹) / 6 - 2 <
      Real.logb 2 (Fintype.card ι) := by
  let S := Fintype.card ι
  let N := Fintype.card Q
  let t := 6*(Nat.clog 2 S+1)
  let a := 6*d-9
  have ha : a ≠ 0 := by unfold a; omega
  have hz : Fintype.card P - Fintype.card Q - 1 = 0 := by omega
  have h : N < A9 p d K * t^a := by
    simpa only [hz,zero_mul,add_zero] using (causal_net_surplus hd hK hK' G hF ref).2
  have hK₀ : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hA : 0 < (A9 p d K : ℝ) := by exact_mod_cast A9_pos p d hK₀
  have hx : (N:ℝ) / (A9 p d K : ℝ) < (t:ℝ)^a := by
    rw [div_lt_iff₀ hA, mul_comm]
    exact_mod_cast h
  have hr := Real.rpow_lt_rpow (by positivity) hx
    (show (0:ℝ) < (a:ℝ)⁻¹ by
      exact inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero ha))
  rw [Real.pow_rpow_inv_natCast (Nat.cast_nonneg t) ha] at hr
  have ht : (t:ℝ) ≤ 6*(Real.logb 2 S + 2) := by
    unfold t
    push_cast
    linarith [clog_le_logb S]
  change ((N:ℝ) / (A9 p d K : ℝ))^((a:ℝ)⁻¹) / 6 - 2 < Real.logb 2 S
  linarith


theorem causal_php_forest (hd : 2 ≤ d) (hK : 2^162 ≤ K) (hK' : K ≤ 2^230)
    {l : ModTree.Script p (Var N)} (ref : ModTree.Refutes (PHP N) l)
    (limit : ModTree.depth l ≤ d) :
    ((N:ℝ) / (A9 p d K : ℝ))^(((6*d-9 : ℕ) : ℝ)⁻¹) / 6 - 2 <
      Real.logb 2 (ModTree.forest l).card := by
  obtain ⟨G,hG,_⟩ := ref.compile limit
  have hs : PHP N ⊆ FPHPT (Fin (N+1)) (Fin N) := FPHP_eq N ▸ PHP_subset_FPHP N
  simpa only [Fintype.card_fin,Fintype.card_coe] using
    causal_net_log hd hK hK' G (by simp) hs hG

#print axioms causal_net_surplus
#print axioms causal_forest
#print axioms causal_net_log
#print axioms causal_php_forest
end TheoremP.Mobius.Stage
end
