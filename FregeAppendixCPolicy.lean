module

public import FregeAppendixCGeometry

@[expose] public section

open Classical Finset Real
noncomputable section
namespace TheoremP.Mobius.Stage
open Matching Deferred FregeAppendixC TheoremP.Light ModTree
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 400000
variable {M n b w L k p : ℕ}

/-- The actual class policy is empty when the original diffuse graph is empty. -/
def appendixQuery (τ:SecondR M n b) (t:ℕ) :
    State (n+b) n→Term (n+b) n→List (Vtx (n+b) n) :=
  sourceQuery (univ:Finset Unit) (fun _=>∅) {τ} t τ

/-- Any actual class policy, regardless of source indexing, agreement set
or source graphs, is empty when the retained term has no diffuse edges. -/
theorem appendixSourceQueryNil {ι:Type} (Is:Finset ι) (Jt:ι→Finset (E (M+b) M))
    (Ω:Finset (SecondR M n b)) (τ:SecondR M n b) (t:ℕ) (st:State (n+b) n)
    (J:Term (n+b) n) (h:J.C=∅) : sourceQuery Is Jt Ω t τ st J=[] := by
  simp [sourceQuery,h]

theorem appendixQueryNil (τ:SecondR M n b) (t:ℕ) (st:State (n+b) n) (J:Term (n+b) n)
    (h:J.C=∅) : appendixQuery τ t st J=[] := by
  unfold appendixQuery
  exact appendixSourceQueryNil _ _ _ _ _ _ _ h

/-- No actual full-board saturation query is possible if every original
processed diffuse graph is empty. This refers to the original graphs,
not merely the residual graphs at the final restriction. -/
theorem appendixSatSweepEmpty (τ:SecondR M n b) (hM:0<M) (k:ℕ) (st:State (n+b) n)
    (xs:List (Term (M+b) M)) (hx:∀J∈xs,J.C=∅) : satSweep τ xs k st=[] := by
  have hU : unionC xs=∅ := by
    induction xs with
    | nil => rfl
    | cons J ys ih =>
      have hJ := hx J (by simp)
      have hy := ih (fun Y hY=>hx Y (by simp [hY]))
      change J.C ∪ unionC ys=∅
      rw [hJ,hy] <;> simp
  have hOrder : satOrder τ xs st.P=[] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro v hv
    have hh := ((satOrder_mem τ xs).mp hv).1
    unfold SatOrig origDeg at hh
    rw [hU] at hh
    cases hV:τ.vertex v <;> simp [oppSide,hV] at hh <;> omega
  simp [satSweep,hOrder]

/-- In this all-empty case the restore has exactly the same diffuse set as
every original processed term. The saturation implementation uses only
the union of these sets, and the allowed/dense payload is immaterial. -/
def appendixRestore (_J : Term (n+b) n) : Term (M+b) M := ⟨∅,fun _=>∅,∅⟩

def appendixSat (τ:SecondR M n b) (k:ℕ) (st:State (n+b) n) : List (Vtx (n+b) n) :=
  satSweep τ (st.processed.map appendixRestore) k st

theorem appendixSatNil (τ:SecondR M n b) (hM:0<M) (k:ℕ) (st:State (n+b) n) :
    appendixSat τ k st=[] := by
  unfold appendixSat
  apply appendixSatSweepEmpty τ hM
  intro J hJ
  obtain ⟨Q,_,rfl⟩ := List.mem_map.mp hJ
  rfl

/-- The specific query source used for the all-empty-diffuse collection
has no queries even on unused states. Every listed source graph is empty. -/
theorem appendixQueryAllNil (τ:SecondR M n b) (t:ℕ) (st:State (n+b) n)
    (J:Term (n+b) n) : appendixQuery τ t st J=[] := by
  unfold appendixQuery sourceQuery
  split
  · rename_i h
    obtain ⟨_,hC,s,_,heq⟩ := h
    have hE : τ.residual (∅:Finset (E (M+b) M))=∅ := by
      ext e
      simp [Restriction.residual]
    exact (hC (heq.trans hE)).elim
  · rfl


#print axioms appendixQueryNil
#print axioms appendixSatSweepEmpty
#print axioms appendixQueryAllNil
end TheoremP.Mobius.Stage
