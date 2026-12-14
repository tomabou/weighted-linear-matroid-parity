import PortChartAmbientView

/-! The actual recovered labelled chart computes the simultaneous
change of dictionary.  Derivation via the unique solution of the
post basis equations, not an equality of formal inverses on invalid
rows. -/
namespace PortChart.SlotReplay
open Lean.Grind ParityCode ParityBridge ParityInsertAug ParityPeelMixed ParityBud
  ParityNonzero PortChart.Logical PortSlotBijection
open PortPivotSeries (ambient Legal)
open StencilClipSpec (agrees)
open StencilPivotQueue (Pairs)
open FiveStore (Mat)
open ParityInit (Table Valid)
set_option maxHeartbeats 2400000
set_option maxRecDepth 4900
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] {M A : Mat F} {R C X Y B N E : List Nat}
  {S : Labels} {xs : Pairs} {n i j : Nat} {Q : Table Nat F}

variable {H : List Nat}

theorem permTarget (ok : Valid (column R A) R (R++C) (fun _=>(0:Nat)) Q)
    (new : ∀i,i∈Q.B ↔ (i∈R ∧ i∉X) ∨ i∈Y)
    (nr : R.Nodup) (nb : B.Nodup) (eq : R.length=B.length)
    (old : R.Perm (H++X)) (now : B.Perm (H++Y)) : Q.B.Perm B := by
  apply ParityAcyclic.full nb
  · intro i m
    apply (new i).mpr
    rcases List.mem_append.mp (now.subset m) with h|y
    · have d := (List.nodup_append.mp (old.nodup_iff.mp nr)).2.2
      exact .inl ⟨old.mem_iff.mpr (List.mem_append_left _ h),fun x=>d _ h _ x rfl⟩
    exact .inr y
  exact Nat.le_of_eq (ok.basis.1.trans eq)

variable [DecidableEq F]

theorem basisSolve (ok : Valid (column R A) R (R++C) (fun _=>(0:Nat)) Q)
    (nr : R.Nodup) (nb : B.Nodup) (eq : R.length=B.length) (post : Q.B.Perm B)
    (i : Nat) (hi : i∈B) (j : Nat) (hj : j∈Q.N) :
    ForestSquare.gauss N R B (column R A) (column R A) i j = Q.M i j := by
  have perm (f : Nat→F) (x : Nat) :
      mv (column R A) Q.B f x=mv (column R A) B f x :=
    lin_perm _ post
  have reg : ParityRank.Free (column R A) R B := by
    intro f nil y m
    exact ok.basis.2.2 f (fun x hx=>(perm f x).trans (nil x hx)) y (post.mem_iff.mpr m)
  refine ForestSquare.solutionUnique reg
    (v:=fun z=>ForestSquare.gauss N R B (column R A) (column R A) z j)
    (w:=fun z=>Q.M z j) ?_ i hi
  intro x hx
  rw [ForestSquare.solve N nr nb eq reg _ j x hx,←perm]
  have e := ok.rep.real x hx j hj
  refine e.symm.trans ?_
  apply congr_lin
  intro k _
  change column R A x k * (Q.M k j - 0) = column R A x k * Q.M k j
  grind

theorem Ready.computes (p : Ready n S M A R C)
    (cut : PortSlotExchange.Cut (chart A R C) X Y)
    (rp : (xs.map Prod.fst).Perm (X.map (slot S)))
    (cp : (xs.map Prod.snd).Perm (Y.map (slot S))) (good : Legal n M xs)
    (nb : B.Nodup) (eq : R.length=B.length)
    (old : R.Perm (H++X)) (now : B.Perm (H++Y))
    (cols : N⊆R++C) (out : ∀j∈N,j∉B) :
    agrees (ForestSquare.gauss N R B (column R A) (column R A))
      (view (travel S xs) (ambient M xs)) B N ∧
    Disjoint (travel S xs) ∧ ∀i∈R++C,slot (travel S xs) i<n := by
  obtain ⟨Q',v,hit,data,safe,room⟩:=p.replay cut rp cp good
  have nr := (List.nodup_append.mp p.nd).1
  have perm := permTarget v hit nr nb eq old now
  refine ⟨?_,safe,room⟩
  intro i hi j hj
  have col : j∈Q'.N := (List.mem_append.mp (v.part.subset (cols hj))).resolve_left
    (fun e=>out _ hj (perm.subset e))
  exact (basisSolve v nr nb eq perm i hi j col).trans (data _ (perm.mem_iff.mpr hi) _ col)

#print axioms permTarget
#print axioms basisSolve
#print axioms Ready.computes
end PortChart.SlotReplay
