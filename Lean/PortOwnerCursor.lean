import PortOwnerBeat
/-! A length-N push or pop reads one raw mask bit per coordinate, preserving the older rows, descriptors and all value cells. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart hiding physical
open PortChart.Replay (hop hopRun jumped Untouched)
open PortGauge.Trim.Yard (runUp runUpRun vault)
open PortGauge.Trim.Yard.Files (rootCell)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {z : Ctrl F P} {V H D C S M A B E L T n r : Nat}

namespace Machine

variable {add : Bool}
structure Scan (x y : Ctrl F P) (add : Bool) (M C T N B j : Nat) : Prop where
  c : y.index 30=C+j
  t : y.index 31=T+j
  m : y.index 32=M+j
  counter : y.index 33=1+j
  donor : y.index 34=B
  zero : y.index 35=0
  last : y.index 36=1+N
  keep : ∀i,outside C T j i→y.index i=x.index i
  row : ∀i<j,y.index (C+i)=nextRow add (x.index (M+i)) (x.index (C+i)) (x.index (T+i))
  cap : ∀i<j,y.index (T+i)=nextCrown add (x.index (M+i)) (x.index (C+i)) (x.index (T+i)) (1+i) B
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Scan.step (sc : Scalars P) (u : Input F P) (h : Scan x y add M C T N B j)
    (low : 49≤M) (high : M+N≤C) (tall : C+N≤T) (lt : j<N) :
    ∃z,Runs sc u (localStep add) y z 13 ∧ Scan x z add M C T N B (j+1) := by
  obtain ⟨z,q,p⟩:=beatRun sc u add h.c h.t h.m h.counter h.donor h.zero
    (by omega) (by omega) (by omega)
  have stay (i : Nat) (a : outside C T (j+1) i) : z.index i=x.index i := by
    rw [p.keep i (by unfold outside at *;omega),h.keep i (by unfold outside at *;omega)]
  refine ⟨z,q,by rw [p.c,Nat.add_assoc],by rw [p.t,Nat.add_assoc],
    by rw [p.m,Nat.add_assoc],by rw [p.j₁,Nat.add_assoc],?_,?_,?_,stay,?_,?_,
    p.field.trans h.field,p.val.trans h.val,p.res.trans h.res⟩
  · rw [p.keep _ (by unfold outside;omega),h.donor]
  · rw [p.keep _ (by unfold outside;omega),h.zero]
  · rw [p.keep _ (by unfold outside;omega),h.last]
  · intro i l
    by_cases e : i=j
    · subst i
      rw [p.row,h.keep _ (by unfold outside;omega),h.keep _ (by unfold outside;omega),
        h.keep _ (by unfold outside;omega)]
    rw [p.keep _ (by unfold outside;omega),h.row _ (by omega)]
  intro i l
  by_cases e : i=j
  · subst i
    rw [p.cap,h.keep _ (by unfold outside;omega),h.keep _ (by unfold outside;omega),
      h.keep _ (by unfold outside;omega)]
  rw [p.keep _ (by unfold outside;omega),h.cap _ (by omega)]

theorem cursorRun (sc : Scalars P) (u : Input F P) (add : Bool)
    (c : x.index 30=C) (t : x.index 31=T) (m : x.index 32=M) (i₀ : x.index 33=1)
    (b : x.index 34=B) (z₀ : x.index 35=0) (last : x.index 36=1+N)
    (low : 49≤M) (high : M+N≤C) (tall : C+N≤T) :
    ∃z,Runs sc u (cursor add) x z (N*(13+2)+1) ∧ Scan x z add M C T N B N := by
  refine iterate (fun j z=>Scan x z add M C T N B j) ?_ ?_ ?_
  · exact ⟨c,t,m,i₀,b,z₀,last,fun _ _=>rfl,fun _ l=>False.elim (by omega),
      fun _ l=>False.elim (by omega),rfl,rfl,rfl⟩
  · intro i lt y h
    exact ⟨by rw [test,h.last,h.counter];omega,h.step sc u low high tall lt⟩
  intro y h
  rw [test,h.last,h.counter];exact Nat.le_refl _

#print axioms cursorRun
end Machine

end PortOwnerView

