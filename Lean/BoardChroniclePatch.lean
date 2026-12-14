import BoardChroniclePriced
import PortCueSettledLedger
namespace PortChart.Exit.Chronicle
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open PortController (grand)
open FiveRoundsLedger (Family below nodes kids)
open PortLedger (Forest Valid Record cuts FamilyDrop)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
variable {F P : Type} [IntModule P] [LE P] {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w v : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y a b g : Nat} {L : List Nat} {f : Family} {d : Record} {label : Nat→Nat}
variable [Field F] [DecidableEq F] [DecidableLE P] [DecidableEq P]
  [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D r t : Nat} {c : Cutout}
open PortPivot ParityLayout ParitySenderTrack
open ForestLine.Executable (Cutout)
local notation "At" => s.desk.s.g.block
local notation "Gate" => s.desk.s.gate
local notation "Span" => c.keys s.desk.s.g.block
local notation "New" => w.folder s.desk c t b
local notation "K" => Desk.spare w.cs
open PortLedger (Outside Valid Record UniqueIn)
open PortPulse (Calls pause active make)
open FiveScanOuter (Chain)
variable {o : PortLedger.Outside} {prior : Calls} {δ : Lex P} {new : Record}
open Station (forgetKey)
open BoardCalendar (Log)
variable {z : Frontline F P} {l₀:Log F P} {q:Pocket F P} {a₀:RoundState sc u s w routes storage}
open BoardCalendar (Sample Adjust)
open FiveStoreBudget (adds forced)
open PortOuterCalendar (tasks)
open PortPrefix (Extends size)
open PortBill (lines physical)
open PortBufferStart (blank)
open PortEpoch (Account)
variable {V W Z : PortPrefix.Book F P} {pts : List (Sample F P)} {clock : Sample F P}
  {rank rem : Nat} {d' : Record}

open FiveStore (Mat Store Op)
open PortPulseRetire (retired ops)
open PortClip (action released)
open PortCue (sweptBook opcode)
open Sweeper (deck order)
open FiveRoundsWork (Batch Visits)
open FiveBill (touches)
variable {es fs : List (Op F)} {ds : List Nat} {bs : List Batch} {N M J n k₀ : Nat}
  {owner : Nat→Nat} {old cur : Store F}



structure Patch (J N:Nat) (es:List (Op F)) : Prop where
  amount : adds es ≤ J
  graft : touches es ≤ N
  routine : forced es = 0

theorem Patch.concat (a:Patch i N es) (b:Patch j M fs) :
    Patch (i+j) (N+M) (es++fs) := by
  refine ⟨?_,?_,?_⟩
  · simp only [adds,List.map_append,List.sum_append_nat]
    exact Nat.add_le_add a.amount b.amount
  · simp only [FiveBill.touches,List.map_append,List.sum_append_nat]
    exact Nat.add_le_add a.graft b.graft
  · have p:=a.routine
    have q:=b.routine
    unfold forced at *
    simp only [List.map_append,List.sum_append_nat,p,q,Nat.add_zero]

theorem Patch.empty : Patch 0 0 ([] : List (Op F)) := ⟨Nat.le_refl _,Nat.le_refl _,rfl⟩

theorem Patch.born (r:Store F) (l:Log F P) (s:Frontline F P) (i j k t:Nat) :
    Patch 1 0 [action r l s i j k t] := ⟨Nat.le_refl _,Nat.le_refl _,rfl⟩

theorem Patch.retire (ds:List Nat) : Patch (2*ds.length) 0 (ops F ds) := by
  induction ds with
  | nil => exact Patch.empty
  | cons d ds ih =>
    have a:Patch 2 0 ([.retireRow d,.retireCol d] : List (Op F)) := ⟨Nat.le_refl _,Nat.le_refl _,rfl⟩
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact a.concat ih

theorem Patch.batch (p:Visits N owner [] bs) :
    Patch 0 N (bs.map (opcode F)) := by
  have all : adds (bs.map (opcode F)) = 0 ∧ forced (bs.map (opcode F)) = 0 := by
    clear p
    induction bs with
    | nil => exact ⟨rfl,rfl⟩
    | cons t xs ih =>
      have v:=(PortCue.neutral (F:=F) t).2.2
      unfold adds forced at *
      simp only [List.map_cons,List.sum_cons,v.1,v.2,ih.1,ih.2,Nat.zero_add,and_self]
  refine ⟨Nat.le_of_eq all.1,?_,all.2⟩
  rw [FiveSchedule.footprint,PortCue.batchExact]
  exact FiveRoundsWork.charge p

theorem Patch.swept (h:Station sc u s w)
    (p:Sweeper.Plays N old (deck s (order s)) cur) :
    Patch 0 N ((PortCue.packets (PortCue.donorList N s (deck s (order s)))
      (deck s (order s))).map (opcode F)) :=
  Patch.batch (PortCue.groupedExact h p).2.2.1

theorem Patch.dispatch (p:Patch J (PortBill.physical n) es) (ok:J+reward d≤reward d'+3)
    (same:W.initial=V.initial) (ed:W.log.edits=V.log.edits++es)
    (queries:W.log.queries=V.log.queries) (outer:W.log.outer=V.log.outer)
    (inner:W.log.inner=V.log.inner) : Action n d d' V W := by
  refine ⟨⟨same.symm,⟨es,ed.symm⟩,?_,?_,?_⟩,?_,?_,?_,?_,?_,inner⟩
  · rw [queries];exact List.prefix_refl _
  · rw [outer];exact List.prefix_refl _
  · rw [inner];exact List.prefix_refl _
  · rw [queries];exact Nat.le_add_right _ _
  · rw [ed]
    simp only [FiveBill.touches,List.map_append,List.sum_append_nat]
    exact Nat.add_le_add_left p.graft _
  · rw [ed]
    simp only [adds,List.map_append,List.sum_append_nat]
    have a:=p.amount
    unfold adds at a
    omega
  · rw [ed]
    have a:=p.routine
    unfold forced at *
    simp only [List.map_append,List.sum_append_nat,a,Nat.add_zero]
  rw [outer];exact Nat.le_succ _


#print axioms Patch.dispatch
#print axioms Patch.swept
#print axioms Patch.retire
end PortChart.Exit.Chronicle
