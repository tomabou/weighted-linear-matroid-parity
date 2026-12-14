import BoardChronicleSeed
import BoardEpochAppend
import PortEpochFresh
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



/-- Potential for historical slot removals, consumed independently of how many
    price probes occurred. It charges exactly the child span at a real birth,
    including a hot re-attachment in the same dispatch as a deletion. -/
def reward (d:Record) := 2*(d.out.flatMap Outside.sons).length + 2*issuances d + removals d

theorem Active.rewardBound (p:Active u s w d label) : reward d ≤ 12*grand u := by
  have a:=Nat.le_trans p.hist.paid (maximum p.hist.valid.final)
  have b:=p.ceiling
  have c:=p.removalCeiling
  unfold reward
  omega

theorem Added.rewardAdded (a:Added d new x L) :
    reward new=reward d+2*L.length+2 := by
  have e:=a.quantity
  unfold reward
  rw [a.branches,List.length_append,e.1,e.2.1]
  omega

theorem rewardDrop (d:Record) (x:Nat) :
    reward (debit d x)=reward d+1 := by
  have e:=charges (d:=d) (x:=x)
  unfold reward
  rw [transfer Outside.sons rfl,e.1,e.2]
  omega

/-- Decoupled receipt. Neither the event count nor the number of blanket
    zero scans has to be equated to the number of clock pulses. -/
structure Cash (u:Input F P) (d:Record) (rank:Nat) (V:PortPrefix.Book F P) : Prop where
  queries : V.log.queries.length + rank * (42*PortBill.physical u.n) ≤ 42*(PortBill.physical u.n)^2
  batches : FiveBill.touches V.log.edits + rank * PortBill.physical u.n ≤ (PortBill.physical u.n)^2
  inserts : adds V.log.edits + 3*rank ≤ 96*grand u + reward d
  clear : forced V.log.edits=0
  calls : V.log.outer.length+rank ≤ PortBill.physical u.n
  internal : V.log.inner=[]

structure Journal (sc:Scalars P) (u:Input F P) (V:PortPrefix.Book F P)
    (pts:List (Sample F P)) : Prop where
  exactOut : V.log.outer = tasks pts
  within : Sample.Within (PortBill.physical u.n) pts
  chain : Chain (Sample.NextWeak sc) pts

theorem Cash.bound (p:Cash u d rank V) (e:Active u s w d label) :
    adds V.log.edits ≤ 111*lines u.m u.n+4 := by
  have a:=p.inserts
  have b:=e.rewardBound
  rw [PortEpoch.dimension] at a b
  omega

theorem Cash.counts (p:Cash u d rank V) (e:Active u s w d label)
    (j:Journal sc u V pts) (legal:u.Legal) : PortTrace.Counts (PortBill.physical u.n) V.log := by
  have a:=p.bound e
  obtain ⟨pos,room⟩:=PortBill.dimensions legal.1 legal.2.1
  refine ⟨Nat.le_trans (Nat.le_add_right _ _) p.queries,
    Nat.le_trans (Nat.le_add_right _ _) p.batches,by omega,by rw [p.clear];decide,?_,?_,?_⟩
  · rw [p.internal,List.length_nil,Nat.add_zero]
    exact Nat.le_trans (Nat.le_add_right _ _) p.calls
  · rw [j.exactOut]
    exact (Sample.weakTrack j.within j.chain).2.1
  · rw [p.internal]
    exact ⟨[],rfl,fun _ m=>False.elim (List.not_mem_nil m),List.Pairwise.nil⟩

theorem Cash.account (p:Cash u d rank V) (e:Active u s w d label)
    (j:Journal sc u V pts) (legal:u.Legal)
    (stored : ∃ t, FiveStoreBudget.run (FiveBound.width u.n) (FiveStore.initial V.initial)
      V.log.edits = some (t,V.resets)) : Account u.n V := ⟨p.counts e j legal,stored⟩

theorem Cash.begin (legal:u.Legal) (r:rank≤32*grand u) (M:FiveStore.Mat F) (d:Record) :
    Cash u d rank (blank (P:=P) M) := by
  obtain ⟨_,room⟩:=PortBill.dimensions legal.1 legal.2.1
  rw [←PortEpoch.dimension] at room
  have low:=Nat.le_trans r room
  refine ⟨?_,?_,?_,rfl,?_,rfl⟩
  · change 0+rank*(42*PortBill.physical u.n)≤_
    rw [Nat.zero_add,Nat.pow_two,Nat.mul_comm rank,←Nat.mul_assoc 42]
    exact Nat.mul_le_mul_left _ low
  · change 0+rank*PortBill.physical u.n≤_
    rw [Nat.zero_add,Nat.pow_two]
    exact Nat.mul_le_mul_right _ low
  · change 0+3*rank≤_
    omega
  change 0+rank≤_
  omega

theorem Journal.begin (M:FiveStore.Mat F) : Journal sc u (blank (P:=P) M) [] :=
  ⟨rfl,fun _ m=>False.elim (List.not_mem_nil m),True.intro⟩

#print axioms Cash.begin
#print axioms Cash.account
#print axioms Active.rewardBound
end PortChart.Exit.Chronicle
