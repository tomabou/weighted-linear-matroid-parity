import BoardChroniclePulse
import PortEpochJournaled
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
/-- Query room for actual matching reads, in addition to the ordinary 42N
per event. Unused child room is never recycled on the basis of current
physical key equality. -/
def Reserve (u:Input F P) (d:Record) (rank:Nat) (V:PortPrefix.Book F P) :=
  V.log.queries.length+(42*rank+10*dust d)*PortBill.physical u.n ≤
    42*(PortBill.physical u.n)^2

theorem Reserve.room (legal:u.Legal) (r:rank≤30*grand u+2)
    (prior:dust d≤3*grand u) :
    42*rank+10*dust d≤42*PortBill.physical u.n := by
  obtain ⟨_,bound⟩:=PortBill.dimensions legal.1 legal.2.1
  rw [←PortEpoch.dimension] at bound
  have lo:64≤PortBill.physical u.n:=by
    have:=Nat.lt_of_lt_of_le legal.1 legal.2.1
    unfold PortBill.physical
    omega
  by_cases h:grand u≤1 <;> omega

theorem Reserve.begin (legal:u.Legal) (r:rank≤30*grand u+2) (e:Active u s w d label)
    (M:FiveStore.Mat F) : Reserve u d rank (blank (P:=P) M) := by
  change 0+ _ ≤ _
  rw [Nat.zero_add,Nat.pow_two,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Reserve.room legal r e.hist.bound)

theorem Reserve.queries (p:Reserve u d rank V) :
    V.log.queries.length+rank*(42*PortBill.physical u.n)≤42*(PortBill.physical u.n)^2 := by
  rw [Nat.mul_left_comm rank,←Nat.mul_assoc]
  unfold Reserve at p
  rw [Nat.add_mul] at p
  omega

theorem Reserve.funded (p:Reserve u d rank V) (r:rem<rank)
    (drop:dust d'+k≤dust d)
    (cost:W.log.queries.length ≤ V.log.queries.length+42*PortBill.physical u.n+
       10*k*PortBill.physical u.n) :
    Reserve u d' rem W := by
  have bill : 42*rem+10*dust d'+42+10*k≤42*rank+10*dust d:=by omega
  have m:=Nat.mul_le_mul_right (PortBill.physical u.n) bill
  rw [Nat.add_mul,Nat.add_mul (42*rem+10*dust d')] at m
  unfold Reserve at p ⊢
  omega

theorem Reserve.advance (p:Reserve u d rank V) (r:rem<rank) (drop:dust d'≤dust d)
    (cost:W.log.queries.length ≤ V.log.queries.length+42*PortBill.physical u.n) :
    Reserve u d' rem W :=
  p.funded r (k:=0) drop (by simpa using cost)

theorem Reserve.step (p:Reserve u d rank V) (r:rem<rank) (drop:dust d'≤dust d)
    (a:Action u.n d d' V W) : Reserve u d' rem W :=
  p.advance r drop a.queries

open PortOuterDebit (put)
theorem Reserve.record (p:Reserve u d rank V) (clock:Sample F P) :
    Reserve u d rank (put V clock.shot) := p

#print axioms Reserve.room
#print axioms Reserve.begin
#print axioms Reserve.queries
#print axioms Reserve.funded
#print axioms Reserve.advance
#print axioms Reserve.step
#print axioms Reserve.record
end PortChart.Exit.Chronicle
namespace PortEpoch.Later
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical Word
open PortChart.Exit
open PortBill (physical)
open ForestLine.Executable (Desk)
open TensorBlocks (Table)
open PortRoster (Roster)
open PortPivot (Bid)
open PortPrefix (Book)
open FiveStore (Store)
open PortChart.Exit.RoundState.Rotor (Sheet Ready)
open PortChart.Exit.SignedSweep (populateVia populatedVia Flags)
open PortChart.Exit.Sweeper (Realized)
open PortOwnerView (View)
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {V : Book F P} {t : Table} {x : Ctrl F P}


open PortChart.Exit.Chronicle (Cash Tail Journal)
open BoardCalendar (Sample Log)
structure Booked (g : Live t sc u V x) (D : PortLedger.Record)
    (label : Nat→Nat) (pts : List (Sample F P)) (l : Log F P) : Prop
    extends Journaled g D label pts l where
  reserve : Chronicle.Reserve u D (g.X.valRank u D) V

end PortEpoch.Later
