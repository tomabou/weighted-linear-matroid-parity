import BoardChroniclePatch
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

variable {m:Store F}


open Sweeper.Evict (arity)
variable {cost₀ cost₁ pivot : Nat}
abbrev joinedBook (u:Input F P) (V:PortPrefix.Book F P)
    (m:Store F) (l:Log F P) (s:Frontline F P) (i j k pivot cost₀ cost₁:Nat) :=
  sweptBook u (s.fuseAt i j (2*k) (2*k+1))
    (PortPulseRetire.retired (PortClip.append V (action m l s i j k pivot) cost₀) (PortClip.released u s i j) cost₁)

local notation "after" => s.fuseAt i j (2*k) (2*k+1)
local notation "book" => w.fuse s i j (2*k) (2*k+1)
local notation "summed" => joinedBook u V old l₀ s i j k pivot cost₀ cost₁

theorem normalDebit (fee:Priced s w (book) d d') (hit:s.desk.meet=some (i,j))
    (paid:(book).cs≠w.cs) :
    1+2*(PortClip.released u s i j).length+reward d≤reward d'+3 := by
  have bound:=arity s.mark ((s.desk.indexedFork i j).keys s.desk.s.g.block) (PortBill.physical u.n)
  unfold Priced at fee
  rw [ite_eq_right paid] at fee
  have e:=fee _ _ hit
  unfold PortClip.released
  omega

theorem normalAction (fee:Priced s w (book) d d') (hit:s.desk.meet=some (i,j))
    (paid:(book).cs≠w.cs)
    (h:Station sc u (after) (book))
    (p:Sweeper.Plays (PortBill.physical u.n) cur (deck (after) (order (after))) m) :
    Action u.n d d' V (summed) ∧ size V<size (summed) ∧ (summed).log.outer=V.log.outer := by
  let a:=action old l₀ s i j k pivot
  let bs:=PortCue.packets
    (PortCue.donorList (PortBill.physical u.n) (after) (deck (after) (order (after))))
    (deck (after) (order (after)))
  have block:=((Patch.born old l₀ s i j k pivot).concat
    (Patch.retire (F:=F) (PortClip.released u s i j))).concat (Patch.swept h p)
  rw [Nat.add_zero,Nat.zero_add] at block
  have pay:=normalDebit (u:=u) fee hit paid
  refine ⟨block.dispatch pay rfl ?_ rfl rfl rfl,?_,rfl⟩
  · change ((V.log.edits++[a])++ops F (PortClip.released u s i j))++bs.map (opcode F)=_
    simp only [List.append_assoc];rfl
  let V₁:=PortClip.append V a cost₀
  let V₂:=PortPulseRetire.retired V₁ (PortClip.released u s i j) cost₁
  have r:size V<size V₁:=(PortClip.grows V a cost₀).2
  have t:size V₂=size V₁+2*(PortClip.released u s i j).length:=
    (PortPulseRetire.growth V₁ _ cost₁).2
  have y:size (summed)=size V₂+bs.length:=(PortCue.grows V₂ bs).2
  omega

theorem Cash.normal (prior:Cash u d rank V) (jrn:Journal sc u V pts) (decrease:rem<rank)
    (fee:Priced s w (book) d d') (hit:s.desk.meet=some (i,j))
    (paid:(book).cs≠w.cs) (post:Active u (after) (book) d' label)
    (h:Station sc u (after) (book))
    (p:Sweeper.Plays (PortBill.physical u.n) cur (deck (after) (order (after))) m)
    (legal:u.Legal) (stored:∃t,FiveStoreBudget.run (FiveBound.width u.n)
      (FiveStore.initial (summed).initial) (summed).log.edits=some (t,(summed).resets)) :
    Cash u d' rem (summed) ∧ Journal sc u (summed) pts ∧ Account u.n (summed) ∧
    Extends V (summed) ∧ size V<size (summed) ∧ adds (summed).log.edits≤111*lines u.m u.n+4 := by
  have a : Action u.n d d' V (summed) ∧ size V<size (summed) ∧ (summed).log.outer=V.log.outer :=
    normalAction fee hit paid h p
  have j' := jrn.still a.2.2
  obtain ⟨cash,acc,ext,room⟩:=prior.step decrease a.1 post j' legal stored
  exact ⟨cash,j',acc,ext,a.2.1,room⟩

#print axioms normalAction
#print axioms Cash.normal
end PortChart.Exit.Chronicle
