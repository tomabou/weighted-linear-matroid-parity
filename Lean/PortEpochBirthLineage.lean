import BoardChronicleSoloBid
import PortEpochFreshRange
/-! Ordinary signed contractions are booked against the same chronological
forest. A historical label can be newly minted even if the physical
key has been in a retired group; the queue consumes exactly one pair. -/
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

open BoardCalendar BoardWalk

theorem Active.explicitJoin (p:Active u s w d label)
    (state:RoundState sc u s w routes storage)
    (hit : s.desk.meet=some (i,j)) (same : s.desk.ancestorAt i=s.desk.ancestorAt j)
    (fr : s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t b))
    (act:command s i j=.fuse) :
    ∃ d' label', Active u (s.fuseAt i j t b) (w.fuse s i j t b) d' label' ∧
      dust d'=dust d ∧ removals d'=removals d ∧ d'.start=d.start ∧
      issuances d'=issuances d+1 ∧ d'.out.length=d.out.length+1 ∧
      (w.fuse s i j t b).cs=Desk.spare w.cs::w.cs ∧
      Priced s w (w.fuse s i j t b) d d':=by
  have h:=state.mounted.st
  have keep : ∀k∈w.cs,label k∈d.out.flatMap Outside.create→
      Sealed (s.fuseAt i j t b) (w.fuse s i j t b) k :=
    fun _ m e=>(p.sealed _ m e).fuseAt h hit same fr
  let c:=s.desk.indexedFork i j
  have pay : s.desk.route s.mark c=.fuse:=act
  · have live:=h.armed.ready.live
    have f:=live.forkRead hit same
    obtain ⟨r,stem⟩:=h.plain.normal live f (live.found hit).2.2
    have add:=liveIssue p.hist.place h state.mounted.stock.cab state.even f stem fr pay
    have book : w.fuse s i j t b=w.folder s.desk c t b:=by
      change w.respond s.desk c t b (s.desk.route s.mark c)=_
      rw [pay];rfl
    rw [←book] at add
    have line:= Added.standalone (x:=assign (grand u) d) p.ready add.live
    have born:= ((Sealed.bornCase h hit same t b).resolve_left (by rw [add.keys];simp)).2
    have result:=Chronicle.join p.hist add line keep born
    obtain ⟨more,ret,eq⟩:=line.quantity
    refine ⟨_,_,result,eq,ret,line.start,more,?_,add.keys,?_⟩
    · simp [append,rise]
    unfold Priced
    rw [ite_eq_right (by rw [add.keys];simp)]
    intro i₀ j₀ meet
    have ids:=Option.some.inj (hit.symm.trans meet)
    cases Prod.mk.inj ids
    subst i₀ j₀
    simpa only [List.length_map] using line.rewardAdded

theorem activeDemand (p:Active u s w d label) :
    PortFreshPairs.demand d=issuances d:=by
  simp only [PortFreshPairs.demand,PortLedger.created,Record.localEvents,p.hist.external]
  change issuances d+0+0=issuances d
  omega

end PortChart.Exit.Chronicle

namespace PortChart.Exit.RoundState.Rotor
open Lean.Grind ParityCode ForestLine.Executable
open PortController (grand)
open PortFreshPairs (demand)
open PortLedger (Record)
open Chronicle
open PortEpoch.Later (emitted)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x:Sheet F P}
  {i j t d : Nat} {D:Record} {label:Nat→Nat}

theorem Ready.issueOne (a:Ready sc u x) (p:Active u x.line x.book D label)
    (hit:x.line.desk.meet=some (i,j))
    (same:x.line.desk.ancestorAt i=x.line.desk.ancestorAt j)
    (fr:x.line.desk.shelf.Fresh (x.line.desk.tag (x.line.desk.indexedFork i j) t d))
    (act:command x.line i j=.fuse) :
    ∃E tag, Debit a D (x.fuse i j t d) E .edit ∧
      Active u (x.fuse i j t d).line (x.fuse i j t d).book E tag ∧
      demand E=demand D+1 ∧ emitted E=emitted D+1 ∧
      (x.fuse i j t d).book.cs=Desk.spare x.book.cs::x.book.cs ∧
      reward E=reward D+2*((x.line.desk.indexedFork i j).keys x.line.desk.s.g.block).length+2:=by
  obtain ⟨E,tag,q,level,ret,start,more,len,cs,pay⟩:=p.explicitJoin a.state hit same fr act
  obtain ⟨after,basis,_⟩:=a.state.fuseAt hit same fr
  have raised:demand E=demand D+1:=by rw [activeDemand q,activeDemand p,more]
  have billed:=pay
  unfold Priced at billed
  rw [ite_eq_right (by rw [cs]; simp)] at billed
  refine ⟨E,tag,⟨.join hit same fr pay,⟨after,Defended.join a.state.mounted.st a.state.season hit same fr⟩,
    ⟨tag,q⟩,basis,a.state.joinDebit hit same fr q.ceiling level (by omega) (fun _=>more),
    Nat.le_of_eq level,ret,by dsimp [Bill.edit];omega,by dsimp [Bill.edit];omega⟩,
    q,raised,?_,cs,billed i j hit⟩
  unfold emitted
  rw [start,raised,Nat.add_assoc]

#print axioms Ready.issueOne
end PortChart.Exit.RoundState.Rotor
