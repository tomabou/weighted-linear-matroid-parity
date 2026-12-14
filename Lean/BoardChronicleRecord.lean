import BoardChronicleEra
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

def assign (g:Nat) (d:Record) := g+Desk.spare d.pool

def rise (d:Record) (x:Nat) (L:List Nat) (R:Calls) (o:PortLedger.Outside) : Record :=
  {d with last:=graft d.last x L,out:=R++[{o with event:=(make x L).event}]}

def append (d:Record) (x:Nat) (L:List Nat) : Record := rise d x L d.out pause
def recaulk (d:Record) (k x:Nat) (L:List Nat) : Record :=
  rise (debit d k) x L d.out (PortLedger.cutDrop k)

structure Added (d new:Record) (x:Nat) (L:List Nat) : Prop where
  orig : new.original=d.original
  start : new.start=d.start
  packed : new.last=graft d.last x L
  localPart : new.inside=d.inside
  spare : new.supply=d.supply
  roots : new.out.flatMap Outside.create=d.out.flatMap Outside.create++[x]
  branches : new.out.flatMap Outside.sons=d.out.flatMap Outside.sons++L
  ends : new.out.flatMap Outside.drops=d.out.flatMap Outside.drops
  moves : new.out.flatMap Outside.discovered=d.out.flatMap Outside.discovered
  links : new.out.flatMap Outside.promoted=d.out.flatMap Outside.promoted
  ready : invoice new

namespace Added
theorem standalone (e:invoice d) (m:L≠[]) :
    Added d (append d x L) x L := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_,?_⟩
  · change PortPulse.roots (d.out++[make x L])=_ 
    rw [PortPulse.roots_snoc,PortPulse.children_born _ m];rfl
  · change PortPulse.sons (d.out++[make x L])=_
    rw [PortPulse.sons_snoc,PortPulse.children_make];rfl
  · simp [append,rise,pause]
  · simp [append,rise,pause]
  · simp [append,rise,pause]
  intro o mo
  rcases List.mem_append.mp mo with old|last
  · exact e _ old
  rw [List.mem_singleton.mp last]
  exact .inl (by change (make x L).create≠[];rw [PortPulse.children_born _ m];simp)

theorem combined (e:invoice d) (m:L≠[]) :
    Added (debit d k) (recaulk d k x L) x L := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_,?_⟩
  · rw [transfer Outside.create rfl]
    simp only [recaulk,rise,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact congrArg (d.out.flatMap Outside.create++·) (PortPulse.children_born x m)
  · rw [transfer Outside.sons rfl]
    simp only [recaulk,rise,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact congrArg (d.out.flatMap Outside.sons++·) (PortPulse.children_make x L)
  · simp [recaulk,rise,debit,PortLedger.fillDrop]
  · simp [recaulk,rise,debit,PortLedger.fillDrop]
  · simp [recaulk,rise,debit,PortLedger.fillDrop]
  intro o mo
  rcases List.mem_append.mp mo with old|last
  · exact e _ old
  rw [List.mem_singleton.mp last]
  exact .inl (by change (make x L).create≠[];rw [PortPulse.children_born _ m];simp)

variable (a₀:Added d new x L)
include a₀
theorem pool : new.pool=d.pool++[x] := by
  unfold Record.pool
  simp only [a₀.orig,a₀.start,a₀.roots,List.append_assoc]

theorem quantity : issuances new=issuances d+1 ∧ removals new=removals d ∧ dust new=dust d := by
  unfold issuances removals dust
  rw [a₀.roots,a₀.ends,a₀.branches,a₀.packed,(incidence d.last x L).length_eq,
    List.length_append,List.length_append,List.length_append,List.length_singleton]
  omega

theorem linked : Chain (PortLedger.Gap Outside.create Outside.after) new.out := by
  have p:=appendGap new.out a₀.ready pause
  have q (xs:Calls) (e:Chain (PortLedger.Gap Outside.create Outside.after) (xs++[pause])) :
      Chain (PortLedger.Gap Outside.create Outside.after) xs:=by
    induction xs with
    | nil => trivial
    | cons x xs ih =>
      cases xs with
      | nil => trivial
      | cons y ys => exact ⟨e.1,ih e.2⟩
  exact q _ p
end Added

#print axioms Added.combined
#print axioms Added.quantity
end PortChart.Exit.Chronicle
