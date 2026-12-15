import BoardChronicleLineage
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

open PortLedger (cutDrop fillDrop fillValid)
open Station (forgetKey)
abbrev due (d:Record) : Record := {d with out:=d.out++[pause]}
abbrev debit (d:Record) (x:Nat) : Record := fillDrop (due d) d.out x
def issuances (d:Record) := (d.out.flatMap Outside.create).length
def removals (d:Record) := (d.out.flatMap Outside.drops).length

theorem appendGap (xs : Calls) (good : ∀ o∈xs, active o) (o:PortLedger.Outside) :
    Chain (PortLedger.Gap Outside.create Outside.after) (xs++[o]) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    obtain a|b:=good x List.mem_cons_self
    · cases xs with
      | nil => exact ⟨.inl a,trivial⟩
      | cons y ys => exact ⟨.inl a,ih (fun i m=>good i (List.mem_cons_of_mem _ m))⟩
    cases xs with
    | nil => exact ⟨.inr (.inr b),trivial⟩
    | cons y ys => exact ⟨.inr (.inr b),ih (fun i m=>good i (List.mem_cons_of_mem _ m))⟩

theorem pending (v:Valid g d) (e:invoice d) : Valid g (due d) := by
  have rw (f:PortLedger.Outside→List Nat) (eq:f pause=[]) :
      (due d).out.flatMap f=d.out.flatMap f := by simp [eq]
  have born:=(rw Outside.create rfl)
  have pool:(due d).pool=d.pool:=by unfold Record.pool;rw [born]
  refine ⟨v.initial,v.final,v.lines,?_,?_,?_,?_,?_,appendGap d.out e pause,
    v.parents,v.localProgress,v.firstUnits,v.consumed,v.unary⟩
  · rw [born];exact v.survives
  · rw [rw Outside.drops rfl];exact v.old
  · rw [pool,rw Outside.sons rfl];exact v.once
  · rw [pool,rw Outside.discovered rfl];exact v.discovered
  rw [pool,rw Outside.promoted rfl];exact v.promoted

theorem pendingOut (d:Record) (p:PortLedger.Outside→List Nat) (empty:p pause=[]) :
    (due d).out.flatMap p=d.out.flatMap p := by simp [empty]

theorem transfer (p:PortLedger.Outside→List Nat) (empty:p (cutDrop x)=[]) :
    (debit d x).out.flatMap p=d.out.flatMap p := by simp [debit,fillDrop,empty]

theorem retired : (debit d x).out.flatMap Outside.drops=d.out.flatMap Outside.drops++[x] := by
  simp [debit,fillDrop,cutDrop]

theorem charges : removals (debit d x)=removals d+1 ∧ issuances (debit d x)=issuances d := by
  unfold removals issuances
  rw [retired,transfer Outside.create rfl,List.length_append,List.length_singleton]
  exact ⟨rfl,rfl⟩

theorem invoice.debitReady (e:invoice d) : invoice (debit d x) := by
  intro o m
  rcases List.mem_append.mp m with u|n
  · exact e _ u
  rw [List.mem_singleton.mp n]
  exact .inr (by simp [Outside.after,cutDrop])

namespace Lineage
variable (a₀:Lineage u w d label)
include a₀

theorem discharge (even:u.m%2=0) (nd:w.cs.Nodup) (ok:invoice d) (m:Top w k)
    (born:label k∉d.out.flatMap Outside.create) :
    Lineage u (forgetKey w k) (debit d (label k)) label := by
  have live:label k∈cuts d.last:=(a₀.place.reach _).mpr ⟨k,m.1,rfl⟩
  have old:label k∈cuts d.start:=(a₀.origin _ live).resolve_right born
  have n:label k∉(due d).out.flatMap Outside.create:=by rw [pendingOut _ _ rfl];exact born
  have m₀:label k∉(due d).out.flatMap Outside.drops:=by
    rw [pendingOut _ _ rfl];exact a₀.surviving _ live
  have j:label k∉(due d).inside.map PortLedger.Local.parent:=by simp [a₀.external]
  have cost:=fillValid (pending a₀.valid ok) (prior:=d.out) rfl
    (a₀.place.free even m) old m₀ n j
  have eq:(debit d (label k)).out.flatMap Outside.create=d.out.flatMap Outside.create:=
    transfer _ rfl
  refine ⟨a₀.place.drop nd m,cost,a₀.ordinary,a₀.external,?_,?_,?_⟩
  · intro i hi
    rw [eq]
    rw [show (debit d (label k)).last=FamilyDrop d.last (label k) from rfl,
      PortLedger.dropCuts] at hi
    exact a₀.origin i (List.mem_filter.mp hi).1
  · intro i hi
    rw [show (debit d (label k)).last=FamilyDrop d.last (label k) from rfl,
      PortLedger.dropCuts,List.mem_filter] at hi
    rw [retired]
    intro r
    rcases List.mem_append.mp r with z|z
    · exact a₀.surviving i hi.1 z
    exact (show i≠label k by simpa using hi.2) (List.mem_singleton.mp z)
  intro i hi
  rw [eq]
  rw [transfer Outside.sons rfl] at hi
  obtain ⟨p,q,r⟩:=a₀.spent i hi
  exact ⟨p,q,dirDrop.mpr ⟨fun e=>born (e ▸ q),r⟩⟩
end Lineage

#print axioms Lineage.discharge
#print axioms charges
end PortChart.Exit.Chronicle
