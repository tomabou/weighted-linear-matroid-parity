import BoardChronicleStatic
import BoardChronicleSpent
import PortChartRoundSealed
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

/-- The reservation proof uses stable unit identifiers. `label` is
    indexed by current physical keys only; it need not be identity and
    may map a recycled key to a completely different fresh identifier. -/
structure Lineage (u:Input F P) (w:Books P) (d:Record) (label:Nat→Nat) : Prop where
  place : Placement u w d.last label
  valid : Valid (grand u) d
  ordinary : d.original=List.range (grand u)
  external : d.inside=[]
  origin : ∀i∈cuts d.last, i∈cuts d.start ∨ i∈d.out.flatMap Outside.create
  surviving : ∀i∈cuts d.last, i∉d.out.flatMap Outside.drops
  spent : ∀i∈d.out.flatMap Outside.sons,∃a∈d.out.flatMap Outside.create, Dir d.last a i

def dust (d:Record) := (below d.last).length - (d.out.flatMap Outside.sons).length

def invoice (d:Record) := ∀o∈d.out, active o

structure Active (u:Input F P) (s:Frontline F P) (w:Books P) (d:Record) (label:Nat→Nat) : Prop where
  hist : Lineage u w d label
  sealed : ∀k∈w.cs,label k∈d.out.flatMap Outside.create → Sealed s w k
  ready : invoice d

def reset (g:Nat) (f:Family) : Record := ⟨f,f,[],[],List.range g,[]⟩

theorem launch (p:Placement u w f label) (v:Forest (grand u) f) :
    Active u s w (reset (grand u) f) label := by
  have cost:Valid (grand u) (reset (grand u) f) := by
    refine ⟨v,v,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals simp [reset,PortLedger.UniqueIn,PortLedger.Record.localEvents,PortLedger.history,Chain]
  exact ⟨⟨p,cost,rfl,rfl,fun _ m=>.inl m,fun _ _=>List.not_mem_nil,
    fun _ m=>False.elim (List.not_mem_nil m)⟩,fun _ _ m=>False.elim (List.not_mem_nil m),
    fun _ m=>False.elim (List.not_mem_nil m)⟩

namespace Lineage
variable (a₀:Lineage u w d label)
include a₀

theorem paid : (d.out.flatMap Outside.sons).length≤(below d.last).length := by
  refine PortLedger.placed ⟨a₀.valid.once.1,?_⟩
  intro i m
  obtain ⟨a,_,r⟩:=a₀.spent i m
  exact hasParent.mpr ⟨a,r⟩

theorem bound : dust d ≤ 3*grand u := Nat.le_trans (Nat.sub_le _ _) (maximum a₀.valid.final)

theorem recorded (mi:i∈cuts d.last) : i∈d.pool := by
  rcases a₀.origin _ mi with old|newer
  · exact List.mem_append_left _ (List.mem_append_right _ old)
  exact List.mem_append_right _ newer

theorem reserve : nodes d.last ⊆ d.pool := by
  intro i m
  rcases member.mp m with line|cut
  · exact List.mem_append_left _ (List.mem_append_left _
      ((a₀.place.base.trans a₀.ordinary.symm) ▸ line))
  exact a₀.recorded cut

theorem keep (cs:v.cs=w.cs) (eq:∀j∈v.cs,v.sets j=w.sets j) :
    Lineage u v d label :=
  ⟨a₀.place.rebind (Chronicle.fixed cs eq),a₀.valid,a₀.ordinary,a₀.external,a₀.origin,a₀.surviving,a₀.spent⟩
end Lineage

#print axioms launch
#print axioms Lineage.bound
end PortChart.Exit.Chronicle
