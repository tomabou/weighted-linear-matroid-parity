import BoardChronicleTag
import PortChartRoundOrdinary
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

theorem Birth.ordinary (base:Station sc u s w) (cab:Cabinet s w) (even:u.m%2=0)
    (fork : Fork base.armed.ready.live.family x y c)
    (stem : s.desk.s.before c=some r) (fr:s.desk.shelf.Fresh (s.desk.tag c t b)) :
    Birth sc u s w c t b r := by
  refine ⟨Archive.Frame.live base,base.plain,even,stem,fr,fork.keys,?_,?_,
    fun _ m=>Gauge.Names.Mixed.gate base fork stem m,
    fun _ m=>Gauge.Names.Mixed.found base m,
    fun _=>Gauge.Signed.bornChild base cab fr stem,fun _=>Gauge.Signed.bornPlain base cab fr stem⟩
  · exact List.ne_nil_of_mem fork.root.2.1
  intro D d m
  obtain ⟨j,mj,p,_⟩:=Gauge.Signed.markTop base m
  exact ⟨_,mj,p⟩

theorem Birth.hot (base:Turnstile sc u s w) (cab:Cabinet s w) (even:u.m%2=0)
    (fork : Fork base.corner.family x y c)
    (stem : s.desk.s.before c=some r) (fr:s.desk.shelf.Fresh (s.desk.tag c t b)) :
    Birth sc u s w c t b r := by
  refine ⟨Archive.Frame.hot base,base.plain,even,stem,fr,fork.keys,?_,?_,
    fun _ m=>Gauge.Names.LatchCore.gate base fork stem m,
    fun _ m=>Gauge.Names.LatchCore.found base m,
    fun _=>Gauge.Latch.bornChild base cab fr stem,fun _=>Gauge.Latch.bornPlain base cab fr stem⟩
  · exact List.ne_nil_of_mem fork.root.2.1
  intro D d m
  obtain ⟨j,mj,p,_⟩:=Gauge.Latch.markTop base m
  exact ⟨_,mj,p⟩

open PortLedger (Record)
def carried (u : Input F P) (w : Books P) :=
  ∃f label, Placement u w f label ∧ Forest (grand u) f
theorem cold (e:w.cs=[]) : carried u w := ⟨_,_,start e⟩

theorem liveIssue (p:Placement u w f label) (base:Station sc u s w) (cab:Cabinet s w) (even:u.m%2=0)
    (fork : Fork base.armed.ready.live.family x y c)
    (stem : s.desk.s.before c=some r) (fr:s.desk.shelf.Fresh (s.desk.tag c t b))
    (paid : s.desk.route s.mark c=.fuse) :
    Insert u w (New) label (K) ((Span).map (token s w label)) :=
  (Birth.ordinary base cab even fork stem fr).enter p (fun _ m=>ordinaryUnary fork paid m)


#print axioms Birth.ordinary
#print axioms Birth.hot
#print axioms liveIssue
end PortChart.Exit.Chronicle
