import PortAwakeCutoffOwner
namespace PortChart.Cutoff
open PortWorld
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortRecordBank (Trees)
open PortScanArena (Arena Protected mark)
open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}
open PortRoster (Roster)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending)
open BoardCalendar (Log)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
open PortRole (Words)
open PortRefresh (Plan Prices)
open PortScanTariff (packet)
open PortLaunch.Records (ptr)
open ParityGuard (Closed)
variable {u : Input F P} {R : Nat} {r : Roster} {a : Desk F P} {d : Bid}
  {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E xs : List Nat} {f : Frontline F P}
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}


open PortStrips (Parked Preserved Shadow)
open PortChart.Exit.Sweeper (Realized)
open PortGauge.Trim.Yard.Files.Repair (Ready)
open PortChart.Exit.RoundState.Rotor (Sheet)
open ParityPrice (Lex)
variable {num past : Nat→Nat} {ms : Nat→Option Nat} {cap : Option (Lex P)}
  {X : Sheet F P} {i n : Nat}
open PortRefresh (task)
open PortOwnerView (AwakeView)
open PortLaneProofBill (orient)
variable {b : Desk F P} {ds : Nat→Option Nat}

variable {panel : Desk F P}

theorem prepareAwakeView (D : Job F P)
    (a : PortChart.Exit.RoundState.Rotor.Ready D.sc D.u X)
    (old : Realized X.line s)
    (p : PortGauge.Trim.Yard.Files.Repair.Ready t D.u R x s r X.book panel ds num past)
    (view : AwakeView X.line.desk panel X.line.mark ds)
    (wide : 128≤header t) (few : X.line.desk.shelf.axes.length≤4*(8*D.u.n))
    (capLoad : Preloaded x cap) :
    ∃ y, ∃ trees : Trees, ∃ prior : Request t PortChart.skip D (setI y 2 R),
      Runs D.sc D.u (prepareCmd t) x y (28+(300*PortBill.physical D.u.n*packet t D.u.n+
        1000*PortBill.physical D.u.n)) ∧ Padded prior y trees ∧ prior.desk=panel ∧
      prior.s=s ∧ PortCold.Sealed y ∧ Preloaded y cap ∧ Shield t D.u R x y := by
  have geo:=p.plan.geo wide
  obtain ⟨b,c,o,idx,field,val,res⟩ := PortLanePrefixSeal.run (u:=D.u) (sc:=D.sc) (x:=x)
  have guarded : Shield t D.u R x b := Shield.ofLink
    (Link.make wide (fun i hi=>idx i (by omega)) val field res)
    geo.2.2.2 (fun i _ _=>congrFun val i)
    (fun i h=>⟨idx i (by have := h.left D.positive;omega),congrFun val i⟩)
  have pw:=guarded.plan wide p.plan
  obtain ⟨e,trees,h,m,filled⟩:=pw.run wide none D.sc
  have stage:=Shield.redraw pw wide m D.positive
  have sp:=stage.plan wide pw
  obtain ⟨y,l,pad,raw⟩:=PortRefresh.seedRun D.sc sp filled wide (by rw [view.shelf];exact few)
  have whole:=guarded.trans (stage.trans (Shield.seed sp wide pad D.positive))
  have endFile:=whole.ready wide p
  have plan:=endFile.plan
  have zero : 0∈X.line.desk.shelf.axes := by
    have hh:=a.state.present
    have part:=hh.base.armed.ready.table.part
    rw [PortChart.Exit.graph,PortController.fullLabels D.u hh.even] at part
    apply Desk.realAxis (a:=X.line.desk)
    apply part.subset
    rw [List.mem_range]
    have := p.plan.space.legal
    unfold PortController.span
    omega
  have same : panel.shelf.axes.length≤4*(8*D.u.n) := by rw [view.shelf];exact few
  let prior : Request t PortChart.skip D (setI y 2 R) :=
    ⟨panel,s,by rw [view.shelf];exact old.1,plan.perm,plan.clear,plan.bound,same,plan.boundLanes raw.toFilled,
      by rw [view.shelf];exact zero,plan.geo wide⟩
  have gate : Padded prior y trees := Padded.ofRaw plan.arena ⟨plan.space,endFile.live⟩ raw
  exact ⟨y,trees,prior,c.seq (h.seq l),gate,rfl,rfl,paintKept pw wide m pad o,
    whole.kept geo.2.2.2 capLoad,whole⟩

theorem seekAwakeView (D : Job F P)
    (a : PortChart.Exit.RoundState.Rotor.Ready D.sc D.u X)
    (old : Realized X.line s)
    (p : PortGauge.Trim.Yard.Files.Repair.Ready t D.u R x s r X.book panel ds num past)
    (view : AwakeView X.line.desk panel X.line.mark ds)
    (wide : 128≤header t) (few : X.line.desk.shelf.axes.length≤4*(8*D.u.n))
    (capLoad : Preloaded x cap) :
    ∃ z, Runs D.sc D.u (seek t cap.isSome) x z (seekFee t D.u.n X.line.desk cap) ∧
      Decoded X.line.desk D.u.n cap z ∧ Shield t D.u R x z ∧
      PortGauge.Trim.Yard.Files.Repair.Ready t D.u R z s r X.book panel ds num past := by
  obtain ⟨y,trees,b,l,formed,desk,_,marks,loaded,safe⟩ := prepareAwakeView D a old p view wide few capLoad
  obtain ⟨z,e,got,k,v,g⟩ := fireRun formed wide marks loaded
  have whole := safe.trans (Shield.ofLink k (p.plan.geo wide).2.2.2 v g)
  have paid := (l.seq e).mono (seekCost b cap)
  rw [desk] at paid got
  have scan := runEqAwake view p.plan cap
  have fee : seekFee t D.u.n panel cap=seekFee t D.u.n X.line.desk cap := by
    unfold seekFee FiveScan.reads
    rw [scan]
  rw [fee] at paid
  refine ⟨z,paid,⟨fun d q=>got.date d (by rw [scan];exact q),?_⟩,whole,whole.ready wide p⟩
  intro e q
  have seen := got.hit e (by rw [scan];exact q)
  have same:=observedAwake view D.u.n none e
  exact ⟨seen.labels.trans same.1,seen.value.trans same.2.1,seen.amount.trans same.2.2⟩
  
theorem widthSmallAwake (a : PortChart.Exit.RoundState.Rotor.Ready sc u X)
    (tracked : PortChart.Exit.RoundState.Rotor.Tracked u X z₀)
    (legal : u.Legal) : X.line.desk.shelf.axes.length≤4*(8*u.n) := by
  obtain ⟨_,active⟩:=tracked
  have h := (PortChart.Exit.RoundState.bounded a.state active).2
  unfold Frontline.width at h
  have k:=PortController.totalColumns u a.state.even
  have m:=legal.2.1
  unfold PortController.span at k
  omega


#print axioms prepareAwakeView
#print axioms seekAwakeView
#print axioms widthSmallAwake

end PortChart.Cutoff
