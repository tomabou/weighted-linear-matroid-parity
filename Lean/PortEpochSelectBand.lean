import PortEpochSelectGuarded
import PortOwnerIdentity
import BoardChronicleScreenPass
/-! Two remaining in-phase bodies. The dispatch expense and its
actual trace are arguments, not fresh independent event receipts. -/

namespace PortEpoch.Later.Selection
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf)
open PortLaunch.Records (ptr)
open PortRole (bank Words)
open PeelArray (Block)
open PortScanTariff (packet)
open PortZero
open PortStrips
open PortRefresh (Plan Prices Filled)
open PortOwnerView (AwakeView)
open PortPrefix (Book)
open PortRoster (Roster)
open FiveStore (Store eval)
open FiveBound (width)
open ParityGuard (Role covered)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z v : Ctrl F P} {t : Table}
  {i j k n A B T R p X Y d₀ : Nat} {xs ys zs : List Nat} {a d : Desk F P}
  {V : Book F P} {s : Store F} {r : Roster} {ms ds : Nat→Option Nat}


open PortScanArena (Arena Protected mark)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (priceAt rootCell)
open PortChart.Exit (Books)
open PortArm.Donor (Tagged)
open PortRefresh (queue heap)
open PortDeadlineMerge (key)
variable {num past : Nat→Nat} {w : Books P}

open PortController (step program join)
open PortSplitPC (chunk)
variable {full start p₀ : Program} {quiet pi pp cross lag : Nat} {c : Cmd} {d₁:Check}
open PortOwnerView (Cached Fence)
open PortLedger (Record)
open BoardCalendar (Sample Log)
variable {E:Record} {label:Nat→Nat} {pts:List (Sample F P)} {l:Log F P}
  {g:Awake t sc u V x} {W:Book F P}
open RollKernel (Recipe)
open PortTracked (body)
variable {K fuel deg extra reject ret final : Nat} {price:Cmd} {mid gap tail site piStart crossStart:Program}
  {a₀:Recipe .rect (2*K) (4*K+1)}
open PortChart.Exit.Chronicle (command)


open PortOwnerView (Paired)
structure Band (g:Awake t sc u V x) (E:Record) (label:Nat→Nat) (pts:List (Sample F P))
    (l:Log F P) (xs:List Nat) : Prop extends Secure g E label pts l xs where
  pairing : Paired g.X.book

theorem Frame.band (m:Frame t u g.R x y) (wide:128≤header t) (legal:u.Legal)
    (h:Band g E label pts l xs) : Band (resume g wide m) E label pts l xs :=
  ⟨m.secure wide legal h.toSecure,h.pairing⟩

theorem pairFolder (old:Paired w) (a:Desk F P) (c:ForestLine.Executable.Cutout) (k:Nat) :
    Paired (w.folder a c (2*k) (2*k+1)):=by
  unfold Books.folder
  split
  · exact old
  intro i hi
  change i∈Desk.spare w.cs::w.cs at hi
  by_cases e:i=Desk.spare w.cs
  · refine ⟨k,?_⟩
    simp only [Books.attach,ite_eq_left e]
    unfold PortChart.Exit.joint
    split
    · exact .inl rfl
    exact .inr rfl
  simp only [Books.attach,ite_eq_right e]
  exact old _ ((List.mem_cons.mp hi).resolve_left e)

inductive BandRunning (t : Table) (sc : Scalars P) (u : Input F P) (start : Program) : Active t sc u where
| enter {V:Book F P} {x:Ctrl F P} (g:Awake t sc u V x)
    {E:Record} {label:Nat→Nat} {pts:List (Sample F P)} {l:Log F P} {xs:List Nat}
    (r:Band g E label pts l xs) (pc:x.pc=addr start) : BandRunning t sc u start g.current

def BandQuiet (a : Recipe .rect (2*K) (4*K+1)) (sc : Scalars P) (u : Input F P)
    (price:Cmd) (reject ret : Nat) (mid gap tail site : Program) (final fuel deg extra : Nat)
    (start:Program) (quiet:Nat) (wide : 128≤header a.tab) :=
  ∀ {V:Book F P} {x y:Ctrl F P} {lag:Nat} {E:Record} {label:Nat→Nat} {pts:List (Sample F P)}
      {l:Log F P} {xs:List Nat} (g:Awake a.tab sc u V x)
      (_ : Band g E label pts l xs) (fr:Frame a.tab u g.R x y),
    let b:=resume g wide fr
    Band b E label pts l xs → 2≤g.current.deficit →
    b.X.line.desk.meet=none → b.X.line.desk.discover=none → y.pc=quiet →
    Segment (step (body a price reject ret mid gap tail) sc u) x y lag →
    lag≤margin a.tab*(physical u.n*width u.n) →
    FreshMove a price reject ret mid gap tail true site final fuel deg extra
      (BandRunning a.tab sc u start) g.current

def BandBirth (a : Recipe .rect (2*K) (4*K+1)) (sc : Scalars P) (u : Input F P)
    (price:Cmd) (reject ret : Nat) (mid gap tail site : Program) (final fuel deg extra : Nat)
    (start:Program) (fuse:Nat) (wide : 128≤header a.tab) :=
  ∀ {V:Book F P} {x y:Ctrl F P} {lag i j:Nat} {E:Record} {label:Nat→Nat} {pts:List (Sample F P)}
      {l:Log F P} {xs:List Nat} (g:Awake a.tab sc u V x)
      (_ : Band g E label pts l xs) (fr:Frame a.tab u g.R x y),
    let b:=resume g wide fr
    Band b E label pts l xs → 2≤g.current.deficit →
    b.X.line.desk.meet=some (i,j) → b.X.line.desk.ancestorAt i=b.X.line.desk.ancestorAt j →
    command b.X.line i j=.fuse → PortClockShift.pair y=(i,j) → y.pc=fuse →
    Segment (step (body a price reject ret mid gap tail) sc u) x y lag →
    lag≤(margin a.tab+500)*(physical u.n*width u.n) →
    FreshMove a price reject ret mid gap tail true site final fuel deg extra
      (BandRunning a.tab sc u start) g.current

#print axioms BandBirth
#print axioms BandQuiet
end PortEpoch.Later.Selection

