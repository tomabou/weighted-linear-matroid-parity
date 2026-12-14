import PortEpochSelectMarket
import PortEpochSelectFrame
/-! Reconstruct all four price banks; test PP before PI in the exact stored side order. -/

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

theorem screening (g: Awake t sc u V x) (wide:128≤header t) :
    ∃y,Runs sc u (screen t) x y (320*physical u.n*packet t u.n) ∧
      Frame t u g.R x y ∧ Scanned t u g.R y g.r g.d := by
  have b:=g.file.plan
  have geo:=b.geo wide
  obtain ⟨live,o⟩:=logical g
  have dir:=orient g.view o
  have strong:=scope g.view live
  obtain ⟨z,trees,c,g₀,bank'⟩:=b.run wide none sc
  have f:=fromRedraw g₀ b.arena wide
  have q:=f.plan b wide
  have board:=f.board g.strips
  obtain ⟨k,m,wire⟩:=wireRun sc q wide board
  have market := wire.marketW q strong dir bank'
  have old : ∀ i∈g.d.shelf.rows,∀j∈g.d.shelf.cols,g.d.shelf.M i j=eval g.s i j := by
    rw [g.view.shelf];exact g.old.1
  have account := wire.account wide q bank' dir (f.safe.buffer b.arena g.file.live) old
  obtain ⟨y,n,hold,ans⟩ := PortZero.executeW (sc:=sc) account strong market wire.queue
  have next := wire.toBridge.hold hold
  have both:=f.join (fromBridge next wide geo.2.2.2)
  refine ⟨y,(c.seq (m.seq n)).mono (screenPrice t board.pos b),both,
    ⟨⟨both.plan b wide,both.board g.strips,dir⟩,ans,?_⟩⟩
  intro i l
  have := q.bound i l
  exact (next.early (by unfold ptr;omega) (by unfold ptr;omega)).trans
    (bank'.words.read i (q.same.symm.subset l)).2.1

theorem Frame.fixed (wide : 128≤header t) (lo : 128≤R)
    (same : ∀i,i<10∨128≤i→y.index i=x.index i)
    (val : y.value=x.value) (field : y.field=x.field) (res : y.result=x.result) :
    Frame t u R x y :=
  ⟨⟨fun _ h _ _=>same _ (by omega),fun _ _=>congrFun field _,
     fun _ _ _=>congrFun val _,res⟩,fun i h _ _=>same i (by omega),fun i _ _=>congrFun val i⟩

#print axioms screening
end PortEpoch.Later.Selection
