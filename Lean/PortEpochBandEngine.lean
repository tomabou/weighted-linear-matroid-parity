import PortEpochSelectBand
import PortEpochSelectCircuit
/-! Full-height preserving dispatch for the recurrent signed path.
The unmasked bank is initialized at entry, never borrowed from a ghost tape. -/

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
open PortUnary.Signed (prefixAt)
open PortEpoch.Physical.Reader.Clean.Dawn (terminal)
variable {ppStart:Program} {fuse:Nat}

theorem bandRise (g:Awake a₀.tab sc u V x)
    (p : Band g E label pts l xs)
    (legal:u.Legal) (wide:128≤header a₀.tab)
    (enough:margin a₀.tab+31340 ≤ PortDispatchSteps.total a₀ fuel)
    (installed:PortReplayAt.Installed (body a₀ price reject ret mid gap tail)
         (PortRouse.cmd a₀.tab) piStart (addr start))
    (lead:Segment (step (body a₀ price reject ret mid gap tail) sc u) x y lag)
    (fee₀:lag≤fee a₀.tab u.n) (fr:Frame a₀.tab u g.R x y)
    (no:g.X.line.desk.meet=none) (disc:g.X.line.desk.discover=some (i,j))
    (pair:PortClockShift.pair y=(i,j)) (pc:y.pc=addr piStart) :
    FreshMove a₀ price reject ret mid gap tail true site final fuel deg extra
      (BandRunning a₀.tab sc u start) g.current := by
  let b:=resume g wide fr
  have own:Band b E label pts l xs:=fr.band wide legal p
  obtain ⟨z,lbl,h,run,acc,ext,strict,gain,next,same,eq,duplex,ar,_,_,_⟩:=
     own.toOwned.toResources.rouseFull no disc wide pair legal
  have cache : Index h := by
    refine transferred own.cache ?_ ar ?_ ?_ ?_
    · intro i a d; have :=b.file.bank.space.nonzero
      exact duplex.keep _ (by omega) (by unfold mark;omega) (by unfold bank;omega)
    · rw [eq];rfl
    · rw [eq];rfl
    · rw [eq];rfl 
  have deep:PortDeep.Exact u.n h.R z h.X.line.desk h.X.book :=
    fromSame (h:=h) own.toSecure ar (by rw [eq];rfl) (by rw [eq];rfl) duplex.val
  obtain ⟨j,seg,cap⟩:=PortReplayAt.invoke installed pc run
  have f:=Frame.jump a₀.tab u h.R z (addr start)
  let q:=resume h wide f
  have r:=f.band (g:=h) wide legal (show Band h E lbl _ _ xs from ⟨⟨⟨next,cache⟩,deep⟩,by rw [eq];exact own.pairing⟩)
  have paid:=PortRouse.funded a₀ g.strips.pos ext gain enough deg
  have p₀:=fund a₀.tab g.strips.pos
  exact .tick acc ext strict (join lead seg) (by omega) q.current
      (.enter q r rfl) q.pages same


theorem bandUnary (g:Awake a₀.tab sc u V x)
    (p : Band g E label pts l xs)
    (legal:u.Legal) (wide:128≤header a₀.tab)
    (enough:margin a₀.tab+30001+PortUnary.rate a₀.tab ≤ PortDispatchSteps.total a₀ fuel)
    (installed:PortUnary.Signed.Site a₀.tab (body a₀ price reject ret mid gap tail)
         ppStart fuse (addr start))
    (lead:Segment (step (body a₀ price reject ret mid gap tail) sc u) x y lag)
    (fee₀:lag≤fee a₀.tab u.n) (fr:Frame a₀.tab u g.R x y)
    (hit:g.X.line.desk.meet=some (i,j))
    (eq:g.X.line.desk.ancestorAt i=g.X.line.desk.ancestorAt j)
    (pair:PortClockShift.pair y=(i,j)) (pc:y.pc=addr (prefixAt a₀.tab ppStart (addr start)))
    (un:command g.X.line i j≠.fuse) :
    FreshMove a₀ price reject ret mid gap tail true site final fuel deg extra
      (BandRunning a₀.tab sc u start) g.current := by
  let b:=resume g wide fr
  have own:Band b E label pts l xs:=fr.band wide legal p
  have p₀:=fund a₀.tab g.strips.pos
  obtain ⟨z,j₀,lbl,h,seg,paid,pc',acc,ext,strict,next,same,q,link,ar,_⟩:=
    installed.paid b own.toOwned.toResources hit eq wide pc pair un legal lead
      (by omega) enough deg
  have book : h.X.book=b.X.book := by
    rw [link];exact q.sameBook b.X.book
  have cache : Index h := by
    refine transferred own.cache (fun i hi=>q.steady.same i (by omega)) ar ?_ ?_ ?_ <;> rw [book]
  have deep:PortDeep.Exact u.n h.R z h.X.line.desk h.X.book :=
    fromSame (h:=h) own.toSecure ar book (by rw [link];exact q.sides) q.value
  exact .tick acc ext strict seg paid h.current
      (.enter h ⟨⟨⟨next,cache⟩,deep⟩,by rw [book];exact own.pairing⟩ pc') h.pages same


theorem bandCross (g:Awake a₀.tab sc u V x)
    (p : Band g E label pts l xs)
    (legal:u.Legal) (wide:128≤header a₀.tab)
    (bound : margin a₀.tab+(StencilPivotBuild.price a₀.tab+7000)≤extra)
    (installed:PortReplayAt.Installed (body a₀ price reject ret mid gap tail)
         (terminal a₀.tab) crossStart (addr (transaction a₀ price reject ret mid gap site final)))
    (lead:Segment (step (body a₀ price reject ret mid gap tail) sc u) x y lag)
    (fee₀:lag≤fee a₀.tab u.n) (fr:Frame a₀.tab u g.R x y)
    (hit:g.X.line.desk.meet=some (i,j))
    (diff:g.X.line.desk.ancestorAt i≠g.X.line.desk.ancestorAt j)
    (pair:PortClockShift.pair y=(i,j)) (pc:y.pc=addr crossStart) :
    FreshMove a₀ price reject ret mid gap tail true site final fuel deg extra
      (BandRunning a₀.tab sc u start) g.current := by
  let b:=resume g wide fr
  have own:Band b E label pts l xs:=fr.band wide legal p
  have ticket:=own.toOwned.toResources.ticket legal hit diff pair
  exact ticket.meet g.current b rfl rfl rfl rfl rfl wide installed pc lead
    (Nat.le_trans fee₀ (once a₀.tab g.strips.pos)) bound


theorem Placed.bandExecute (link:Placed a₀ price reject ret mid gap tail site final start quiet fuse)
    (legal:u.Legal) (wide:128≤header a₀.tab)
    (cap:enough a₀.tab ≤ PortDispatchSteps.total a₀ fuel)
    (bound : margin a₀.tab+(StencilPivotBuild.price a₀.tab+7000)≤extra)
    (clock : BandQuiet a₀ sc u price reject ret mid gap tail site final fuel deg extra start quiet wide)
    (joiner : BandBirth a₀ sc u price reject ret mid gap tail site final fuel deg extra start fuse wide)
    (g:Awake a₀.tab sc u V x)
    (p:Band g E label pts l xs) (pc:x.pc=addr start) (busy:2≤g.current.deficit) :
    FreshMove a₀ price reject ret mid gap tail true site final fuel deg extra
      (BandRunning a₀.tab sc u start) g.current := by
  obtain ⟨piStart,ppStart,crossStart,init,piRun,ppRun,crossRun⟩:=link.entry
  obtain ⟨y,j,lead,fee₀,fr,next⟩:=init.run g wide pc
  have res:=fr.band wide legal p
  unfold enough at cap
  cases next with
  | closed no none dest =>
    exact clock g p fr res busy no none dest lead (Nat.le_trans fee₀ (fund a₀.tab g.strips.pos))
  | rise no disc pair dest =>
    exact bandRise g p legal wide (Nat.le_trans (Nat.le_add_right _ _) cap) piRun lead fee₀ fr no disc pair dest
  | augment hit pair diff dest =>
    exact bandCross g p legal wide bound crossRun lead fee₀ fr hit diff pair dest
  | @joinAt i j' hit pair eq dest =>
    by_cases act:command g.X.line i j'=.fuse
    · obtain ⟨z,l,m,r,c,d,e,_,_⟩:=ppRun.ordinary (resume g wide fr) res.toOwned.toResources hit eq
        wide dest pair act legal
      have fg:=fr.join m
      exact joiner g p fg (fg.band wide legal p) busy hit eq act e d (join lead r)
        (by rw [Nat.add_comm];exact birthFee g.strips.pos fee₀ c)
    · exact bandUnary g p legal wide (Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (by decide : 30001≤31340)) (Nat.le_refl _)) cap) ppRun lead fee₀ fr hit eq pair dest act



#print axioms Placed.bandExecute
end PortEpoch.Later.Selection

