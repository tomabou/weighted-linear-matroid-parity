import PortEpochBirthDrift
import PortEpochChillFrame
import PortDoorPosted
import PortChartRecutFrames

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
open PortEpoch.Physical.Recut (routine routineFee observed Printed ordinaryRun)
open PortClockShift (pair)
open ForestLine.Executable (Frontline Cutout)
variable {D:Record} {label':Nat→Nat} {f:Frontline F P} {cut:Cutout} {s₁ s₂:Store F} {p₁ p₂:Nat}

open PortChart.Exit (latch)
open PortEpoch.Physical.Recut (Appended Bundle Inputs aliasAfter placed ordinary)
open PortChart.Exit.Reopen.Gauge.Stack (extend)
open PortGauge.Trim.Yard.Files.Repair.Rise (nextSlot history)
open PortGauge.Reroll (control)
open PortEpoch.Physical.Reader.Clean (Available stripe)
open PortSeat (Locked Locator)
variable {b:ParityUnits.Units f.desk.s.g Nat} {q:Nat} {routes:Nat→List Nat}

/-- Alias substitution at a normal fork does not change the shelf on
    which we orient the two new labels. The predecessor is read at a
    positive sender (Bundle.before); no dormant read is used. -/
theorem laneFact (o:Bundle f.desk d f.mark ds b i j cut)
    (h:Inputs t u R f d ds w cut k x s r xs w.cs.length V) :
    FoldAt d (aliasAfter f.desk d cut k) (placed r f.desk d cut k) (2*k):=by
  obtain ⟨p,yes⟩:=h.stem
  unfold placed
  rw [←o.view.shelf]
  refine folded d _ _ (d.tag cut (2*k) (2*k+1)) r rfl rfl (o.before.trans yes) ?_
  rw [o.view.shelf,o.shelf h.ps]
  rfl

theorem remount (g:Awake t sc u V x) (h:Secure g E label pts l (k::xs))
    (hit:g.X.line.desk.meet=some (i,j))
    (same:g.X.line.desk.ancestorAt i=g.X.line.desk.ancestorAt j)
    (wide:128≤header t)
    (saved:x.index (scratch u.n g.R)=2*k)
    (out:RecutAt g i j k x y s₁ s₂ xs p q)
    (app:Appended t u g.R y z s₂ g.r g.X.line g.d g.ds g.X.book
      (g.X.line.desk.indexedFork i j) k g.X.routes g.num g.past) :
    ∃ v,Runs sc u (mount t) z v (554*physical u.n+121) ∧ Drift t u g.R z v ∧
      Board t u g.R (aliasAfter g.X.line.desk g.d (g.X.line.desk.indexedFork i j) k) v:=by
  obtain ⟨o,inp⟩:=ordinary g h.toResources h.deep hit same
  have pos:=g.strips.pos
  have large:64≤physical u.n:=by unfold physical;omega
  have reg:=g.file.plan.arena
  have old:=g.strips.copy (y:=z) (fun i lo hi=>
    (app.strips _ lo (by unfold output at hi;omega)).trans
      (out.strips reg _ lo (by unfold output at hi;omega)))
  have stash:z.index (scratch u.n g.R)=2*k:=
    (app.strips _ (by unfold scratch;omega) (by unfold scratch;omega)).trans
      ((out.stash reg).trans saved)
  obtain ⟨v,run,m,board⟩:=mountRun sc wide old app.ready.plan (laneFact o inp) stash
  exact ⟨v,run,drift wide (PortRole.space reg wide).2.2 m,board⟩

theorem freshCells (w:Books P) (a:Desk F P) (c:Cutout) (k:Nat)
    (sm:2*k+1<physical u.n)
    (old:Available t u R x w) :
    Available t u R x (w.folder a c (2*k) (2*k+1)):=by
  unfold Books.folder
  split
  · exact ⟨⟨old.raw,old.small⟩,old.pointer⟩
  refine ⟨⟨?_,?_⟩,old.pointer⟩
  · intro i li off
    change i∉Desk.spare w.cs::w.cs at off
    have ne : i≠Desk.spare w.cs := fun e=>off (List.mem_cons.mpr (.inl e))
    simp only [Books.attach,ite_eq_right ne]
    exact old.raw i li (fun h=>off (List.mem_cons_of_mem _ h))
  intro i li
  simp only [Books.attach]
  split
  · unfold PortChart.Exit.joint
    split <;> dsimp <;> omega
  exact old.small i li

theorem cells (g:Awake t sc u V x) (h:Secure g E label pts l (k::xs))
    (out:RecutAt g i j k x y s₁ s₂ xs p q)
    (app:Appended t u g.R y z s₂ g.r g.X.line g.d g.ds g.X.book
      (g.X.line.desk.indexedFork i j) k g.X.routes g.num g.past)
    (m:Drift t u g.R z v) :
    Available t u g.R v (g.X.book.folder g.X.line.desk
      (g.X.line.desk.indexedFork i j) (2*k) (2*k+1)):=by
  have early:=Chill.early g.file.plan.space
  have pos:=g.strips.pos
  have n:=out.small
  have old:=out.cold g.file.plan.arena (by omega) h.area h.cold
  refine freshCells _ _ _ _ n ⟨old.toDense.move ?_,?_⟩
  · intro i lo hi
    have hiN:=Nat.mul_le_mul_left (physical u.n) (show 1≤physical u.n by omega)
    rw [Nat.mul_one] at hiN
    unfold stripe at lo hi
    exact (m.steady pos i (by omega)).1.trans (app.upper _ (by omega) (.inl (by omega)))
  have ar:=h.area
  have lo:128≤g.R:=m.low
  have high:96<control t u.n+17:=by
    have b:=PortGauge.Deck.span t u.n
    have e:64≤physical u.n:=by unfold physical;omega
    unfold PortGauge.Reroll.control
    omega
  exact (m.fence.keep _ (by omega) (.inl (by unfold PortStrips.base;omega))).trans
    ((app.ctrl _ (by omega) (by omega)).trans old.pointer)

#print axioms laneFact
#print axioms remount
#print axioms cells
end PortEpoch.Later.Selection
