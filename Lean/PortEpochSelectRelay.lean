import PortEpochSelectHooks
import PortEpochSelectRise
import PortEpochSelectCross
import PortEpochSelectUnary
/-! For each step the same finite front, paid once, chooses the arm.
Only pressure for a fresh-pair birth and clock motion remain to be attached. -/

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

structure Placed (a : Recipe .rect (2*K) (4*K+1)) (price:Cmd)
    (reject ret : Nat) (mid gap tail site : Program) (final:Nat)
    (start : Program) (quiet fuse : Nat) : Prop where
  entry : ∃piStart ppStart crossStart:Program,
    Site a.tab (body a price reject ret mid gap tail) start quiet
      (addr piStart) (addr (prefixAt a.tab ppStart (addr start))) (addr crossStart) ∧
    PortReplayAt.Installed (body a price reject ret mid gap tail)
      (PortRouse.cmd a.tab) piStart (addr start) ∧
    PortUnary.Signed.Site a.tab (body a price reject ret mid gap tail) ppStart fuse (addr start) ∧
    PortReplayAt.Installed (body a price reject ret mid gap tail)
      (terminal a.tab) crossStart (addr (transaction a price reject ret mid gap site final))

def enough (t:Table) := margin t+31340+PortUnary.rate t

theorem birthFee (pos : 0<n) {j:Nat} (cap:lag≤fee t n) (q:j≤449*physical n+109) :
    lag+j≤(margin t+500)*(physical n*width n) := by
  have h:=fund t pos
  have lo:64≤physical n:=by unfold physical;omega
  have up:=Nat.le_mul_of_pos_right (physical n) (FiveBound.width_pos pos)
  rw [Nat.add_mul];omega

theorem Placed.execute (link:Placed a₀ price reject ret mid gap tail site final start quiet fuse)
    (legal:u.Legal) (wide:128≤header a₀.tab)
    (cap:enough a₀.tab ≤ PortDispatchSteps.total a₀ fuel)
    (bound : margin a₀.tab+(StencilPivotBuild.price a₀.tab+7000)≤extra)
    (clock : Quiet a₀ sc u price reject ret mid gap tail site final fuel deg extra start quiet wide)
    (joiner : Birth a₀ sc u price reject ret mid gap tail site final fuel deg extra start fuse wide)
    (g:Awake a₀.tab sc u V x)
    (p:Owned g E label pts l xs) (pc:x.pc=addr start) (busy:2≤g.current.deficit) :
    FreshMove a₀ price reject ret mid gap tail true site final fuel deg extra
      (Running a₀.tab sc u start) g.current := by
  obtain ⟨piStart,ppStart,crossStart,init,piRun,ppRun,crossRun⟩:=link.entry
  obtain ⟨y,j,lead,fee₀,fr,next⟩:=init.run g wide pc
  have res:=fr.owned wide legal p
  unfold enough at cap
  cases next with
  | closed no none dest =>
    exact clock g p fr res busy no none dest lead (Nat.le_trans fee₀ (fund a₀.tab g.strips.pos))
  | rise no disc pair dest =>
    exact riseAt g p legal wide (Nat.le_trans (Nat.le_add_right _ _) cap) piRun lead fee₀ fr no disc pair dest
  | augment hit pair diff dest =>
    exact crossAt g p legal wide bound crossRun lead fee₀ fr hit diff pair dest
  | @joinAt i j' hit pair eq dest =>
    by_cases act:command g.X.line i j'=.fuse
    · obtain ⟨z,l,m,r,c,d,e,_,_⟩:=ppRun.ordinary (resume g wide fr) res.toResources hit eq
        wide dest pair act legal
      have fg:=fr.join m
      exact joiner g p fg (fg.owned wide legal p) busy hit eq act e d (join lead r)
        (by rw [Nat.add_comm];exact birthFee g.strips.pos fee₀ c)
    · exact unaryAt g p legal wide (Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (by decide : 30001≤31340)) (Nat.le_refl _)) cap) ppRun lead fee₀ fr hit eq pair dest act

#print axioms Placed.execute
end PortEpoch.Later.Selection
