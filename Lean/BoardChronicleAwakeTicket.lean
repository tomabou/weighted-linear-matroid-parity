import BoardChronicleAwakeJournal
import BoardChronicleFunding
namespace PortUnary.Signed
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortChart.Exit (Station Books)
open PortChart.Exit.Chronicle (cue command thin singleBook Active Priced Action Cash Journal)
open PortChart.Exit.Sweeper (Cue Realized Within)
open PortChart.Exit.Sweeper.Driver (fork tag selected shut shutHold)
open PortBill (physical lines)
open FiveBound (width)
open PortScanArena (lift liftRun)
open PortPivotBook (held)
open PortPrefix (size Extends)
open PortEpoch (Account)
open PortClip (Live Returned)
open TensorBlocks (Table)
open FiveStore (Store)
open ForestLine.Executable (Frontline)
open BoardCalendar (Sample)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc:Scalars P} {t:Table} {x y:Ctrl F P} {a b i j:Nat}
  {s:Frontline F P} {w:Books P} {e:Cue} {old post:Store F}
  {V:PortPrefix.Book F P} {rank rem:Nat} {d d':PortLedger.Record} {label:Nat→Nat}
  {pts:List (Sample F P)}
local notation "op" => cue s.desk (command s i j)

local notation "future" => singleBook V s i j
open ParityPrice ParityGuard ParityUnits ParitySenderTrack
open ForestLine.Executable (Desk Cutout)
variable {m:Desk F P} {c:Cutout} {R N T n r l k:Nat}

open PortChart.Replay (Untouched jumped hop hopRun)
open PortArm (Directory slot owner pointer)
open PortArm.Donor (Tagged bank)
open PortRoster.Stem (encode)
open ForestLine.Executable.Desk (Response)
open PortChart.Exit.Chronicle (send)
variable {o:Response} {mark:Nat→Option Nat} {z:Ctrl F P} {B C:Nat}
set_option linter.unusedSimpArgs false
open ForestLine.Executable (Book)
open PortArm (limit)
set_option linter.unusedSimpArgs false
variable {book:Book P}

open PortScanArena (Arena Protected)
open StencilPort (header)
open PortFreshBank (Space)
local notation "T₀" => PortScanArena.mark u.n R
local notation "N₀" => physical u.n
local notation "futureLine" => s.fuseAt i j a b

open PortOwnerView (AwakeView reshape)
variable {p₀:Desk F P} {ms:Nat→Option Nat}
local notation "image" => (Frontline.mk p₀ ms s.pool)
open PortRole (Words)
open PortSeat (Hooks handle depot)
open PortGauge.Trim.Yard (vault)
open PortRefresh (Plan)
open PortRoster (Roster)
open PortChart.Exit (Mirror Library)
open PortChart.Exit.Reopen (bud)
variable {routes:Nat→List Nat} {storage:Nat→Nat→List Nat} {rr:Roster}
local notation "hold" => (x.index (R+298*physical u.n)=vault u.n R)
open PortController (step join program)
open PortSplitPC (chunk)
variable {fuse res v:Nat} {full start:Program}
open PortChart.Exit.RoundState.Rotor (Sheet Debit Bill)
open PortChart.Exit.Chronicle (Tail cueTick)
open BoardCalendar (Sample Log)
open PortOuterDebit (put)
variable {l₀:Log F P} {clock:Sample F P} {D E:PortLedger.Record}
variable {g:Current t sc u V x}
open PortEpoch.Later (AwakeJournal)
open PortChart.Exit.Chronicle (singleCharge)

open PortPrefix (spent diff)
open PortBill (cost)
open PortResidual (tariff)
open RollKernel (Recipe)
open PortChart.Exit (graph)
open ParityDefect (defect)
variable {K lag margin budget deg:Nat} {recipe:Recipe .rect (2*K) (4*K+1)}

theorem Swiveled.steadyBasis
    (q:Swiveled t u g.R x y g.r g.X.line i j a b g.d g.ds g.s post) :
    (g.X.fuse i j a b).line.desk.shelf.axes=g.X.line.desk.shelf.axes ∧
    (g.X.fuse i j a b).line.mark=g.X.line.mark ∧
    (g.X.fuse i j a b).book=g.X.book := by
  refine ⟨?_,?_,q.sameBook _⟩
  · change ((command g.X.line i j).apply _ _ a b).shelf.axes=_
    have neq:=q.unary
    cases e:command g.X.line i j with
    | fuse=>exact False.elim (neq e)
    | swing _ _=>rfl
    | scrub _ _=>rfl
  change (command g.X.line i j).next _ _ b _=_
  have neq:=q.unary
  cases e:command g.X.line i j with
  | fuse=>exact False.elim (neq e)
  | swing _ _=>rfl
  | scrub _ _=>rfl

/-- The physical unary response has one instantaneous PP receipt and one
scalar graft. No fresh axis is consumed, even when no free slot remains. -/
theorem Site.turn (site:Site recipe.tab full start fuse res)
    (g:Current recipe.tab sc u V x) (hist:AwakeJournal g D label pts l₀)
    (hit:g.X.line.desk.meet=some (i,j))
    (same:g.X.line.desk.ancestorAt i=g.X.line.desk.ancestorAt j)
    (high:128≤header recipe.tab) (entry:x.pc=addr (prefixAt recipe.tab start res))
    (pair:(x.index 106,x.index 107)=(i,j))
    (un:command g.X.line i j≠.fuse) (legal:u.Legal)
    (lead:Segment (PortController.step full sc u) z x lag)
    (setup:lag≤margin*(physical u.n*width u.n)+30000*physical u.n+64)
    (enough:margin+30001+rate recipe.tab ≤ PortDispatchSteps.total recipe budget)
    (deg:Nat) :
    let clk:=instantaneous sc g l₀ hist.same
    let W:=receipt V g.X.line i j clk
    let log:=record l₀ (command g.X.line i j)
    let a:=g.X.line.desk.vacant
    ∃ y j₀ E lbl, ∃ g':Current recipe.tab sc u W y,
      Segment (PortController.step full sc u) z y j₀ ∧
      j₀≤cost (diff (spent u.n W) (spent u.n V)) (tariff recipe budget deg u.n) ∧
      y.pc=res ∧ Account u.n W ∧ Extends V W ∧ size V<size W ∧
      AwakeJournal g' E lbl (pts++[clk]) log ∧ g'.current.deficit=g.current.deficit ∧
      Swiveled recipe.tab u g.R x y g.r g.X.line i j a (a+1) g.d g.ds g.s g'.s ∧
      g'.X=g.X.fuse i j a (a+1) ∧ g'.R=g.R ∧ g'.d=projected g.X.line g.d i j a (a+1) ∧
      g'.ds=g.ds ∧ g'.num=g.num ∧ g'.past=g.past ∧ g'.r=g.r ∧ g'.bid=g.bid ∧
      Debit g.ready D (g.X.fuse i j a (a+1)) E .edit := by
  let a:=g.X.line.desk.vacant
  let W:=receipt V g.X.line i j (instantaneous sc g l₀ hist.same)
  obtain ⟨y,post,j₀,run,fee,pc,q⟩:=site.perform g hit same high entry pair un a (a+1)
  obtain ⟨E,lbl,g',journal,paid,ext,strict,extra,link,store,de,scope,proj,mk,num,past,rr,bid⟩:=
    q.journal hist hit same (g.X.line.desk.fresh _) legal
  dsimp only
  refine ⟨y,_,E,lbl,g',PortController.join lead run,?_,pc,paid,ext,strict,journal,?_,?_,
    link,scope,proj,mk,num,past,rr,bid,de⟩
  · have hn:=Nat.lt_of_lt_of_le legal.1 legal.2.1
    rw [Nat.add_comm j₀ lag]
    refine credited recipe.tab hn ext extra fee ?_ enough deg (PortDispatchLedger.kernel recipe u.n)
    have gain:=PortChart.Exit.SignedSweep.outer ext u.n extra
    have meter:physical u.n ≤ (diff (spent u.n W) (spent u.n V)).scan:=by
      change (spent u.n V).scan+physical u.n ≤ (spent u.n W).scan at gain
      simp only [diff];omega
    have pos:=FiveBound.width_pos hn
    have nx : 64≤physical u.n:=by unfold physical;omega
    have up:=Nat.le_mul_of_pos_right (physical u.n) pos
    apply Nat.le_trans setup
    exact Nat.le_trans (by rw [Nat.add_mul];omega)
      (Nat.mul_le_mul_left (margin+30001) (Nat.mul_le_mul_right (width u.n) meter))
  · change defect g'.X.line.desk.shelf.B (graph u)=defect g.X.line.desk.shelf.B (graph u)
    rw [link,de.basis]
  · rw [store];exact q

#print axioms Swiveled.steadyBasis
#print axioms Site.turn
end PortUnary.Signed
