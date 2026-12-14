import BoardChronicleAwakeTicket
import BoardChronicleAwakeReserve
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

variable {mark₀:Nat→Nat}
open PortEpoch.Later (AwakeBooked)
open FiveStore (eval dense)
open StencilClipSpec (fresh)
open PortChart.Exit.Chronicle (Reserve)

theorem Swiveled.freshAt
    (q:Swiveled t u R x y rr s i j a b p₀ ms old post)
    (prior:fresh (eval old) k k) : fresh (eval post) k k := by
  rw [FiveStore.step_exact q.step]
  obtain ⟨p,h⟩:=prior
  cases c:(cue s.desk (command s i j)).column
  · simp only [Cue.code,StencilGraft.op,c,Bool.false_eq_true,ite_false]
    constructor
    · intro l
      simp only [dense,FiveStore.rowCoeff,p,Field.div_eq_mul_inv]
      grind
    intro l
    simp only [dense,h];grind
  simp only [Cue.code,StencilGraft.op,c,ite_true]
  constructor
  · intro l
    simp only [dense,p];grind
  intro l
  simp only [dense,FiveStore.colCoeff,h,Field.div_eq_mul_inv]
  grind

def TailVacant (g:Current t sc u V x) :=
  ∀k,g.X.line.desk.vacant ≤ k→fresh (eval g.s) k k

theorem Swiveled.valid
    {W:PortPrefix.Book F P} {g':Current t sc u W y}
    (q:Swiveled t u g.R x y g.r g.X.line i j a b g.d g.ds g.s g'.s)
    (hist:AwakeBooked g D label pts l₀)
    (log:AwakeJournal g' E mark₀ (pts++[instantaneous sc g l₀ hist.same]) (record l₀ (command g.X.line i j)))
    (link:g'.X=g.X.fuse i j a b)
    (de:Debit g.ready D (g.X.fuse i j a b) E .edit)
    (reads:W.log.queries=V.log.queries) :
    AwakeBooked g' E mark₀ (pts++[instantaneous sc g l₀ hist.same]) (record l₀ (command g.X.line i j)) ∧
    (TailVacant g→TailVacant g') ∧ y.result=x.result := by
  refine ⟨⟨log,?_⟩,?_,q.result⟩
  · rw [link]
    exact hist.reserve.advance de.strict (Nat.le_trans (Nat.le_add_right _ _) de.children)
      (by rw [reads];exact Nat.le_add_right _ _)
  intro p k hk
  rw [link,Desk.vacant,q.steadyBasis.1] at hk
  exact q.freshAt (p k hk)

theorem Site.booked (site:Site recipe.tab full start fuse res)
    (g:Current recipe.tab sc u V x) (hist:AwakeBooked g D label pts l₀)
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
      AwakeBooked g' E lbl (pts++[clk]) log ∧ g'.current.deficit=g.current.deficit ∧
      y.result=x.result ∧ (TailVacant g→TailVacant g') ∧
      Swiveled recipe.tab u g.R x y g.r g.X.line i j a (a+1) g.d g.ds g.s g'.s ∧
      g'.X=g.X.fuse i j a (a+1) ∧ g'.R=g.R ∧ g'.d=projected g.X.line g.d i j a (a+1) ∧
      g'.ds=g.ds ∧ g'.num=g.num ∧ g'.past=g.past ∧ g'.r=g.r ∧ g'.bid=g.bid ∧
      Debit g.ready D (g.X.fuse i j a (a+1)) E .edit := by
  obtain ⟨y,j₀,E,lbl,g',lead',pay,pc,acc,ext,size,jr,eq,q,link,scope,proj,mk,num,past,rr,bid,de⟩:=
    site.turn g hist.toAwakeJournal hit same high entry pair un legal lead setup enough deg
  obtain ⟨paid,stay,stable⟩:=q.valid hist jr link de rfl
  exact ⟨y,j₀,E,lbl,g',lead',pay,pc,acc,ext,size,paid,eq,stable,stay,q,link,
    scope,proj,mk,num,past,rr,bid,de⟩
#print axioms Swiveled.freshAt
#print axioms Swiveled.valid
#print axioms Site.booked
end PortUnary.Signed
