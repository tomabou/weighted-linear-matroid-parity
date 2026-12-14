import BoardChronicleQuietPay
import PortEpochSelectGuarded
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


open PortChart.Exit.RoundState.Rotor (Sheet)
open PortEpoch.Physical.Reader.Clean (Available stripe)
open PortGauge.Reroll (control controlEq)
open ParityPrice (Lex)
open PortPrefix (size diff spent)
open PortBill (cost)
open PortResidual (tariff)
open PortDispatchSteps (total)
variable {o:Ctrl F P} {δ:Lex P} {D:Job F P} {hot:Nat}

theorem secureFrame (p:Owned g E label pts l xs) (h:PortDeep.Frame x y g.R u.n)
    (wide:128≤header t) (actual:PortDeep.Exact u.n g.R y g.X.line.desk g.X.book) :
    Secure (h.awake (g₁:=g) wide) E label pts l xs := by
  have big:=g.file.bank.space.nonzero
  have R:128≤g.R:=(g.file.plan.geo wide).2.2.2
  have stored:=p.stock.stored.keep (y:=y) (fun i lo _=>h.ix i (by
    have :=PortFreshBank.before t u;omega))
  have avail:Available t u g.R y g.X.book :=
    ⟨p.cold.toDense.move (fun i lo _=>h.ix _ (by unfold stripe vault at lo;omega)),
     (h.ix _ (by have :=controlEq t u.n;omega)).trans p.cold.pointer⟩
  have jr:=p.paid
  exact ⟨⟨⟨⟨⟨jr.active,jr.cash,jr.jrn,jr.tail,jr.same,jr.re,jr.cov,jr.uniform⟩,jr.reserve⟩,
    ⟨(h.awake (g₁:=g) wide).file.plan.space,stored,p.stock.stock⟩,p.zero,p.slotted,p.present,
    p.claims,p.area,h.res.trans p.empty,avail,p.limit⟩,
    copied (g:=g) (y:=y) p.cache (fun i large _=>h.ix i (by omega))⟩,actual⟩

/-- The hot arm starts at an actually executed split. It receives the
current scan's measured state and true deep H row, with no need to
hypothesize the selected key or candidate membership. -/
def Hot (a : Recipe .rect (2*K) (4*K+1)) (sc : Scalars P) (u : Input F P)
    (price:Cmd) (reject ret : Nat) (mid gap tail site : Program) (final fuel deg extra : Nat)
    (start:Program) (hot:Nat) (wide : 128≤header a.tab) :=
  ∀ {V:Book F P} {x y z v o:Ctrl F P} {lag:Nat} {E:Record} {label:Nat→Nat}
      {pts:List (Sample F P)} {l:Log F P} {xs:List Nat} {s:Store F} {δ:Lex P}
      (g:Awake a.tab sc u V x) (fr:Frame a.tab u g.R x y),
    let b:=resume g wide fr
    Secure b E label pts l xs → 2≤g.current.deficit →
    AwakeToll b z v s δ → z.index 87≠0 → PortDeep.Frame z o b.R u.n →
    PortDeep.Exact u.n b.R o (b.X.pre.shift δ).line.desk (b.X.pre.shift δ).book →
    o.pc=hot → Segment (step (body a price reject ret mid gap tail) sc u) x o lag →
    lag ≤ margin a.tab*(physical u.n*width u.n) +
      (tollFee a.tab u.n b.X + (1320*physical u.n+92) + 3) →
    FreshMove a price reject ret mid gap tail true site final fuel deg extra
      (SecureRunning a.tab sc u start) g.current
#print axioms secureFrame
#print axioms Hot
end PortEpoch.Later.Selection

