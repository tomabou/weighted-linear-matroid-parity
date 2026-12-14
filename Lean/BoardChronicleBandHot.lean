import PortEpochSelectBand
import BoardChronicleQuietAt
import BoardChronicleQuietStock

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

/-- The hot arm starts at an actually executed split. It receives the
current scan's measured state and true deep H row, with no need to
hypothesize the selected key or candidate membership. -/
def BandHot (a : Recipe .rect (2*K) (4*K+1)) (sc : Scalars P) (u : Input F P)
    (price:Cmd) (reject ret : Nat) (mid gap tail site : Program) (final fuel deg extra : Nat)
    (start:Program) (hot:Nat) (wide : 128≤header a.tab) :=
  ∀ {V:Book F P} {x y z v o:Ctrl F P} {lag:Nat} {E:Record} {label:Nat→Nat}
      {pts:List (Sample F P)} {l:Log F P} {xs:List Nat} {s:Store F} {δ:Lex P}
      (g:Awake a.tab sc u V x) (fr:Frame a.tab u g.R x y),
    let b:=resume g wide fr
    Band b E label pts l xs → 2≤g.current.deficit →
    AwakeToll b z v s δ → z.index 87≠0 → PortDeep.Frame z o b.R u.n →
    PortDeep.Exact u.n b.R o (b.X.pre.shift δ).line.desk (b.X.pre.shift δ).book →
    o.pc=hot → Segment (step (body a price reject ret mid gap tail) sc u) x o lag →
    lag ≤ margin a.tab*(physical u.n*width u.n) +
      (tollFee a.tab u.n b.X + (1320*physical u.n+92) + 3) →
    FreshMove a price reject ret mid gap tail true site final fuel deg extra
      (BandRunning a.tab sc u start) g.current

/-- Every no-contact sweep either returns directly to selection, with
all signed aliases and the true deep bank carried forward, or jumps to
the real cap continuation. There is no repeated uncharged scan. -/
theorem bandQuietAt (a:Recipe .rect (2*K) (4*K+1)) (D:Job F P)
    (wide:128≤header a.tab) (room:quietThreshold a extra≤total a fuel)
    (installed:Forked (body a price reject ret mid gap tail) p₀ (quietCode a.tab)
      (.le 87 10) (addr start) hot)
    (release:BandHot a D.sc D.u price reject ret mid gap tail site final fuel deg extra start hot wide) :
    BandQuiet a D.sc D.u price reject ret mid gap tail site final fuel deg extra start (addr p₀) wide := by
  intro V x y j E label pts l xs g _ fr b p active no dorm pc prev hd
  have busy:0<b.X.debt D.u:=Nat.lt_of_lt_of_le (by decide : 0<2) active
  obtain ⟨z,v,s,δ,m,q,run,ring,deep⟩:=
    quietRun D b wide ⟨label,p.paid.active⟩ no dorm busy p.deep
  have iff₀ : test (setI m 10 0) (.le 87 10) ↔ z.index 87=0 := by
    change m.index 87≤0 ↔ _
    rw [ring.ix _ (by decide)];omega
  by_cases stop:z.index 87=0
  · obtain ⟨time,branch,fee₁⟩:=splitAt installed run pc (addr start) (fun _=>rfl)
      (fun f=>False.elim (f (iff₀.mpr stop)))
    obtain ⟨num,new,_,acc,ext,strict,same⟩:=q.replenished p.toOwned D.legal stop
    have transition:=withFlag ring (addr start)
    let h:=transition.awake (g₁:=q.after l stop) wide
    have state:=secureFrame new transition wide deep
    have payment:=q.totalPay l a extra deg rfl room
    have small:=Nat.add_le_add hd fee₁
    have cost₀:=Nat.le_trans small payment
    exact .tick acc ext strict (join prev branch) (by omega) h.current
      (.enter h ⟨state,p.pairing⟩ rfl) h.pages same
  obtain ⟨time,branch,fee₁⟩:=splitAt installed run pc hot
    (fun f=>False.elim (stop (iff₀.mp f))) (fun _=>rfl)
  exact release g fr p active q stop (withFlag ring hot) deep rfl (join prev branch)
    (by rw [Nat.add_comm time j]; exact Nat.add_le_add hd fee₁)

#print axioms bandQuietAt
end PortEpoch.Later.Selection


