import PortDeepToll
namespace PortDeep
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Desk Frontline Book)
open PortArm (owner slot Directory)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open PortChart.Exit (Books velocity)
open PortScanArena (mark Arena)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortScrub (Start atStep atRun roles tags)
open PortClockShift (code)
open PortDeadlineMerge (key)
open PortLaunch.Records (ptr)
open ParityGuard (Role)
open ParityPrice (Lex)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E J K L M N R S T U V W X Y Z : Nat}
  {f : Frontline F P} {w : Books P} {s : Book P} {δ : Lex P}
  {a : Desk F P} {tag : Nat→Option Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}
open PortChart.Exit (Network Ports reverseRole)
open PortChart.Exit.Reopen (H)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (mirror)
open PortGauge.Trim.Yard.Files.Repair (Mirror role)
open PortRefresh.Raw (decode decodeCode changeRaw)
open PortClockShift (changeOne)
open PortGauge.Trim.Yard.Files.Repair (Registry Root readCmd readRun readFee)
open PortGauge.Trim.Yard.Files.Repair (Ready)
open PortGauge.Trim.Yard.Files (priceAt)
open FiveStore (Store)
variable {b : Desk F P} {labels : Nat→Option Nat} {rr : PortRoster.Roster}
  {book : Books P} {num past : Nat→Nat} {st : Store F}
open PortEpoch.Later (Live Toll)
open PortChart.Exit.SignedSweep (Pulse Flags)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {e₁ : Store F} {X₁ : PortPrefix.Book F P} {g₁ : Live t sc u X₁ x}

theorem Frame.flags (h : Frame x y g₁.R u.n) :
    Flags t u g₁.bid g₁.X.line y := by
  have l:=StencilPivotWindow.ceiling t
  have g:=PortFreshBank.before t u
  have old:=g₁.flags
  refine ⟨old.tracked.move ?_ ?_,old.manifest.move ?_,?_⟩
  · intro i hi
    exact h.ix _ (by unfold PortChart.flags;omega)
  · intro i hi
    exact h.ix _ (by unfold positions queueBase PortChart.flags;omega)
  · intro i hi _
    exact h.ix _ (by omega)
  rw [h.ix _ (by omega)];exact old.room

def Frame.live (h : Frame x y g₁.R u.n) (wide:128≤header t) : Live t sc u X₁ y where
  R := g₁.R
  s := g₁.s
  r := g₁.r
  bid := g₁.bid
  X := g₁.X
  d := g₁.d
  ds := g₁.ds
  num := g₁.num
  past := g₁.past
  ready := g₁.ready
  view := g₁.view
  file := h.ready g₁.file wide
  signed := h.signed g₁.file wide g₁.signed
  loc := g₁.loc.transport (fun i lo _=>h.ix i (by
    have:=g₁.file.bank.space.nonzero;unfold PortSeat.table at lo;omega))
  locked := g₁.locked.transfer g₁.stalkSmall
    (fun i lo _=>h.ix i (by have:=g₁.file.bank.space.nonzero;unfold PortSeat.handle at lo;omega))
    (fun i lo _=>h.ix i (by
      have a:=g₁.file.bank.space.nonzero
      have b:=g₁.file.bank.space.upper
      unfold PortSeat.depot at lo;omega))
  strips := g₁.strips.copy (fun i lo _=>h.ix i (by
    have:=g₁.file.bank.space.nonzero;unfold PortStrips.base at lo;omega))
  flags := h.flags (g₁:=g₁)
  old := g₁.old
  prior := g₁.prior
  mirror := g₁.mirror

def continued (q:Toll g₁ y z e₁ δ) (l:BoardCalendar.Log F P) (p:Frame y v g₁.R u.n)
    (wide:128≤header t) (off:v.index 87=0) : Live t sc u (q.post l) v :=
  p.live (g₁:=q.after l ((p.ix 87 (by decide)).symm.trans off)) wide

theorem continueExact (q:Toll g₁ y z e₁ δ) (l:BoardCalendar.Log F P)
    (p:Frame y v g₁.R u.n) (wide:128≤header t) (off:v.index 87=0)
    (ok : Exact u.n g₁.R v (g₁.X.pre.shift δ).line.desk (g₁.X.pre.shift δ).book) :
    let a := continued q l p wide off
    Exact u.n a.R v a.X.line.desk a.X.book := ok

#print axioms Frame.flags
#print axioms continueExact

end PortDeep
