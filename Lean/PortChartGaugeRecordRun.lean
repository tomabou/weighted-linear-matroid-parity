import PortChartGaugeRecordLayer

/-! Actual deterministic semantic selectors are stored by the same instruction stream that consumes the newly installed chart. No retrospective recomputation from the final matrix or guessed donor. -/
namespace PortGauge
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)

open StencilGaugeLane (flags)
open StencilClipLane (Bits)
open StencilPivotBuild (probe firstFee)
open PortChart.PriceBank (At ptrs read)
open StencilPivotWindow (ceiling bounds)

set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace Trim
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}


variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

variable {rmap cmap : Nat→Nat} {dest : Nat} {mat : Nat→Nat→F}


open Deck (Gap key)
open Form (Raw Patch)
open Reroll (Item control Same routed)
variable {Z Y : Nat} {fs : Nat→Nat→Bool} {ks : List Nat}

open ForestLine.Executable (Proposal)
open PortChart.Exit (Harvest Annotated rack reserve)
open PortBatchArchive (Banks)
open PortChart.Exit.Reopen (tip)
open PortChart.Exit.Reopen.Gauge (row)
open PortChart.Exit.Reopen.Gauge.Device (rotate)
open StencilPivotQueue (Pairs)
open StencilClipSpec (agrees)
open ParityPriceDigits (count)
open ParityPrice (Lex)
open ParityPeelPass (Gate)
variable {h : Harvest F P} {S₀ : Labels} {B₀ N₀ : List Nat}
   {v : PortPrefix.Book F P} {r₀ : PortRoster.Roster} {xs₀ : Pairs} {d₀ : PortPivot.Bid}
   {resume : Nat} {w : Ctrl F P} {p₀ : Region} {b : Proposal F (Lex P)}

open PortChart.Exit.Reopen.Gauge (traverse)
open PortChart.Exit.Reopen.Gauge.Heritage (selector)

open PortChart.Exit.Reopen.Gauge
open Device (RawBoard start Scene)
open Deck (Guard)
variable {routes : Nat→List Nat} {c₀ : Nat}

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}

theorem recordRun (a : Recipe .rect (2*l) (4*l+1)) (hc : Device.quota a≤c₀) (deg : Nat)
    (legal : u.Legal) (ok : h.Contact sc u) (busy : h.Busy u) (routes : Nat→List Nat)
    (p : Resident a.tab u h.board p₀ x) (b : Live a.tab u s x)
    (bound : ∀i∈(rack h.board).axes,i<physical u.n)
    (size : (rack h.board).axes.length≤physical u.n)
    (eq : eval s=h.board.table) (old : Shadow x p₀ h)
    (log : x.index (control a.tab u.n+17)=p₀.A)
    (room : p₀.A+physical u.n≤x.index (header a.tab+1))
    (gap : control a.tab u.n+18≤p₀.T) :
    Recorded a sc u h p₀ x s routes c₀ deg := by
  obtain ⟨m,f,win,p₁,signed⟩ := PortSignInstall.run ok p b.live.factors.dim bound size old
  obtain ⟨live,f₁,w₁⟩ := installed legal p b win
  obtain ⟨z,q,d,f₂,_,_,pins,w₂⟩ := numbered legal ok p₁ live bound eq signed
  have low:=p.place.lowerZone legal
  have ord:=p.place.order
  have stay:=f₁.thenShield f₂
  have pos : p₀.J=Device.start h p₀.B:=p.place.middle
  have addr : LogCmd.Address a.tab u p₀.M p₀.A (Device.start h p₀.B) z := by
    have top:=stay.base
    exact ⟨(stay.keep _ (by omega) (by omega) (by omega)).trans (p.ctrl.start.trans pos),
      (stay.keep _ (by omega) (by omega) (by omega)).trans log,by omega,by omega,by omega⟩
  obtain ⟨y,s₂,j,r,⟨v,w,c,bk,ptr,e,guard⟩,a₁,cost,many,layer,logged⟩ :=
    Device.runRawRecorded a hc deg ok busy routes d pins addr gap
  obtain ⟨last,frame,above⟩ := keepLast legal p₁ d f₂ w₂ c bk ptr e guard
  have hn := Nat.lt_of_lt_of_le b.live.positive b.live.narrow
  change 2*(h.board.old++h.board.new).length≤physical u.n at many
  refine ⟨y,s₂,j,(f.seq (q.seq r)).mono ?_,a₁,
    last,f₁.thenShield frame,fun _ l r=>(above _ l r).trans (w₁ _ l r),cost,many,layer,logged⟩
  rw [←Nat.add_assoc _ (Device.allFee _ _ _ _ _ _),←Nat.add_assoc]
  have bound : h.board.new.length≤physical u.n := by rw [List.length_append] at many;omega
  exact Nat.add_le_add (debitPaid _ _ _ _ _ _ hn size (by omega)) (Nat.mul_le_mul_left _ bound)

#print axioms recordRun
end Trim
end PortGauge

