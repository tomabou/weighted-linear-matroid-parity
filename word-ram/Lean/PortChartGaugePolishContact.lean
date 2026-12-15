import PortChartGaugePolishRun
import PortChartAmbientB

/-! Recover cleanup legality from actual signed Contact and ParityRound.Output. Canonical slots and all cleanup edits from the returned physical replay. -/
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
namespace Polish
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}


variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

variable {rmap cmap : Nat→Nat} {dest : Nat} {mat : Nat→Nat→F}

open Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate Pivot useR useC coeffR coeffC)
open ParityInsertFlow (rows cols)
open FiveStoreBudget (tick)
open PortTwin (Cursor)
variable {g : Gate Nat} {gs : List (Gate Nat)} {col : Bool}

open PortChart.Exit (Harvest)
open ParityPeelMixed (pad program)
open PortReplayRun (Spool)
open Reroll (Supply Routed)
open StencilPivotQueue (Pairs)
open StencilClipSpec (agrees)
open ForestLine.Executable (Proposal)
open PortChart.Exit (Annotated rack)
variable {h : Harvest F P} {S₀ : Labels} {B₀ N₀ : List Nat}
   {v : PortPrefix.Book F P} {r₀ : PortRoster.Roster} {xs₀ : Pairs} {d₀ : PortPivot.Bid}
   {resume Y : Nat} {w : Ctrl F P}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}

theorem allowed (a : h.Contact sc u) :
    ParityPeelPass.legal (pad h.board.rows h.board.cols h.board.pivot)
      (program h.board.oldGates h.board.newGates) := by
  obtain ⟨_,m,_,o,_,_,I,_,_,pd,_,_,_,ok,_,_,_⟩ := a.after
  have eq : pad h.board.rows h.board.cols h.board.pivot=pad h.board.rows h.board.cols I := by
    funext i j
    rw [pad,pad]
    split
    next e => exact a.annotation.computed o pd i (List.mem_append_left _ e.1) j
    rfl
  rw [eq]
  exact ok

theorem rawRoute (legal : u.Legal) (a : h.Contact sc u)
    (room : ∀i∈h.board.src++(h.board.beforeCols++h.board.T),i<physical u.n)
    (installed : agrees (h.board.installed h.board.matching) (eval s) h.board.src
      (h.board.beforeCols++h.board.T))
    (ret : PortRawPath.Returned t u d₀ S₀ B₀ N₀ v s x r₀ (h.board.X++h.board.C)
      (h.board.Y++h.board.T) xs₀ resume y)
    (sp : Spool t u y xs₀) (input : Supply t u y (rack h.board).rows (rack h.board).cols T X Y V) :
    ∃ z,Runs sc u (Reroll.reboot t) y z (Reroll.amount t u.n) ∧
      Routed t u y z (pad h.board.rows h.board.cols h.board.pivot) T := by
  obtain ⟨_,_,rep⟩ := ret.actual
  exact Reroll.routeRun sc legal a.annotation room installed ret.rows ret.cols ret.legal rep.dense
    ret.current.buffer sp input



def freshMatrix (h : Harvest F P) :=
  pad h.board.rows h.board.cols h.board.pivot

theorem cleanRun (a : Recipe .rect (2*l) (4*l+1)) (ok : h.Contact sc u)
    (c : Bundle a.tab u M A B J x h.board.oldGates h.board.newGates)
    (b : Live a.tab u s x) (m : eval s=freshMatrix h) :
    ∃ y s₂ j,Runs sc u (command a) x y (fee a u.n (h.board.old.length+2*h.board.new.length) j) ∧
      eval s₂=h.board.table ∧
      j*width u.n+FiveStore.width s₂≤FiveStore.width s+2*(h.board.old.length+2*h.board.new.length) ∧
      Fence a.tab u M A x y ∧ Live a.tab u s₂ y := by
  obtain ⟨y,s₂,j,r,eq,cost,e,live⟩ := run a sc c b (by rw [m];exact allowed ok)
  have old : h.board.oldGates.length=h.board.old.length := by simp [Proposal.oldGates]
  have new : h.board.newGates.length=h.board.new.length := by simp [Proposal.newGates,ParityConnect.reserved]
  rw [old,new] at r cost
  rw [m] at eq
  exact ⟨y,s₂,j,r,by rw [Proposal.table,Proposal.runEq];exact eq,cost,e,live⟩

#print axioms cleanRun
#print axioms allowed
#print axioms rawRoute
end Polish
end PortGauge
