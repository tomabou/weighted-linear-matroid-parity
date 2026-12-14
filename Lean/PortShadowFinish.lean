import PortShadowDual
/-! Physical post pass followed by both active and reserved signed-bank restoration. -/
/-! The post-replay pass consumes the actual fixed-slot return. Its result retains named cuts and both live labels and values at the chosen exit PC. -/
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

open Form (Booklet Compiled)
open PortChart.Exit.Reopen.Gauge
open Device (RawBoard start Scene)
open Deck (Guard)
variable {routes : Nat→List Nat} {c₀ : Nat}

open PortCopyWalk (Complete after addrAfter)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
variable [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}


theorem closeDual (a : Recipe .rect (2*l) (4*l+1)) (hc : Device.quota a≤c₀) (deg : Nat)
    (legal : u.Legal) (ok : h.Contact sc u) (busy : h.Busy u) (routes : Nat→List Nat)
    (q : Complete a.tab u d₀ (initialLabels u h.board.B) v s x r₀ h p₀.A p₀.J s₂ j xs₀ resume y)
    (p : Resident a.tab u h.board p₀ y) (linked : Backup.Linked (physical u.n) p₀ y h.board)
    (room : Backup.room (physical u.n) p₀ (h.board.old++h.board.new).length)
    (shadow : Shadow y p₀ h)
    (sep : p₀.U+2*physical u.n≤p₀.old) (apart : p₀.old+2*physical u.n≤p₀.B) :
    y.pc=resume ∧ ∃ z s₃, Runs sc u (postCmd a ;;ₚ PortShadow.dual a.tab) y z (passFee a u.n c₀ deg + (118*physical u.n+43)) ∧
      PortShadow.Dual a.tab u d₀ h p₀ routes z s₃ := by
  obtain ⟨pc,z,s₃,r,cl,layer⟩:=closeScored a hc deg legal ok busy routes q p linked room shadow
  obtain ⟨z',b,d,_⟩:=PortShadow.dualRun sc legal cl layer sep apart
  exact ⟨pc,z',s₃,r.seq b,d⟩

omit [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P] in
theorem dualRelocate (d : PortShadow.Dual t u d₀ h p₀ routes x s) (pc : Nat) :
    PortShadow.Dual t u d₀ h p₀ routes (jump x pc) s :=
  ⟨d.closed.relocate _,d.layer,d.signed,d.active⟩

#print axioms closeDual
#print axioms dualRelocate

end Trim
end PortGauge
