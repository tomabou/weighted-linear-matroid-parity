import PortChartGaugeAxisSide
import PortMaskPreserve

/-! Post-side equality and explicit input-size bounds from the charged mask account. There is no rank or label premise about an unexecuted gauge. -/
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

namespace Axis
open PortChart.Replay (many manyRun)
open Form (write writeRun)
open Backup (tape)
variable {a₀ : Nat} {ds : List Nat} {o : Nat} {tag side : Bool}

open PortStrips (Strip Board base output)
open ForestLine.Executable (Desk)
variable {a₁ : Desk F P} {gs : List (Gate Nat)}

open PortTwin.Masks (Account Laid full)
open ForestLine.Executable (Shelf)
open ParityBare (stay take swap)
open PortChart.Exit (Books)

theorem rawOfBlock (s : PeelArray.Block x.index K ys) : Raw x K ys := by
  induction ys generalizing K with
  | nil=>trivial
  | cons i ys ih=>exact ⟨s.1,ih s.2⟩

theorem fullBound (a : full N M x J R gs) :
    (gs.map Gate.row)⊆List.range N := by
  induction gs generalizing J R with
  | nil=>exact List.nil_subset _
  | cons p ps ih=>
    intro i h
    rw [List.map_cons,List.mem_cons] at h
    rcases h with e|m
    · rw [e];exact List.mem_range.mpr a.1.row
    exact ih a.2 m

theorem queueAt [Field F] [DecidableEq F] (legal : u.Legal) (t : Table) :
    49≤queueBase t u ∧ queueBase t u+4*physical u.n≤control t u.n := by
  have r := archiveDir t u.n
  change archive t u.n=key t u.n+2 at r
  have m := legal.2.1
  have positive := legal.1
  have lo := Deck.floor t u.n
  unfold queueBase PortChart.flags Reroll.control
  rw [r]
  unfold ParityPriceDigits.count physical Input.n at *
  omega


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}

omit [Field F] [DecidableEq F] [DecidableLE P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P] in
theorem walkLength (order : Board t u R h.front.desk x)
    (perm : xs.Perm (h.board.X++h.board.Y)) : xs.length≤4*physical u.n := by
  have l := sizeOfStrip order.B
  have m := sizeOfStrip order.N
  have n := sizeOfStrip order.D
  have o := sizeOfStrip order.E
  have takeLen (ds : List Nat) : (take ds h.walk).length≤ds.length :=
    List.length_filter_le _ _
  rw [perm.length_eq]
  change ((take h.front.desk.shelf.B h.walk ++ take h.front.desk.shelf.D h.walk) ++
    (take h.front.desk.shelf.N h.walk ++ take h.front.desk.shelf.E h.walk)).length ≤ _
  simp only [List.length_append]
  have b := takeLen h.front.desk.shelf.B
  have c := takeLen h.front.desk.shelf.N
  have d := takeLen h.front.desk.shelf.D
  have e := takeLen h.front.desk.shelf.E
  omega

theorem newLength (ok : h.Contact sc u) (a : Laid (physical u.n) p₀ h.board x) :
    h.board.newGates.length≤physical u.n := by
  have s := fullBound a.next
  have e := ok.annotation.postNd
  change ((h.board.B'++(h.board.D++h.board.T))++h.board.cols).Nodup at e
  have d := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp e).1).2.1).2.1
  change (h.board.newGates.map Gate.row).Nodup at d
  by_cases few : h.board.newGates.length≤physical u.n
  · exact few
  have q := (ParityAcyclic.full d s (by rw [List.length_range,List.length_map];omega)).length_eq
  rw [List.length_map,List.length_range] at q
  omega

theorem twoEq (ok : h.Contact sc u) (perm : xs.Perm (h.board.X++h.board.Y)) :
    two xs h.front.desk h.board.newGates=(rack h.board).axes := by
  have eq := perm.trans ok.exact.2.2.1.symm
  rw [two,line.swap eq,line.swap eq]
  change (swap h.front.desk.shelf.B h.front.desk.shelf.N h.walk ++
      (h.board.T.reverse++stay h.front.desk.shelf.D h.walk)) ++
    (swap h.front.desk.shelf.N h.front.desk.shelf.B h.walk ++
      (h.board.C.reverse++stay h.front.desk.shelf.E h.walk)) =
    (h.board.B' ++ ((stay h.front.desk.shelf.D h.walk).reverse ++ h.board.T).reverse) ++
    (h.board.N' ++ ((stay h.front.desk.shelf.E h.walk).reverse ++ h.board.C).reverse)
  rw [List.reverse_append,List.reverse_reverse,List.reverse_append,List.reverse_reverse]
  rfl

#print axioms twoEq
#print axioms newLength

end Axis
end Trim
end PortGauge
