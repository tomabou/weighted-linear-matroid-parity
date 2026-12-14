import PortChartGaugeYardFeed
import PortShadowDispatch

/-! Reconstructing all tape premises of the pre-pivot cleaner directly from the prepared roster and the executed yard. No separate length or physical-capacity test is assumed. -/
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

namespace Yard
open PortScanSort (levels)
open PortScanArena (Arena limit)
open PortFreshBank (top)
variable {R₀ Q : Nat}

namespace Ink
open PortChart.Exit (Books)
open PortTwin.Masks (Draft drafts)
variable {w₀ : Books P} {L₀ ks₀ : List Nat} {R₁ T₁ O N₀ P₀ H₀ : Nat} {copy : Bool}
open PortCopyWalk (make finalBook Complete)
open PortTrace (Schedule)
open PortWalkPath (Prepared)
open PortBill (lines)
open BoardCalendar (Log)
open PortReplayAt (place Installed)
variable {ret reject root c₀ : Nat} {front back onset more : Program}
    {q₀ : Log F P} {pool : List Nat} {e : PortLedger.Record}

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}


theorem bounds (ok : h.Contact sc u)
    (input : Prepared t u d₀ S₀ v s x r₀ q₀ pool e)
    (desk : q₀.desk=h.front.desk) (perm : xs.Perm (h.board.X++h.board.Y)) :
    xs.length≤physical u.n ∧ (rack h.board).axes.length≤physical u.n ∧
    ∀i∈h.board.beforeRows++h.board.beforeCols, i<physical u.n := by
  have hi:=input.loaded.stock.high
  rw [desk] at hi
  have active:=FiveScanCost.capacity ok.phase.base.armed.ready.table.sparse.1
    (show ∀i,i∈h.front.desk.shelf.axes →i∈List.range (physical u.n)
      from fun i l=>List.mem_range.mpr (hi i l))
  rw [List.length_range,PortCopyLedger.axes ok] at active
  have len:=ok.annotation.all.length_eq
  change (h.board.old++h.board.new).length=h.ledger.cs.length at len
  have nd:=perm.nodup_iff.mpr ok.exact.2.2.2.1
  obtain ⟨r,c⟩:=PortTwin.Seed.member ok
  have lim : PeelArray.bound (physical u.n) xs := fun i l=>hi i
    (List.mem_append.mpr ((List.mem_append.mp (perm.subset l)).imp (fun a=>r a) (fun a=>c a)))
  have cap:=FiveScanCost.capacity (xs:=xs) nd (show ∀i,i∈xs→i∈List.range (physical u.n)
    from fun i l=>List.mem_range.mpr (lim i l))
  rw [List.length_range] at cap
  refine ⟨cap,?_,?_⟩
  · have total := PortController.totalColumns u ok.phase.even
    unfold PortController.grand at total
    change ((rack h.board).rows++(rack h.board).cols).length≤_
    rw [List.length_append,(digits ok ok.phase.even).1,(digits ok ok.phase.even).2]
    omega
  obtain ⟨rows,cols⟩:=PortTwin.axes h
  exact fun _ g=>hi _ ((rows.append cols).mem_iff.mpr g)

theorem Built.moved (a : Built t u R h p₀ x y xs) (pc : Nat) :
    Built t u R h p₀ x (jump y pc) xs := by
  have m:=a.feed
  have g:=a.frame
  exact ⟨a.region,⟨m.geo.keep (fun _ _ _ _=>rfl),m.room,m.old,m.due.move rfl,
    m.order.copy (fun _ _ _=>rfl),m.ptr,m.lo,m.hi,m.data,m.len⟩,a.pin,⟨g.ix,g.val,g.field,g.res⟩⟩

theorem Built.ready (a : Built t u R h (allocate t u R h.board) x y xs)
    (ar : Arena t u R x) (input : Prepared t u d₀ S₀ v s x r₀ q₀ pool e)
    (shadow : Shadow x (allocate t u R h.board) h)
    (small : ∀i∈h.board.beforeRows++h.board.beforeCols,i<physical u.n) :
    Prepared t u d₀ S₀ v s y r₀ q₀ pool e ∧ Shadow y (allocate t u R h.board) h := by
  let p:=allocate t u R h.board
  have region:=a.region
  have sp:=input.loaded.space
  have pos : 0<u.n:=Nat.lt_of_lt_of_le sp.legal.1 sp.legal.2
  have m : control t u.n+18≤p.T:=(PaintRoom region pos).1
  have l : p.T≤p.A:=by unfold p allocate layout endBox;dsimp only;omega
  have live := a.frame.live m l (region.bound ar) input.resident.buffer
  refine ⟨(a.frame.restore m sp).move input live,?_⟩
  intro i mem
  have hi:=small _ mem
  have sep : p.old+2*physical u.n≤p.B:=region.shadow.2
  change Cache.raw y p.old i=_
  rw [Cache.raw,Deck.value,a.frame.val _ (.inl (by change _<p.B;omega)),
    a.frame.val _ (.inl (by change _<p.B;omega))]
  exact shadow _ mem

theorem opened (ok : h.Contact sc u) (ar : Arena t u R x)
    (input : Prepared t u d₀ S₀ v s x r₀ q₀ pool e)
    (desk : q₀.desk=h.front.desk) (perm : xs.Perm (h.board.X++h.board.Y))
    (rec : Dossier copy t u h R x xs) (base : control t u.n+17≤R)
    (shadow : Shadow x (allocate t u R h.board) h) (pc : Nat) :
    ∃y,Runs sc u (pre t copy) x y (preFee u.n) ∧
      Built t u R h (allocate t u R h.board) x (jump y pc) xs ∧
      Prepared t u d₀ S₀ v s (jump y pc) r₀ q₀ pool e ∧
      Shadow (jump y pc) (allocate t u R h.board) h := by
  obtain ⟨le,short,axis⟩:=bounds ok input desk perm
  have f:=input.resident.buffer.live.factors
  obtain ⟨y,p,b⟩:=run ok input.loaded.space ar f.dim f.inner rec perm le short base
  exact ⟨y,p,b.moved pc,(b.moved pc).ready ar input shadow axis⟩

#print axioms opened

end Ink

end Yard
end Trim
end PortGauge
