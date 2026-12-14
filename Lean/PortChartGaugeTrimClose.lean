import PortChartGaugeTrimInvoice
import PortChartGaugeBackupRead
import PortMaskExecute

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

structure Closed (t : Table) (u : Input F P) (d : Bid) (h : Harvest F P)
    (p : Region) (routes : Nat→List Nat) (z : Ctrl F P) (s₂ : Store F) : Prop where
  scene : Scene t u (Heritage.post h routes) (reserve h.board) p.M p.A z s₂ p.E []
  last : Last t u h p z
  linked : Backup.Linked (physical u.n) p z h.board
  banks : Banks t u d (initialLabels u h.board.B') z
  empty : z.result=[]
  few : 2*(h.board.old++h.board.new).length≤physical u.n

omit [DecidableLE P] in
theorem Last.relocate (m : Last t u h p₀ x) (pc : Nat) : Last t u h p₀ (jump x pc) := by
  have z := m.ctrl
  have f : Patch x (jump x pc) 0 0 := ⟨fun _ _ _=>rfl,rfl,rfl,rfl⟩
  exact ⟨m.place,m.room,⟨z.start,z.stop,z.old,z.mask,z.rows,z.cols,z.boundary,z.labels,
    z.colLabels,z.endLabels,z.signed,z.cache,z.queue⟩,m.old,
    rawMove m.raw (fun _ _ _=>rfl),m.book.keep f (Nat.zero_le _) (.inr (Nat.zero_le _)),
    m.addr.move (fun _ _ _=>rfl),m.signed⟩

omit [DecidableLE P] in
theorem Closed.relocate (m : Closed t u d₀ h p₀ routes x s) (pc : Nat) :
    Closed t u d₀ h p₀ routes (jump x pc) s := by
  have a := m.scene
  have b := m.banks
  exact ⟨⟨⟨a.gap.lo,a.gap.hi,a.gap.top⟩,a.live,a.size,a.matrix,trivial,⟨a.saved.cursor,a.saved.stop⟩⟩,
    m.last.relocate _,m.linked.move (fun _ _ _=>rfl),
    ⟨b.tracked.move (fun _ _=>rfl) (fun _ _=>rfl),b.manifest.move (fun _ _ _=>rfl),b.room⟩,
    m.empty,m.few⟩

variable [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}

theorem Closed.read (m : Closed t u d₀ h p₀ routes z s₂) (ok : h.Contact sc u) :
    Backup.mounted z (physical u.n) (reserve h.board) p₀.B (Backup.base (physical u.n) p₀)
      p₀.R (reserve h.board).cs.reverse :=
  Backup.readAll ok m.last m.linked

theorem close (a : Recipe .rect (2*l) (4*l+1)) (hc : Device.quota a≤c₀) (deg : Nat)
    (legal : u.Legal) (ok : h.Contact sc u) (busy : h.Busy u) (routes : Nat→List Nat)
    (q : Complete a.tab u d₀ (initialLabels u h.board.B) v s x r₀ h p₀.A p₀.J s₂ j xs₀ resume y)
    (p : Resident a.tab u h.board p₀ y) (linked : Backup.Linked (physical u.n) p₀ y h.board)
    (room : Backup.room (physical u.n) p₀ (h.board.old++h.board.new).length)
    (shadow : Shadow y p₀ h) :
    y.pc=resume ∧ ∃ z s₃, Runs sc u (postCmd a) y z (passFee a u.n c₀ deg) ∧
      Closed a.tab u d₀ h p₀ routes z s₃ := by
  obtain ⟨x₁,x₂,L,_,_,done,_⟩:=q.core
  obtain ⟨z,s₃,i,k,r,scene,last,b,empty,keep,edits,few⟩:=
    resumeRun a hc deg legal ok busy routes done p shadow
  refine ⟨done.returned.pc,z,s₃,r.mono ?_,scene,last,linked.move ?_,b,
    empty.trans done.returned.current.empty,few⟩
  · have hn := Nat.lt_of_lt_of_le legal.1 legal.2.1
    have f := few
    rw [List.length_append] at f
    refine paid a hn hc _ _ _ _ _ _ ?_ f (by omega)
    have m := legal.2.1
    unfold count physical Input.n at *
    omega
  intro i lo hi
  have l := p.place.axes
  unfold Backup.base at lo hi
  unfold Backup.room at room
  exact keep _ (by omega) (by omega)

#print axioms Closed.relocate
#print axioms close
end Trim
end PortGauge
