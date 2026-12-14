import PortChartGaugeYardPack

/-! Instantiating the physical filter at the live arena addresses, with no key-order, membership or price inputs outside the two represented tapes. -/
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

open PeelArray (Block)
variable {slot : Nat→Nat}

structure Dossier (copy : Bool) (t : Table) (u : Input F P) (h : Harvest F P)
    (R : Nat) (x : Ctrl F P) (ys : List Nat) : Prop where
  slots : ∃ slot,PortSignedCap.Pack x h.ledger h.front.desk h.front.mark u.n R slot ∧
    Caps x h.ledger slot (roof u.n R) (physical u.n) h.front.desk.vacant
  dormant : Dormant copy x h.ledger (roof u.n R) (physical u.n) h.front.desk.vacant (control t u.n)
  order : PortStrips.Board t u R h.front.desk x
  old : x.index (control t u.n+15)=R+282*physical u.n
  ptr : x.index (control t u.n+16)=PortStrips.base u.n R
  data : Block x.index (queueBase t u) ys
  len : x.index 22=ys.length

theorem floorQueue (sp : PortFreshBank.Space t u x) :
    49≤queueBase t u ∧ queueBase t u+physical u.n≤control t u.n := by
  have g:=PortTwin.Seed.floor t u
  have l:=Deck.floor t u.n
  have f:=low sp
  have p:=PortFreshBank.before t u
  have q : PortFreshBank.base t u≤PortFreshBank.top t u := by unfold PortFreshBank.top;omega
  omega

theorem Archive.counted
    (f : Archive x y w₀ (roof u.n R) (physical u.n) n
      (roof u.n R+4*physical u.n) (roof u.n R+10*physical u.n) rs cs)
    (a : Fixed t u R x) (l : 89≤roof u.n R) : Counted t u R rs.length cs.length y := by
  have e (i : Nat) (g : held i) (h : i<49) : y.index i=x.index i:=
    f.keep _ g (by omega) (by omega) (by omega)
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩,f.amount,f.middle,f.stop⟩
  · exact (e _ (by unfold held guard;decide) (by decide)).trans a.first
  · exact (e _ (by unfold held guard;decide) (by decide)).trans a.bills
  · exact (e _ (by unfold held guard;decide) (by decide)).trans a.axes
  · exact (e _ (by unfold held guard;decide) (by decide)).trans a.masks
  · exact (e _ (by unfold held guard;decide) (by decide)).trans a.queue
  · exact (e _ (by unfold held guard;decide) (by decide)).trans a.scratch
  · exact (e _ (by unfold held guard;decide) (by decide)).trans a.rank
  · exact (e _ (by unfold held guard;decide) (by decide)).trans a.pairs
  · exact (e _ (by unfold held guard;decide) (by decide)).trans a.target
  exact (e _ (by unfold held guard;decide) (by decide)).trans a.dim


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}


abbrev Filed (u : Input F P) (h : Harvest F P) (R : Nat) (x y : Ctrl F P) :=
  Archive x y h.ledger (roof u.n R) (physical u.n) h.front.desk.vacant
    (roof u.n R+4*physical u.n) (roof u.n R+10*physical u.n) h.board.old h.board.new

theorem present (ok : h.Contact sc u) (sp : PortFreshBank.Space t u x)
    (start : Same x y) (fix : Fixed t u R y)
    (rec : Dossier copy t u h R x ys) (perm : ys.Perm (h.board.X++h.board.Y))
    (le : ys.length≤physical u.n) (short : (rack h.board).axes.length≤physical u.n)
    (base : control t u.n+17≤R) :
    ∃z,Runs sc u (write copy) y z (writeFee (physical u.n) ys.length h.ledger.cs.length) ∧
      Filed u h R y z ∧ Counted t u R h.board.old.length h.board.new.length z := by
  have pos : 0<u.n:=Nat.lt_of_lt_of_le sp.legal.1 sp.legal.2
  have wide : 64≤physical u.n:=by unfold physical;omega
  have lowZ:=Reroll.controlFloor t u.n
  have bank : R+560*physical u.n≤roof u.n R:=(fitting ok sp.even base short pos).fixed
  have head : 89≤roof u.n R := by omega
  obtain ⟨lo,hi⟩:=floorQueue sp
  obtain ⟨slot,pack,ext⟩:=rec.slots
  have pull:=itemsOfPack pack ext
  have again : Items y h.ledger (roof u.n R) (physical u.n) h.front.desk.vacant
      (y.index 86) h.ledger.cs.reverse:=by
    rw [start.keep 86 (by unfold guard;decide)]
    exact pull.move (fun _ _ _=>start.keep _ (by unfold guard;omega)) (fun _ _=>congrFun start.val _)
  have halt : y.index 88=y.index 86+4*h.ledger.cs.reverse.length:=by
    rw [start.keep 86 (by unfold guard;decide),start.keep 88 (by unfold guard;decide),pack.deck.finish]
  have leg : Raw y (queueBase t u) ys :=
    rawMove (Axis.rawOfBlock rec.data) (fun _ _ _=>start.keep _ (by unfold guard;omega))
  have dorm := rec.dormant.keep (y:=y) lowZ (by omega)
    (fun _ _ _=>start.keep _ (by unfold guard;omega))
  obtain ⟨old,new,all⟩:=archiveOrder ok perm
  have sz:=enough ok sp.even short
  rw [all.length_eq] at sz
  obtain ⟨z,p,m⟩:=writeRun sc u dorm again halt head leg lo (by omega)
    fix.queue ((start.keep 22 (by unfold guard;decide)).trans rec.len) fix.dim fix.target
    lowZ (by omega) fix.first fix.bills fix.masks (by omega) (by omega)
    (by omega) (by unfold physical;omega) old new all
  exact ⟨z,p,m,m.counted fix head⟩

#print axioms present

end Ink

end Yard
end Trim
end PortGauge
