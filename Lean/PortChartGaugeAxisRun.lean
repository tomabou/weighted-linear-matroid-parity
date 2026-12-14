import PortChartGaugeAxisMath

/-! Generate both entire raw active sides between masked gate construction and preinstallation. The sole order assumption is a Board of old three-word strips; walk order is irrelevant. -/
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

open PortTwin.Masks (Account Laid)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}

theorem run (ok : h.Contact sc u) (legal : u.Legal) (p : Placement t u h.board p₀)
    (a : Account t u h p₀ x y xs)
    (order : Board t u R h.front.desk x)
    (ptr : x.index (control t u.n+16)=base u.n R)
    (lo : control t u.n+17≤base u.n R) (hi : output u.n R≤p₀.T)
    (perm : xs.Perm (h.board.X++h.board.Y)) (dim : y.index 1=physical u.n) :
    ∃ z,Runs sc u (cmd t) y z (fee u.n) ∧ Backup.Frame y z p₀.X p₀.V ∧
      Raw z p₀.X (rack h.board).axes := by
  have ord := p.order
  have g := p.lowerZone legal
  have q := queueAt legal t
  have floor := Reroll.controlFloor t u.n
  obtain ⟨board,root,_⟩ := a.streams order ptr lo hi
  have size := walkLength board perm
  have length := newLength ok a.laid
  obtain ⟨m,k,f,d⟩ := kickoffRun sc t u dim a.words root
  rw [a.len,p.queue] at d
  have unchanged (i : Nat) (l : 49≤i) : m.index i=y.index i :=
    f.ix i (by unfold Backup.fixed;omega) (by omega)
  have walk : Walk m (queueBase t u) xs :=
    ⟨rawMove (rawOfBlock a.data) (fun _ l _=>unchanged _ (by omega)),q.1,d.first,d.last⟩
  have post := a.laid.keep (y:=m) p (fun _ l _ _=>unchanged _ (by omega))
  have same := board.copy (y:=m) (fun _ l _=>unchanged _ (by omega))
  have new := (PortTwin.Masks.gatesLength h.board).2.1
  have e : p₀.E=p₀.J+7*h.board.newGates.length := by rw [new];exact p.last
  have cap := p.fit
  rw [List.length_append,Nat.mul_add] at cap
  have fresh := post.next.polish (A:=p₀.A) (by omega) (by omega) (by rw [new];omega)
  have stackAt := stack.unpack fresh
  rw [←e] at stackAt
  have v : Track t u R (queueBase t u) p₀.J p₀.E xs h.board.newGates m :=
    ⟨walk,by omega,size,board.pos,d.header,by omega,by omega,d.stop,d.endP,by omega,e,stackAt,length⟩
  obtain ⟨z,r,hz⟩ := v.both sc same d.output p.axes
  rw [twoEq ok perm] at hz
  rw [a.len] at k
  have last := p.limit
  refine ⟨z,(k.seq r).mono (finalFee u.n board.pos size),
    ⟨?_,hz.frame.field.trans f.field,hz.frame.val.trans f.value,hz.frame.result.trans f.result⟩,hz.raw⟩
  intro i h e
  have ix : Form.fixed i := by unfold Backup.fixed at h;unfold Form.fixed;omega
  exact (hz.frame.ix i ix (by omega)).trans (f.ix i h (by omega))

#print axioms run

end Axis
end Trim
end PortGauge
