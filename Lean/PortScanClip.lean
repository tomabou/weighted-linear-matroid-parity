import PortScanBank
import PortIndexFastCut

/-! Strict lower and upper cuts on a real bottom-up tree return the
same lane series as the reference geometry, including ties and the
uncapped branch. No tree-shape agreement is assumed. -/
namespace PortScanBank
open Lean.Grind PortScanTariff
open PortBill (physical)
open PortScanSort (levels padded)
open PortIndexPhysical (Resident)
open PortIndexLoop (Entered)
open FiveScanIndex (Tree Good Index depth extract items)
open TensorBlocks (Table)
open PortChart (Runs Cmd)
open ParityPrice (Lex)
open ParityCode

variable {n W d k cutoff : Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
open PortScanLane (build buildPaid cutPaid issuePaid)
open FiveScan (Task group stream)
open FiveScanFast (axis Stock Lane series start arranged trimmed seed contents Sorted)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] {sc : Scalars P} {u : Input F P}
  {z : Task Nat Nat (Lex P) F} {x y : Ctrl F P} {r s : Bool}

def clip (bounded : Bool) := if bounded then PortIndexCut.program else PortIndexLower.program

variable {b : Stock z}

theorem clipRun (sender : Nat) (plus : z.g.role sender=.plus)
    (list : items b.t=axis z r (!z.g.pos sender)) (tab : Table) (hn : 0<u.n)
    (size : z.xs.length≤physical u.n)
    (en : Entered cutoff k z.g.block b.t [] x)
    (alloc : x.index 60=cutoff) (top : x.index 93=x.index 87)
    (room : cutoff+8*depth b.t≤x.index 87)
    (lo : PortIndexThreshold.limit x= -z.g.h sender)
    (up : ∀ cap, z.cap=some cap → PortIndexBounds.cap x =
      (if r then cap else ParityPrice.half sc cap)-z.g.h sender)
    (keys : ∀ i∈items b.t, PortIndexPacket.price x i=z.g.h i) :
    ∃ y shift, ∃ d : Stock z, Runs sc u (clip z.cap.isSome) x y (6*packet tab u.n) ∧
      shift≤8*FiveScanFast.height z ∧ y.index 60=cutoff+shift ∧
      Resident (cutoff+shift) z.g.block y.index d.t (y.index 86) ∧
      series z (sender,d)=stream z (sender,group z r) := by
  have good := sorted list
  have ok := trimmed z sender r b good
  let d : Stock z := ⟨FiveScanFast.cut z sender r b,ok.1,ok.2.2⟩
  have goal : series z (sender,d)=stream z (sender,group z r) := by
    have h := exactSeries sender list
    simp only [start,plus,↓reduceIte] at h
    exact h
  have h := b.bound
  have lim : 157*depth b.t+14≤6*packet tab u.n :=
    cutPaid tab hn (Nat.le_refl _) (Nat.le_trans h (PortScanLane.height size))
  cases cap : z.cap with
  | some c =>
    obtain ⟨y,s,run,paid,ar,hit⟩ := PortIndexFastCut.run (sc:=sc) (u:=u)
      z sender r c en alloc top room cap lo (up _ cap) keys good b.good
    exact ⟨y,s,d,run.mono lim,by omega,ar,hit,goal⟩
  | none =>
    obtain ⟨y,s,run,paid,ar,hit⟩ := PortIndexFastCut.runNoCap (sc:=sc) (u:=u)
      z sender r en alloc top (by omega) cap lo keys good b.good
    exact ⟨y,s,d,run.mono (by omega),by omega,ar,hit,goal⟩

#print axioms clipRun
end PortScanBank
