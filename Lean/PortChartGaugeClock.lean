import PortChartGaugeReentry
import PortChartDocket
import PortChartExposureBorn
import PortChartWordHook

/-! An inner coordinate, visible or hidden, and its own tip receive identical depth-corrected shifts. Thus an entire cache of signed route words survives every clock pulse unchanged. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ForestLine.Executable.Desk (Response)
open ParityGuard (Closed)
open ParityDefect (single defect)
variable {s z y : Frontline F P} {u₁ u₂ : Books P} {response : Response}

namespace Reopen
open ParityConnectGate (Below Laminar)
open ForestLine.Executable (Roster)
variable {g : ForestLine.Executable.Shelf F}

namespace Gauge
open ForestLine.Executable (Shelf)
open ForestLine.CutShear (triangle shifted)
open ParityProjection (perform turn clears)
open ParityTight (sep_symm)
variable {routes : Nat→List Nat} {origin : Lex P} {x y : Nat}

namespace Stack
open ForestLine.Executable (Frontline)
open Sweeper (Pass Clear)
variable {xs : List Nat}

def Holds (sc : Scalars P) (u : Input F P) (s : Frontline F P) (w : Books P)
    (routes : Nat→List Nat) : Prop :=
  ∀k∈w.cs,Settled sc u s.desk.shelf w routes k

theorem docket (base : OpenPhase sc u s w) (cab : Cabinet s w) : Docket w :=
  ⟨cab.top,base.base.escrow.unique,base.base.escrow.own,base.base.escrow.due⟩

theorem clockDocket (base : OpenPhase sc u s w) (cab : Cabinet s w) (δ : Lex P) :
    Docket (w.tick s.desk s.mark δ) := by
  have d := docket base cab
  refine ⟨⟨d.shape.lam,d.shape.order⟩,d.nd,d.own,?_⟩
  intro l m
  have := d.due l m
  simp only [Books.tick]
  grind

omit [Field F] [DecidableEq F] [LE P] [DecidableLE P] in
theorem innerHeight (ports : Ports a mark w) (net : Network u a mark w)
    (mk : k∈w.cs) (m : mark (a.s.g.block (w.link k).1)=some d)
    (active : w.sets k i=true) (δ : Lex P) :
    H (w.tick a mark δ) i=H w i-move (a.s.g.role d) 0 δ := by
  let out := w.tick a mark δ
  have key : mark (a.s.g.block i)=some d := (congrArg mark (net.atKey mk active).symm).trans m
  have axis := net.loc.scope _ mk _ active
  have ne : i≠d := fun e=>Bool.false_ne_true (((net.marks _ _ key).2.2 _ mk).symm.trans (e ▸ active))
  obtain ⟨l,ml,mask,pay,rest⟩ := ports.owner net key δ
  have old : ∀j∈w.cs,j≠l→w.sets j i=true→out.q j=w.q j :=
    fun _ mj diff on=>rest _ mj diff (net.atKey mj on)
  have inL := (mask i axis).mpr ⟨rfl,ne⟩
  change w.p i+velocity a mark δ i-depth w.sets out.q w.cs i =
    w.p i-depth w.sets w.q w.cs i-_
  rw [Pulse.amount_depth,Pulse.amount_depth,Pulse.amount_one net.unique ml old pay,ite_eq_left inL]
  simp only [velocity,key,ite_eq_right ne]
  grind

theorem fixedPrice (base : OpenPhase sc u s w) (cab : Cabinet s w)
    (mk : k∈w.cs) (active : w.sets k i=true) (δ : Lex P) :
    H (w.tick s.desk s.mark δ) i-start (w.tick s.desk s.mark δ) k=H w i-start w k := by
  have d := docket base cab
  have net := base.base.escrow.toNetwork
  have ports := base.base.ports
  obtain ⟨r,owner⟩ := ports.cover k mk
  rw [←(clockDocket base cab δ).fromTip mk,←d.fromTip mk]
  change _-H (w.tick s.desk s.mark δ) (tip w k)=_
  rw [innerHeight ports net mk owner active,innerHeight ports net mk owner (d.both mk).1]
  grind

theorem clock (base : OpenPhase sc u s w) (cab : Cabinet s w) (p : Holds sc u s w routes)
    (δ : Lex P) : Holds sc u (s.shift δ) (w.tick s.desk s.mark δ) routes := by
  intro k m
  have old := p k m
  obtain ⟨n,live,normal,price⟩ := old.1.node
  refine ⟨⟨old.1.inner,old.1.occupied,n,live,normal,?_⟩,old.2⟩
  intro i on
  rw [fixedPrice base cab m (old.1.inner i ((live i).mp on)) δ]
  exact price i on

#print axioms clockDocket
#print axioms fixedPrice
#print axioms clock
end Stack
end Gauge
end Reopen
end Exit
end PortChart

