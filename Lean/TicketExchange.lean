import TicketBoard
import TicketTrace
import TicketPath
import TicketSize

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The full augmentation certificate on a refreshed ticket.
There are no given slot, path, matching, or progress certificates.
The real basis is computed from the meeting on the input panel. -/
namespace TicketExchange
open Lean.Grind ParityCode ParityExplore ParitySenderPair ParitySenderTrack
  ParityBud ParityBare ParityCollision ParityDefect ParityBridge ParityPad
  ParityPrice RoutePlan TicketAtlas
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P]
  [DecidableEq P] [DecidableLE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] {u : Input F P} {sc : Scalars P}
  (w : Packet.Ticket u sc)

def basis (i j : Nat) := swap w.p.B w.p.N (path w.p.atlas i j)

variable {i j : Nat} (f : meet w.p = some (i,j)) (diff : root w.p.units i ≠ root w.p.units j)

def exchange : Collision u w.p.B (basis w i j) (Lex P) := by
  let L := path w.p.atlas i j
  have h := ParitySenderScan.found _ _ (dis w.hit.valid) f
  refine ⟨w.p.N,swap w.p.N w.p.B L,d w.p L,e w.p L,r w.p L,c w.p L,stay w.p.B L,
    take w.p.B L,take w.p.N L,TicketBoard.old w i j,visited w.p L,TicketBoard.gate w i j,
    w.p.M,w.p.K,g w,units w,RouteDual.graph w.p (s w),atlas w,
    RouteDual.dual (TicketLocal.same w) (rows w.p L) (cols w.p L),TicketBoard.slots w f diff,
    i,j,w.p.pts,(TicketPath.found w (TicketLocal.same w) _ _).trans f,?_,
    TicketLocal.locality w,TicketLocal.marks w,TicketAtlas.real w,?_,
    w.hit.valid.part.subset,RoutePlan.represents w.hit.valid L⟩
  · rw [TicketPath.rootEq w h.1.2.1,TicketPath.rootEq w h.1.2.2]
    exact diff
  · rw [TicketPath.pathEq w h.1.2.1 h.1.2.2]
    exact partition w.hit.valid f diff

include f diff

theorem aligned : TicketTrace.Aligned w (exchange w f diff) := by
  have h := TicketSplit.recombine w f
  exact ⟨rfl,h.1,h.2,rfl,rfl,rfl,TicketLocal.same w⟩

theorem trace : ParityInvariant.Trace u sc (drop P) (exchange w f diff) :=
  TicketTrace.trace (aligned w f diff)

theorem path_eq :
    let z := exchange w f diff
    path z.atlas z.x z.y = path w.p.atlas i j := by
  have h := ParitySenderScan.found _ _ (dis w.hit.valid) f
  exact TicketPath.pathEq w h.1.2.1 h.1.2.2

theorem progress :
    let z := exchange w f diff
    After z ∧ Carried z ∧ Basis (matrix u) u.rows (basis w i j) ∧
      defect w.p.B (lines u) = defect (basis w i j) (lines u) + 2 ∧
      z.new.length ≤ 3 ∧ Nonempty (ParityInvariantCarry.Follow u sc (drop P) z) := by
  have b : Basis (matrix u) u.rows w.p.B := by rw [w.hit.basis]; exact w.h.1.basis
  have a := update (exchange w f diff) b
  have t := trace w f diff
  exact ⟨a.1,preserve _ b (ParityInvariant.guarded t),a.1.1,a.2.2,
    TicketSize.upper w f diff,ParityInvariantCarry.next t b⟩

#print axioms aligned
#print axioms trace
#print axioms path_eq
#print axioms progress
end TicketExchange
