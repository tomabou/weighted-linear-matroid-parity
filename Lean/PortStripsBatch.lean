import PortStripsRails
namespace PortStrips
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf)
open PortRoster (Roster)
open PortScanArena (Arena Protected mark)
open PortLaunch.Records (ptr)
open PortRole (bank Words)
open PortClockShift (code)
open ParityGuard (Role)
open PeelArray (Block)
set_option maxHeartbeats 2100000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {F P : Type} {x y z : Ctrl F P} {t : Table} {u : Input F P}
  {R n i j k p q l m : Nat} {xs ys : List Nat} {r : Roster} {a : Desk F P}
open PortOrder (Emit spare pick pickRun)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {φ : Role} {ρ : Nat → Role}

open PortOrder (Pass Track)
open PortZero (lanes Queue)

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

def streams := fill false .plus 49 ;;ₚ fill true .plus 50 ;;ₚ fill false .idle 51 ;;ₚ fill true .idle 52

theorem Window.batchRun (sc : Scalars P) (h : Window t u R a x)
    (init : x.index 73=output u.n R) (start : x.index 49=output u.n R) :
    ∃ y,Runs sc u streams x y (52*physical u.n+108) ∧ Track x y ∧
      Queue a (queueBase t u) y ∧ y.index 73≤stop u.n R := by
  have le : x.index 73+4*physical u.n≤bank u.n R := by
    rw [init];unfold output bank;omega
  have sum := PortZero.total a (queueBase t u)
  have size := h.bound
  obtain ⟨v,g,k⟩ := h.fillRun sc false .plus (by omega) (i:=49) (by decide)
  have kv := k.stop
  have hv := h.pass k (by omega)
  obtain ⟨w,b,c⟩ := hv.fillRun sc true .plus (by omega) (i:=50) (by decide)
  have cw := c.stop
  have hw := hv.pass c (by omega)
  obtain ⟨z,d,e⟩ := hw.fillRun sc false .idle (by omega) (i:=51) (by decide)
  have ez := e.stop
  have hz := hw.pass e (by omega)
  obtain ⟨y,l,r⟩ := hz.fillRun sc true .idle (by omega) (i:=52) (by decide)
  have m := k.placed (start.trans init.symm)
  have q := c.placed k.mark
  have f := e.placed c.mark
  have p := r.placed e.mark
  refine ⟨y,(g.seq (b.seq (d.seq l))).mono (by omega),
    k.track.trans (c.track.trans (e.track.trans r.track)),
    ⟨(((m.copy c (by decide)).copy e (by decide)).copy r (by decide)).toListAt,
      ((q.copy e (by decide)).copy r (by decide)).toListAt,
      (f.copy r (by decide)).toListAt,p.toListAt⟩,?_⟩
  have := r.stop
  unfold output at init
  unfold stop
  omega

#print axioms Window.batchRun
end PortStrips
