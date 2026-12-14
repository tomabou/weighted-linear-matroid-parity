import PortRoleAddress
import PortClockPositive

/-! Initialize all role words from the actual permanent side records
after either first-discovery branch; no supplied role table or count. -/
namespace PortRole
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Replay (Untouched hop jumped hopRun)
open TensorBlocks (Table)
open PortRoster (Roster Encoded Layout)
open PortClockShift (code)
open PortScanArena (Arena Protected)
open PortFreshBank (Space)
open StencilPort (header)
open ParityGuard (Role)
open ForestLine.Executable (Book Desk Frontline)
set_option maxHeartbeats 1500000
set_option maxRecDepth 6400
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z w v : Ctrl F P} {u : Input F P} {t : Table}
  {N T n R i j k b l p q : Nat} {s : Book P} {a : Desk F P} {f : Frontline F P}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {r : Roster}
open PortRecordStart (classAt decode original)
open PortScanTariff (packet)

def seed (t : Table) := address t ;;ₚ decode

theorem space (h : Arena t u R x) (wide : 128≤header t) :
    103≤extent t u ∧ extent t u+physical u.n≤R ∧ 128≤R := by
  have o := PortScanArena.order t u
  have e := PortScanArena.below t u
  have p := h.above
  omega

theorem seedRun (sc : Scalars P) (wide : 128≤header t) (sp : Space t u x)
    (arena : Arena t u R x) (dim : x.index 1=physical u.n) (sides : Encoded t u r x) :
    ∃ y, Runs sc u (seed t) x y (458*physical u.n+72) ∧ Safe u.n R x y ∧
      ∀ j,j<physical u.n → y.index (bank u.n R+j)=classAt r j := by
  obtain ⟨v,k,m⟩ := addressRun sc wide sp arena dim
  have room := space arena wide
  have a : physical u.n=2*(32*u.n) := by unfold physical;omega
  have read (j : Nat) (l : j<2*(32*u.n)) : v.index (extent t u+j)=(r j).code :=
    (m.keep _ (by omega)).trans (sides _ (by omega))
  obtain ⟨y,c,g⟩ := upper sc u m.dest m.sides (m.count.trans a) room.1
    (by unfold bank;omega) read
  refine ⟨y,(k.seq c).mono (by omega),⟨?_,g.frame.val.trans m.val,
    g.frame.field.trans m.field,g.frame.res.trans m.res⟩,fun j l=>g.done j (by omega)⟩
  intro i lo hi
  exact (g.frame.keep _ (by omega) (by omega)).trans (m.keep i lo)

variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {D : Job F P} {cost : Cmd}
  {prior : PortRosterBootPC.Ready t cost D x} {δ : ParityPrice.Lex P} {trees : PortRecordBank.Trees}

open PortLaunch (desk)
open PortZero (pulse axisDesk)
open PortClockShift (Renew)
open PortLaneColdLaunch (Init)

theorem initialWords (prior : PortRosterBootPC.Ready t cost D x)
    (words : ∀ j,j<D.N → y.index (bank D.u.n R+j)=classAt (original D) j) :
    Words D.u.n R y (axisDesk t D x) := by
  intro i m
  have small := PortClockShift.allLabels prior i (prior.toSorted.sample.perm.symm.subset m)
  rw [words i (by unfold Job.N;omega)]
  exact PortClockShift.clockCode prior i small

theorem direct (h : Init (2*D.N) prior y trees) (wide : 128≤header t) :
    ∃ w, Runs D.sc D.u (seed t) y w (458*D.N+72) ∧
      Safe D.u.n (x.index 2) y w ∧ Words D.u.n (x.index 2) w (axisDesk t D x) := by
  have z := h.1.chart.charged
  obtain ⟨w,r,g,u⟩ := seedRun D.sc wide z.loaded.space h.1.arena
    z.resident.buffer.live.factors.dim z.resident.data
  exact ⟨w,r,g,initialWords prior u⟩

theorem shifted (h : Renew prior δ y trees) (wide : 128≤header t) :
    ∃ w, Runs D.sc D.u (seed t) y w (458*D.N+72) ∧
      Safe D.u.n (x.index 2) y w ∧ Words D.u.n (x.index 2) w (pulse prior δ) := by
  obtain ⟨w,r,g,u⟩ := seedRun D.sc wide h.active.loaded.space h.arena h.dim h.active.resident.data
  have word := initialWords prior u
  exact ⟨w,r,g,fun i m => word i m⟩

#print axioms space
#print axioms seedRun
#print axioms initialWords
#print axioms direct
#print axioms shifted

end PortRole
