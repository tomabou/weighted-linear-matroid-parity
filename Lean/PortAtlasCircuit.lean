import PortAtlasEcho
import PortArmStartup
/-! Ownership, role words, tags, the full state of the physical
buffer and queue survive the ordinary strict scan. -/
namespace PortAtlas
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortRecordBank (Trees)
open PortRecordStart (Banks output roles)
open PortFreshBank (Space)
open PortScanArena (Arena Protected)
open StencilRelink (Buffer)
open StencilStartup (directory)
open FiveBound (width)
open TensorBlocks (Table)
open StencilPort (header)
open PortLaunch.Records (base)
open ForestLine.Executable (Desk)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd}
open PortFreshBank (top)
open PortScanArena (mark)
open PortChart.Replay (Untouched hop jumped hopRun many manyRun)
variable {u : Input F P} {i j p q n m R : Nat}

open PortRole (Plan Rebuilt rebuild task)
open PortLaunch.Records (ptr Item)
open PortSeedPair (floor plant pad)
open PortScanTariff (packet)
open PortCold (Sealed)
variable {a : Desk F P} {prior : Request t price D x}
open PortLaneProofBill (orient)
open PortClockShift (snapshot snapshotRun pair)
variable {e : Nat×Nat} {v w : Ctrl F P}

open PortClip (Circuit Tags)
open ForestLine.Executable (Frontline)
open PortChart.Exit (Books)
open PortPulse (Archive)
open PortLedger (Record)
open BoardCalendar (Log)
open PortPivot (Bid)
open PortRoster (Roster)
variable {J : Type} {A : J→Nat→F} {rs : List J} {E xs : List Nat}
  {f : Frontline F P} {s : FiveStore.Store F} {d : Bid} {S : Labels}
  {r : Roster} {book : PortPrefix.Book F P} {rec : Record}
  {q₀ : Log F P} {ac : Archive} {w₀ : Books P} {sc : Scalars P}

theorem Copied.circuit (s₀ : Preserved t u R x y) (wide : 128≤header t)
    (room : vault t u+spanShadow u≤R)
    (h : Circuit t u R d S book s x r q₀ xs ac sc A rs E f w₀ rec) :
    Circuit t u R d S book s y r q₀ xs ac sc A rs E f w₀ rec := by
  have lo := PortScanArena.below t u
  have same (i : Nat) (m : mark u.n R≤i) : y.index i=x.index i :=
    s₀.keep _ (by unfold mark vault at *;omega) (by unfold mark at m;omega)
  have b := s₀.buffer wide h.arena room h.prepared.resident.buffer
  have g := s₀.mask wide
  exact ⟨g.prepared h.prepared b,g.session h.session b.live.dim,s₀.arena wide h.arena,
    h.owners.copy (fun _ l _=>same _ l),
    fun j l=>(same _ (by unfold PortArm.Donor.bank;omega)).trans (h.tags j l),
    h.complete,h.zero,h.names,h.phase,h.linked⟩

theorem Echo.circuit (g : Echo t D R x y) (wide : 128≤header t)
    (room : vault t D.u+spanShadow D.u≤R)
    (h : Circuit t D.u R d S book s x r q₀ xs ac sc A rs E f w₀ rec) :
    Circuit t D.u R d S book s y r q₀ xs ac sc A rs E f w₀ rec := by
  obtain ⟨z,a,k⟩ := g.saved
  have lo := PortScanArena.below t D.u
  apply (a.circuit wide room h).keep k.toProtected
  intro j l m
  have bound : j<mark D.u.n R+spanShadow D.u := by unfold spanShadow;omega
  rw [g.back j l bound,a.keep j (by unfold mark vault at *;omega) (by unfold mark at l;omega)]

#print axioms Echo.circuit
end PortAtlas
