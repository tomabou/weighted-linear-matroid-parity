import PortAtlasMotion
import PortArmCircuit
/-! Stencil, history, orientation, role and shifted-price transport for
an arbitrary live ordinary panel. -/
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
open ParityPrice (Lex half)
open PortRole (bank bits armAt)
open PortClockShift (code shifted halve atHalf sweepRun delta cache)
open PortAtlasShift (role)
variable {δ : Lex P}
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

open PortScanArena (Masked)
open PortRecordStart (Payload)
theorem Turned.protect (g : Turned t D a δ x y) (wide : 128≤header t) (R : Nat) :
    Protected t D.u R x {y with value:=x.value} :=
  ⟨fun _ m _ _=>g.keep _ (by omega),fun _ _=>congrFun g.field _,fun _ _ _=>rfl,g.res⟩

theorem Turned.mask (g : Turned t D a δ x y) (wide : 128≤header t)
    (ar : Arena t D.u R x) : Masked t D.u x y := by
  have m := (g.protect wide R).mask ar
  exact ⟨m.alloc,m.keep,m.res⟩

theorem Turned.arena (g : Turned t D a δ x y) (wide : 128≤header t)
    (ar : Arena t D.u R x) : Arena t D.u R y := by
  have m := (g.protect wide R).arena ar
  exact ⟨m.above,m.safe,m.first,m.last⟩

theorem Turned.signed (g : Turned t D a δ x y) (h : Signed D x) : Signed D y := by
  have k := PortLaunch.Records.apart t D
  intro i m
  rw [g.val _ (by unfold Job.bank;omega) (by unfold Job.bank;omega)
    (.inl (by unfold Job.bank base;omega)),g.val _ (by unfold Job.bank;omega)
    (by unfold Job.bank;omega) (.inl (by unfold Job.bank base;omega))]
  exact h i m

theorem Turned.payload (g : Turned t D a δ x y)
    (h : Payload x (base t D) R (task D a)) :
    Payload y (base t D) R (shifted (task D a) δ) := by
  refine ⟨h.small,?_⟩
  intro j l
  have z := h.read j l
  have lo := (h.small j l).1
  refine ⟨(g.keep _ (by omega)).trans z.1,(g.keep _ (by omega)).trans z.2.1,?_⟩
  change PortIndexPacket.price y (ptr (base t D) j)=ParityGuard.move (a.s.g.role j) (a.s.g.h j) δ
  exact (g.changed j l).trans (congrArg (fun n=>ParityGuard.move _ n δ) z.2.2)

theorem Turned.plan (g : Turned t D f.desk δ x y) (wide : 128≤header t)
    (h : Plan t D R f.desk x) : Plan t D R (f.shift δ).desk y := by
  have m := g.mask wide h.arena
  have high := h.span wide
  refine ⟨g.arena wide h.arena,
    m.space h.space ((g.keep _ (by omega)).trans h.space.dim),
    (g.keep 1 (by decide)).trans h.dim,m.encoded h.sides,h.layout,?_,g.payload h.payload⟩
  intro i l
  rw [g.keep _ (by unfold bank;omega)]
  exact h.words i l

theorem Turned.circuit (g : Turned t D a δ x y) (wide : 128≤header t)
    (h : Circuit t D.u R d S book s x r q₀ xs ac sc A rs E f w₀ rec) :
    Circuit t D.u R d S book s y r q₀ xs ac sc A rs E f w₀ rec := by
  have b := (g.protect wide R).buffer h.arena h.prepared.resident.buffer
  have m := g.mask wide h.arena
  have lo := PortScanArena.below t D.u
  have e := h.arena.above
  have same (i : Nat) (l : mark D.u.n R≤i) : y.index i=x.index i :=
    g.keep _ (by unfold mark at l;omega)
  exact ⟨m.prepared h.prepared b,m.session h.session b.live.dim,g.arena wide h.arena,
    h.owners.copy (fun _ l _=>same _ l),
    fun j l=>(same _ (by unfold PortArm.Donor.bank;omega)).trans (h.tags j l),
    h.complete,h.zero,h.names,h.phase,h.linked⟩

#print axioms Turned.plan
#print axioms Turned.circuit
end PortAtlas
