import PortArmAwaken
import PortRoleCircuit

/-! First uniform post-discovery role image. Both the existing
clock branch and immediate branch reach the very same program. -/
namespace PortRole
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open TensorBlocks (Table)
open PortScanArena (Arena Protected mark)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
open PortClip (Risen AfterWake born risingDesk)
open PortPriorityWitness (Seen)
open PortLaunch.Records (ptr base)
open PortClockShift (code)
open PortScanTariff (packet)
open ParityPrice (Lex)
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v w orig : Ctrl F P} {t : Table}
  [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {D : Job F P} {cost : Cmd} {δ : Lex P} {prior : PortRosterBootPC.Ready t cost D orig}
  {i j R : Nat}

def boot (t : Table) := seed t ;;ₚ activate t

structure Powered (prior : PortRosterBootPC.Ready t cost D orig)
    (δ : Lex P) (x y : Ctrl F P) (i j : Nat) : Prop where
  frame : Safe D.u.n (orig.index 2) x y
  circuit : AfterWake prior δ y i j
  words : Words D.u.n (orig.index 2) y ((born prior δ).rising i j).desk
  pair : PortClockShift.pair y=(i,j)
  signed : Signed D y
  high : y.index 97=orig.index 2+24*D.N

theorem Powered.relocate (h : Powered prior δ x y i j) (done : Nat) :
    Powered prior δ x (jump y done) i j :=
  ⟨⟨h.frame.keep,h.frame.val,h.frame.field,h.frame.res⟩,
    h.circuit.keep ⟨fun _ _ _ _=>rfl,fun _ _=>rfl,fun _ _ _=>rfl,rfl⟩ (fun _ _ _=>rfl),
    fun i h' => h.words i h',h.pair,h.signed.move rfl,h.high⟩

theorem bootRun (h : Seen prior δ x i j) (r : Risen prior δ x y i j) (wide : 128≤header t) :
    ∃ z, Runs D.sc D.u (boot t) y z (910*D.N+150) ∧ Powered prior δ y z i j := by
  have a := r.circuit
  have l := (space a.arena wide).2.2
  obtain ⟨v,p,b,k⟩ := seedRun D.sc wide a.prepared.loaded.space a.arena
    a.prepared.resident.buffer.live.factors.dim a.prepared.resident.data
  have initial : Words D.u.n (orig.index 2) v (born prior δ).desk :=
    fun i m=>initialWords prior k i m
  have active := b.circuit wide a
  have high := h.prepared.loaded.stock.high
  rw [h.session.desk] at high
  have gate := congrArg Prod.snd ((b.step l).trans r.pair)
  obtain ⟨z,q,m,g⟩ := awake h.session.armed.ready (j:=j) (i:=i)
    rfl h.discover wide active.prepared.loaded.space active.arena
    active.prepared.resident.buffer.live.factors.dim gate high initial
  have f := b.join m
  refine ⟨z,(p.seq q).mono ?_,f,f.circuit wide a,g,(f.step l).trans r.pair,
    r.signed.move f.val,(f.keep 97 (by decide) (by unfold bank;omega)).trans r.high⟩
  unfold Job.N physical
  omega

#print axioms Powered.relocate
#print axioms bootRun

end PortRole
