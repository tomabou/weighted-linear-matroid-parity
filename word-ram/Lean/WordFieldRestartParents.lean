import WordGaugeEntryInit
import WordSalaryGather
import WordFieldReturnLayout

/-! Native start-of-round parent and gate reset. Geometry has already compacted
the active blocks; this reset reads their actual signed pin table. -/
namespace WordRAM.FieldCPU.Restart
open Lean.Grind WordRAM Ordinary Native ParityCode ForestLine.Executable PortChart.Exit
open PortChart.Exit.RoundState.Rotor
open WordRelative.Source (after Reach)
open WordOrbit.Address (axes)
open PortBill (physical)
open Low32.Chrono
open Low32.Chrono.Tint
open WordRAM.FieldCPU.ContactSeed.Returning (Fresh)
open WordBootAuxCPU (atPC)
set_option maxHeartbeats 900000
set_option maxRecDepth 9500
set_option linter.unusedSectionVars false

def parentReset : Cmd := .both Relay.restart Tint.Entry.clear

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u} {T : TensorBlocks.Table}
  {b f p R w K : Nat} {H : File b} {C : Codec F f} {I : InputROM b f}
  {σ : State b f} {prog : List Code}

theorem parents (legal : u.Legal) (reach : Reach T sc u (after c)) (fresh : Fresh sc u c H R w K)
    (table : Relay.Table H.main) (terms : atReg H.env .terms (physical u.n))
    (room : Small b p) (op : prog.getD p (.ordinary .abort)=.execute false parentReset) :
    ∃Y k, Run C I prog (atPC σ H p) (.step (atPC σ {H with main:=Y} (p+1))) k ∧
      k≤9+132*physical u.n ∧
      Relay.Live Y (physical u.n) (after c).line.desk.s ∧ Tint.Entry.Wired Y (after c).line.desk.s ∧
      (∃Z,WordRAM.Native.Low32.Chrono.Frame H.main Z 8 4 ∧ WordRAM.Native.Low32.Chrono.Frame Z Y 8 19) := by
  let D:=(after c).line.desk
  let N:=physical u.n
  have rd : Ready sc u (after c) := reach.authorized.1
  have seen : ∀i,D.s.g.role i=ParityGuard.Role.plus → WordRAM.Native.Low32.Chrono.Seen (number D) N (D.s.g.block i+1) := by
    intro i hp
    have mem : i∈D.shelf.axes:=rd.state.mounted.st.armed.ready.live.live hp
    refine ⟨i,(WordOrbit.Packed.high legal reach).2 i mem,?_⟩
    simp [number,mem]
  have cfg := fresh.openAt.constants
  obtain ⟨Z,r,f,l⟩:=Relay.freshStart cfg fresh.metadata.pins table terms (Relay.restarts c) seen
  have pins : tracks Z 0 N (number D) := Relay.across cfg fresh.metadata.pins f (by decide) (by decide)
  obtain ⟨Y,q,g,wire⟩:=Tint.Entry.init cfg terms pins (Tint.Entry.restarts c) seen
  have keep := g.gr 8 (cfg.space.down (by decide)) 4 (cfg.space.down (by decide)) (.inr (by decide))
  have live : Relay.Live Y N D.s := by
    refine ⟨fun i hi=>by rw [keep];exact l.toTable _ hi,?_,l.room⟩
    intro i mi;unfold Relay.parent Relay.key;rw [keep];exact l.valid i mi
  have e : Exec H.main H.env parentReset Y ((4+N*51)+(4+N*81)) := .both r q
  exact ⟨Y,_,.one (WordRAM.Native.Low32.Salary.Gather.putMem room op e),by unfold N;omega,live,wire,⟨Z,f,g⟩⟩

#print axioms parents
end WordRAM.FieldCPU.Restart
