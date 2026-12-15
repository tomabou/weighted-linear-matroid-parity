import WordAuditPairRead
namespace WordAudit.Schur
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordRAM WordRAM.Native WordRAM.Native.Low32
open Chrono.Tint (Reads load)
open WordWide (lit)
open WordAudit.Pairs.Build (at8 Gets pickLive linkAt back countLit)
open Nest (Tabs)
open Chrono.Tint.Entry (Wired)
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {X:Frontline F P} {w:Books P}
  {k N b d i j:Nat} {name:Nat→Nat} {ρ:Env b} {h:Mem b} {e:Expr}


variable {M h' : Mem b} {x:Sheet F P} {t:WordAudit.Tick F P} {off:Nat}
open WordAudit (qtile)
open WordAudit.Pairs.Build (Aim Half)
open WordAudit.Pairs.Reply (Residue)
open Chrono (tracks)
open Chrono.Tint (number)
local notation "Q" => (qtile u x k)
local notation "X₀" => x.pre.line

theorem Present.shift (z:Present M N X₀ x.book k name) (a:Aim M X₀ name N)
    (r:Pairs.Realized sc u x k t) (fr:Pairs.Build.Frame M h)
    (half:Half M h N X₀ name Q off) (res:Residue h h' X₀ Q):
    Present h' N X₀ x.book k name:=by
  have sm:=a.lit
  have step (p:Nat) (l:Small b p) (j:Nat) (m:Small b j)
      (ok:p≠8 ∨ (j≠0 ∧ j≠9 ∧ j≠10 ∧ j≠26)) (i:Nat):
      get h' .gram p j i=get M .gram p j i:=
    (res.cells p l j m (by omega) i).trans (fr.block p l j m (by omega) i)
  have u:=z.tabs
  have tabs:Tabs h' N x.book:=by
    refine ⟨⟨?_,?_,?_⟩,u.sides,?_,?_⟩
    · intro j mj
      exact (step 2 (sm.down (by decide)) j (u.sm mj) (.inl (by decide)) 0).trans (u.all.first _ mj)
    · intro j mj
      exact (step 2 (sm.down (by decide)) j (u.sm mj) (.inl (by decide)) 1).trans (u.all.last _ mj)
    · intro j mj i mi
      exact (step 7 (sm.down (by decide)) j (u.sm mj) (.inl (by decide)) _).trans (u.all.bits _ mj _ mi)
    · exact (step 5 (sm.down (by decide)) 0 small_zero (.inl (by decide)) _).trans u.count
    intro i j hit
    exact (step 14 (sm.down (by decide)) 2 (sm.down (by decide)) (.inl (by decide)) _).trans
      (u.key i j hit)
  have p4:=step 8 (sm.down (by decide)) 4 (sm.down (by decide)) (by decide)
  refine ⟨(step 8 (sm.down (by decide)) 27 (sm.down (by decide)) (by decide) 0).trans z.key,
    tabs,⟨?_,?_,z.alive.room⟩,?_,?_,?_⟩
  · intro i si
    rw [p4];exact z.alive.toTable _ si
  · intro i plus
    unfold Chrono.Relay.parent Chrono.Relay.key
    rw [p4];exact z.alive.valid _ plus
  · intro i plus
    exact (step 8 (sm.down (by decide)) 19 (sm.down (by decide)) (by decide) _).trans (z.wired _ plus)
  · have on:=r.pre.state.mounted.st
    have dl:x.book.stalk k∈(X₀).desk.shelf.axes:=on.armed.ready.live.live (on.flag r.sites.mem r.sites.pay).2
    have miss:x.book.stalk k∉(Q).ports:=fun m=>(Pairs.Reply.on_port r m).2 rfl
    exact (res.cells 8 (sm.down (by decide)) 0 small_zero (by decide) _).trans
      ((half.other _ (a.live _ dl) (.inl miss)).trans z.block)
  intro i mi
  exact (step 8 (sm.down (by decide)) 13 (sm.down (by decide)) (by decide) _).trans (z.fwd _ mi)

#print axioms Present.shift
end WordAudit.Schur
