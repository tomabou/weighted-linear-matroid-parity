import Packet
import ExtraLocal
import ParityResume

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Discharge the immediate-resume field. Dispatch starts on the certified
panel itself, without invoking a reinitialization oracle. Only the actions
taken *after* a hit have to be implemented, along with the other two
first-collision cases and the general local engine. -/
namespace Restart
open Lean.Grind ParityCode ParityPrice ParityGrowthSolve ParityBud
  ParityCollision ParityGuard ParityExplore ParityEncounter ParityGrowthFork
  ParityResume ParityHunt ParityBridge ParityDefect

variable {P F S T : Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
  [Field F] [DecidableEq F] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P}
  {I : S → Prop} {J : T → Prop}

structure Actions (u : Input F P) (sc : Scalars P) (S T : Type) where
  d : Engine F (Lex P) S T
  merge : ParityInit.Table Nat F → Result P → S
  rebuild : ParityInit.Table Nat F → Result P → S
  combine : Packet.Ticket u sc → Nat → Nat → T
  expose : Packet.Ticket u sc → Nat → Nat → T
  augment : Packet.Ticket u sc → Nat → Nat → S

variable (b : Actions u sc S T)

def add : ExtraEngine.Addon F (Lex P) S T (Packet.Ticket u sc) :=
  ⟨Packet.Ticket.p,b.combine,b.expose,b.augment⟩

noncomputable def driver : Driver F P (S ⊕ Packet.Ticket u sc) (T ⊕ Packet.Ticket u sc) where
  engine := ExtraEngine.lift b.d (add b)
  resume t z y := Packet.enter u sc (b.rebuild t z) t z y
  merge t z := .inl (b.merge t z)
  rebuild t z := .inl (b.rebuild t z)

/-- On the immediate branch, the fallback can never be used. The engine
starts on the exact panel selected by the ticket, with its checked edge. -/
theorem start {t : ParityInit.Table Nat F} {z : Result P} {y : ImmRun.Move F P}
    (h : Pending u sc t z) (m : immediate z = true) (e : ImmRun.perform u sc t z = some y)
    (c : ImmRun.Checked u sc h m y) :
    ∃ k : Packet.Ticket u sc, (driver b).resume t z y = .inr k ∧ k.t = t ∧ k.z = z ∧
      k.y = y ∧ (driver b).engine.view ((driver b).engine.start ((driver b).resume t z y)) = k.p ∧
      k.p.M = y.M ∧ k.p.dual.h = y.h ∧ k.p.dual.q = y.q ∧
      RawStep.inspect u t z y = some (k.i,k.j) ∧ Valid u k.p ∧
      (meet k.p = some (k.i,k.j) ∨ meet k.p = some (k.j,k.i) ∨
       (meet k.p = none ∧ (discover k.p = some (k.i,k.j) ∨ discover k.p = some (k.j,k.i)))) := by
  obtain ⟨k,ent,rfl,rfl,rfl⟩ := Packet.good u sc (b.rebuild t z) h m e c
  have eq : (driver b).resume k.t k.z k.y = .inr k := ent
  refine ⟨k,eq,rfl,rfl,rfl,by rw [eq]; rfl,k.hit.updated,k.hit.vert,k.hit.cut,
    k.queried,k.hit.valid,?_⟩
  rcases k.hit.branch with ⟨_,r|r⟩|⟨no,_,n⟩
  · exact .inl r
  · exact .inr (.inl r)
  · exact .inr (.inr ⟨no,k.hit.exactWeak n⟩)

structure Tasks (b : Actions u sc S T) (I : S → Prop) (J : T → Prop) where
  search : ParityNavigate.Local u sc (drop P) b.d I J
  edges : ExtraLocal.Edges u sc (drop P) b.d (add b) I J (fun k => k.hit.valid)
  merge : ∀ t z (h : Pending u sc t z), ParityRaw.common u z →
    ParityGrowthFork.immediate z = false →
    let p := ParityGrowthLift.panel u sc h.1 h.2.2.2
    ∀ i j xs ys, ParityGrowthFork.Cut p.units z.x z.y i j xs ys →
    (i = j ∨ (i ≠ j ∧ i/2 = j/2 ∧ ParityGrowth.source t.B (i/2) = true)) →
    (i = j → xs ≠ [] ∧ ys ≠ []) →
    b.d.read (b.merge t z) = t.B ∧ I (b.merge t z)
  rebuild : ∀ t z, Pending u sc t z → ¬ ParityRaw.common u z →
    0 < defect (ParityRaw.basis u z t) (lines u) →
    ∀ c : Collision u t.B (ParityRaw.basis u z t) (Lex P),
    ParityInvariant.Trace u sc (drop P) c →
    ParitySenderPair.path c.atlas c.x c.y = ParityRaw.route u z →
    ParityInvariantCarry.Follow u sc (drop P) c →
    b.d.read (b.rebuild t z) = ParityRaw.basis u z t ∧ I (b.rebuild t z)

def ready (q : Tasks b I J) :
    Continuation u sc (driver b) (ExtraEngine.more I) (ExtraEngine.more J) where
  search := ExtraLocal.extend q.search (fun k => k.hit.valid) Packet.active q.edges
  resume := by
    intro t z h m y e c
    obtain ⟨k,go,eq,_⟩ := start b h m e c
    rw [go]
    exact ⟨k.hit.basis.trans (congrArg ParityInit.Table.B eq),True.intro⟩
  merge := q.merge
  rebuild := q.rebuild

theorem correct (q : Tasks b I J) : ParityLoop.Solves u (ParityResume.solve u sc (driver b)) :=
  ParityResume.correct (ready b q)

#print axioms start
#print axioms correct
end Restart
