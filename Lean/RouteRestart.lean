import TicketTerminal

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
The controller calls the same resume routine. Only the action that hands
a cross-root ticket back to the ordinary search changes its proof interface.
The code computes the swap from the old table and the two raw parent walks.
The collision, price ledger, continuation data and progress are derived.
-/
namespace RouteRestart
open Lean.Grind ParityCode ParityPrice ParityGrowthSolve ParityBud ParityCollision
  ParityExplore ParityEncounter ParityResume ParityBridge ParityDefect ParitySenderTrack
  TicketExchange Restart
variable {P F S T : Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
  [Field F] [DecidableEq F] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] {sc : Scalars P} {u : Input F P}
  {I : S → Prop} {J : T → Prop}

theorem linked (w : Packet.Ticket u sc) {i j : Nat} (f : meet w.p = some (i,j))
    (diff : root w.p.units i ≠ root w.p.units j) :
    ParityNavigate.Linked w.p i j (exchange w f diff) :=
  ⟨rfl,rfl,path_eq w f diff,rfl,(RoutePlan.rows _ _).symm,(RoutePlan.cols _ _).symm,
   rfl,rfl,rfl,rfl,rfl,TicketLocal.same w⟩

structure Tasks (b : Actions u sc S T) (I : S → Prop) (J : T → Prop) where
  search : ParityNavigate.Local u sc (drop P) b.d I J
  moves : ExtraLocal.Common u b.d (add b) J
  store : ∀ w i j, meet w.p = some (i,j) → root w.p.units i ≠ root w.p.units j →
    b.d.read (b.augment w i j) = TicketRoute.basis u w.z w.t i j
  resume : ∀ w i j (f : meet w.p = some (i,j)) (diff : root w.p.units i ≠ root w.p.units j),
    ParityInvariantCarry.Follow u sc (drop P) (exchange w f diff) →
    0 < defect (basis w i j) (lines u) → I (b.augment w i j)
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

variable {b : Actions u sc S T} (q : Tasks b I J)

include q in
theorem edges : ExtraLocal.EdgesVia u sc (drop P) b.d (add b) I J (fun k => k.hit.valid) := by
  refine ⟨q.moves,?_⟩
  intro w _ _ i j f diff
  have h := ParitySenderScan.found _ _ (dis w.hit.valid) f
  have eq : b.d.read (b.augment w i j) = basis w i j :=
    (q.store w i j f diff).trans (TicketRoute.exactBasis w i j h.1.2.1 h.1.2.2).symm
  dsimp only [add]
  rw [eq]
  exact ⟨_,linked w f diff,trace w f diff,q.resume w i j f diff⟩

def ready :
    Continuation u sc (driver b) (ExtraEngine.more I) (ExtraEngine.more J) where
  search := ExtraLocal.extendVia q.search (fun k => k.hit.valid) Packet.active (edges q)
  resume := by
    intro t z h m y e c
    obtain ⟨k,go,eq,_⟩ := Restart.start b h m e c
    rw [go]
    exact ⟨k.hit.basis.trans (congrArg ParityInit.Table.B eq),True.intro⟩
  merge := q.merge
  rebuild := q.rebuild

include q in
theorem correct : ParityLoop.Solves u (ParityResume.solve u sc (driver b)) :=
  ParityResume.correct (ready q)

#print axioms linked
#print axioms edges
#print axioms correct
end RouteRestart
