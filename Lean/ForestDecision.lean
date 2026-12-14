import ForestOriented
import ForestProposal

/-!
Executable distinct-root decision from the captured raw ticket. In a
terminal case this returns an actual optimum, with no checking oracle
or exponential fallback. The two nonterminal cases remain distinct:
a repeated contraction versus rebuilding after a successful exchange.
-/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ForestLine.Executable ParityExplore ParitySenderTrack ParitySenderPair
  ParityBridge ParityPad ParityDefect ParityCollision ParityLoop
variable {F P : Type} {u : Input F P}

namespace Executable
variable [IntModule P] [LE P] [DecidableLE P] [Field F] [DecidableEq F] [DecidableEq P]

def Ticket.together (e : Ticket F P) (u : Input F P) : Bool :=
  decide (e.ancestor u e.orientation.1 = e.ancestor u e.orientation.2)

def Ticket.board (e : Ticket F P) (u : Input F P) := e.proposal u e.orientation.1 e.orientation.2
def Ticket.swapped (e : Ticket F P) (u : Input F P) := e.augmented u e.orientation.1 e.orientation.2

inductive Phase (F P : Type) where
  | solved (a : Answer)
  | rebuild (t : ParityInit.Table Nat F) (z : Result P)
  | fold (e : Ticket F P)
  | reboard (e : Ticket F P)
  | failed

def decideNext (u : Input F P) (sc : Scalars P) : Phase F P :=
  match search u sc with
  | .solved a => .solved a
  | .rebuild t z => .rebuild t z
  | .collision e =>
    if e.together u then .fold e
    else if defect e.t.B (lines u) = 2 then .solved (result u sc (e.swapped u))
    else .reboard e
  | .failed => .failed

variable [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]

structure Crossed (u : Input F P) (sc : Scalars P) (e : Ticket F P) : Prop where
  base : Basis (matrix u) u.rows (e.swapped u)
  dropTwo : defect e.t.B (lines u) = defect (e.swapped u) (lines u) + 2
  real : ∃ z : Collision u e.t.B (e.swapped u) (Lex P),
    e.board u = Proposal.extract z ∧
    path z.atlas z.x z.y = e.itinerary u e.orientation.1 e.orientation.2 ∧
    ParityInvariant.Trace u sc (drop P) z ∧ After z ∧ Carried z ∧
    Nonempty (ParityInvariantCarry.Follow u sc (drop P) z)
  terminal : defect e.t.B (lines u) = 2 →
    Approved u (result u sc (e.swapped u)) ∧ u.right (result u sc (e.swapped u))

def outcome (u : Input F P) (sc : Scalars P) : Phase F P → Prop
  | .solved a => Approved u a ∧ u.right a
  | .rebuild t z => ParityEncounter.Report u sc (.rebuild t z)
  | .fold e => ParityEncounter.run u sc = .merge e.t e.z ∧
      Certified u sc e ∧ e.together u = true
  | .reboard e => ParityEncounter.run u sc = .merge e.t e.z ∧
      Certified u sc e ∧ e.together u = false ∧ 0 < defect (e.swapped u) (lines u) ∧
      Crossed u sc e
  | .failed => False

end Executable

variable [IntModule P] [LE P] [DecidableLE P] [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P}

namespace Executive.Packet
variable (k : Packet u sc)

theorem rootsAgree :
    k.raw.together u = true ↔ root k.p.units k.raw.orientation.1 =
      root k.p.units k.raw.orientation.2 := by
  rw [Ticket.together,decide_eq_true_eq,(k.rootsRead k.ordered).1,(k.rootsRead k.ordered).2]

theorem crossed (diff : k.raw.together u ≠ true) : Crossed u sc k.raw := by
  have d := mt k.rootsAgree.mpr diff
  have h := k.updates k.ordered d
  have b : Basis (matrix u) u.rows k.p.B := k.cert.pending.1.basis
  have z := k.archive k.ordered d
  constructor
  · rw [Ticket.swapped,←k.basisRead k.ordered]
    exact h.2.2.1
  · rw [Ticket.swapped,←k.basisRead k.ordered]
    exact h.2.2.2.1
  · rw [Ticket.swapped,←k.basisRead k.ordered]
    exact ⟨k.exchange k.ordered d,k.exactProposal k.ordered d,
      (k.linked k.ordered d).path.trans (k.itineraryRead k.ordered),z,h.1,h.2.1,h.2.2.2.2⟩
  intro two
  rw [Ticket.swapped,←k.basisRead k.ordered]
  obtain ⟨z',last⟩ := ParityInvariant.last z b two
  exact ParityLoop.exit sc (drop P) z' last b (Nat.add_right_cancel
    (h.2.2.2.1.symm.trans two))

#print axioms rootsAgree
#print axioms crossed

end Executive.Packet

namespace Executable

theorem decision (u : Input F P) (sc : Scalars P) : outcome u sc (decideNext u sc) := by
  have h := checked u sc
  rw [decideNext]
  cases e : search u sc with
  | collision entry =>
    rw [e] at h
    have cert : Certified u sc entry := h.2
    let k := Executive.Packet.build (mergeEven h.1) cert
    dsimp only
    split
    next same => exact ⟨h.1,cert,same⟩
    next diff =>
      have step : Crossed u sc entry := k.crossed diff
      split
      next two => exact step.terminal two
      next other =>
        have eq := step.dropTwo
        exact ⟨h.1,cert,Bool.eq_false_iff.mpr diff,by omega,step⟩
  | _ => rw [e] at h; exact h

theorem neverFailed (u : Input F P) (sc : Scalars P) : decideNext u sc ≠ .failed := by
  intro f
  have h := decision u sc
  rw [f] at h
  exact h

theorem decided {a : Answer} (ok : decideNext u sc = .solved a) : Approved u a ∧ u.right a := by
  have h := decision u sc
  rw [ok] at h
  exact h

#print axioms decision
#print axioms neverFailed
#print axioms decided

end Executable
end ForestLine
