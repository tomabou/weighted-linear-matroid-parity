import BoardScope
import ForestDeterministic
/-! Read the normalized chart, axis assignment, dummy coefficients,
signed prices and cut predicates from the executable proposal itself.
No choice of a post-collision inverse or old matching is made here. -/
namespace BoardRead
open Lean.Grind ParityCode ParityBud ParityBridge ParityCollision ParityPad ParityPrice
  ParityInvariant ForestLine.Executable BoardOrigin BoardScope RebuildGeometry
  RebuildLive RebuildMachine RebuildRep RebuildSupport SinglePortState

variable {F P : Type} {u : Input F P}
def pairMap (a : Proposal F P) (k : Nat) := ((a.active k).row,(a.active k).col)
def labels (a : Proposal F P) := a.old ++ a.new

def Chart (u : Input F P) (a : Proposal F (Lex P)) :=
  (labels a).Nodup ∧
  (ends (lines u) ++ ends ((labels a).map (pairMap a))).Nodup ∧
  (∀ k ∈ labels a, ∀ e ∈ lines u, a.zones k e.1 = a.zones k e.2) ∧
  (∀ k ∈ labels a, ∀ j ∈ labels a,
    a.zones k (pairMap a j).1 ≠ a.zones k (pairMap a j).2 ↔ k = j) ∧
  a.cs.Nodup ∧ ∀ k ∈ labels a, k ∈ a.cs

instance (u : Input F P) (a : Proposal F (Lex P)) : Decidable (Chart u a) := by
  unfold Chart; infer_instance

variable {a : Proposal F (Lex P)}
def world (h : Chart u a) : World :=
  ⟨lines u,a.zones,labels a,pairMap a,h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] {sc : Scalars P} {B D : List Nat}

def board (h : Chart u a) : RebuildLive.State F (Lex P) :=
  ⟨world h,a.cs,a.table,⟨a.signed,a.p⟩,h.2.2.2.2.1,fun _ m => h.2.2.2.2.2 _ m⟩

def read (u : Input F P) (a : Proposal F (Lex P)) : Option (RebuildLive.State F (Lex P)) :=
  if h : Chart u a then some (board h) else none

theorem shape (h : Proposal.Admitted u sc a) : Chart u a := by
  obtain ⟨B,D,z,rfl,b,t⟩ := h
  let w := SinglePortFootprint.world z (ParityInvariantPrice.summary t.ledger).1 t.cuts
  exact ⟨w.unique,w.labels,w.real,w.own,t.cuts.nd,fun _ m => ParityInvariantCuts.stored z m⟩

variable [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]

omit [LT P] [Std.LawfulOrderLT P] in
theorem equals {z : Collision u B D (Lex P)} (tr : Trace u sc (drop P) z)
    (w : ParityInvariantCarry.Follow u sc (drop P) z) (c : Chart u (Proposal.extract z)) :
    board c = state tr (Proposal.deterministic z w) := by
  have t := (Proposal.determinism z w).2.2.2.2.1
  unfold board
  rw [←t]
  rfl

omit [LT P] [Std.LawfulOrderLT P] in
theorem loaded (h : Concrete u sc a) :
    let b := board (shape (admitted h))
    read u a = some b ∧ Active b a.new ∧
    Basis (matrix u) u.rows a.B' ∧ BT1 b (matrix u) u.rows a.B' a.N' a.fit ∧
    Axis b a.B' a.N' ∧
    (∀ e ∈ lines u, (drop P).map (ParityInvariantPrice.amount a.B' b.p.a e) =
      ParityInvariantPrice.target u sc e) ∧
    (∀ J ∈ a.new, RebuildFamily.Known b J) ∧
    (∀ J ∈ a.new, 0 < b.p.q J) ∧
    a.new.Pairwise (fun i j => ¬ParityConnectGate.Below b.w.S j i) ∧
    LocalDiscover.Numbered b.w := by
  have c := shape (admitted h)
  have run : read u a = some (board c) := by rw [read,dite_eq_left c]
  obtain ⟨B,D,z,rfl,b,t,p⟩ := h
  obtain ⟨w⟩ := ParityInvariantCarry.next t b
  let w' := Proposal.deterministic z w
  refine ⟨run,?_⟩

  rw [equals t w]
  exact ⟨activation t w' p,w'.basis,SinglePortExecution.beginRep t w',
    SinglePortExecution.beginAxis t w',w'.df1,fun _ m => covered t w' p m,
    fun _ m => ((z.slots.select _).mp m).2.1,z.slots.newOrder,SinglePortLines.numbered _⟩

#print axioms shape
#print axioms equals
#print axioms loaded

end BoardRead
