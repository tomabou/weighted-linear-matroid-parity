import ForestGateRead
import ForestExchange

/-! Concrete board of a cross-root augmentation. The data object below
does not contain proofs, abstract charts, or a matching oracle. It
records all arrays needed *before* copying and block pivoting. -/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityBud ParityGuard ForestLine.Executable ParityExplore ParityBridge ParityLayout
  ParityPriceMotion ParityConnectGate ParityPeelPass ParitySenderTrack ParitySenderPair
  ParityPeelMixed
variable {F P Q : Type} {u : Input F P}

namespace Executable

structure Proposal (F Q : Type) where
  B : List Nat
  N : List Nat
  B' : List Nat
  N' : List Nat
  D : List Nat
  E : List Nat
  U : List Nat
  W : List Nat
  H : List Nat
  R : List Nat
  Z : List Nat
  old : List Nat
  new : List Nat
  gate : Nat → Gate Nat
  M : Nat → Nat → F
  K : Nat → Nat → F
  zones : Nat → Nat → Bool
  cs : List Nat
  a : Nat → Q
  p : Nat → Q

namespace Proposal
variable (d : Proposal F Q)

def X := d.R ++ d.U
def Y := d.Z ++ d.W
def beforeRows := d.B ++ (d.D ++ d.U)
def beforeCols := d.N ++ (d.E ++ d.W)
def oldGates := d.old.map d.gate
def newGates := ParityConnect.reserved d.zones d.gate d.X d.Y d.new
def gates := d.oldGates ++ d.newGates
def active := ParityConnectSlots.prepare d.zones d.gate d.X d.Y
def T := d.newGates.map Gate.row
def C := d.newGates.map Gate.col
def rows := d.B' ++ (d.D ++ d.T)
def cols := d.N' ++ (d.E ++ d.C)
def src := d.beforeRows ++ d.C
def target := d.rows ++ d.W
def tags (m : Nat → Nat) := ParitySelect.tags d.X m d.newGates
def amount [IntModule Q] := sep d.zones d.p d.cs

def installed [Field F] (m : Nat → Nat) :=
  ParityInstall.build (d.tags m) m d.M d.newGates

def output [Field F] (G : Nat → Nat → F) :=
  ParityPeelPass.run (current d.B' d.N' d.D d.E d.T d.C G)
    (program d.oldGates d.newGates)

def prices [IntModule Q] (h : Nat → Q) :=
  ParityDecode.signed d.rows (ParityPivotDual.col d.src h)

def extract [Field F] [DecidableEq F] [IntModule Q] [LE Q] [LT Q] [DecidableEq Q]
    {B B' : List Nat} (z : ParityCollision.Collision u B B' Q) : Proposal F Q :=
  ⟨B,z.N,B',z.N',z.D,z.E,z.U,z.W,z.H,z.R,z.Z,z.old,z.new,z.gate,
   z.M,z.K,z.dual.S,z.dual.cs,z.dual.h,z.dual.q⟩

end Proposal

variable [IntModule P] [DecidableEq P] [LE P] [DecidableLE P] [Field F] [DecidableEq F]

def Ticket.proposal (e : Ticket F P) (u : Input F P) (i j : Nat) : Proposal F (Lex P) :=
  let c := select u e.z
  let L := e.itinerary u i j
  let d := c.slots u e.t
  ⟨e.t.B,e.t.N,e.augmented u i j,e.remainder u i j,
   ParityBare.stay (dr d) L,ParityBare.stay (dc d) L,
   ParityBare.take (dr d) L,ParityBare.take (dc d) L,
   ParityBare.stay e.t.B L,ParityBare.take e.t.B L,ParityBare.take e.t.N L,
   e.old u i j,e.fresh u i j,e.gate u i j,c.table u e.t e.z,c.inverse u e.t e.z,
   c.zonesExec u,e.keys u,e.b.state.a,e.b.state.p⟩

end Executable

namespace Executive.Packet
variable [IntModule P] [DecidableEq P] [LE P] [DecidableLE P] [Field F] [DecidableEq F]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} (a : Packet u sc) {i j : Nat} (f : meet a.p = some (i,j))
  (diff : root a.p.units i ≠ root a.p.units j)

theorem exactProposal : a.raw.proposal u i j = Proposal.extract (a.exchange f diff) := by
  simp only [Ticket.proposal,←a.basisRead f,←a.remainderRead f,←a.itineraryRead f,
    a.read.slots,a.readOld f,a.readFresh f,a.readGate f,a.read.table,a.q.zoneRead a.read,a.readKeys]
  rfl

#print axioms exactProposal
end Executive.Packet
end ForestLine
