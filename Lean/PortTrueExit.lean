import PortRelease
import PortChartTerminal

/-!
The terminal proof lives on the normalized (pair-sheared) matrix with
the actual lexicographically tagged prices. Its DF2 data are never
misinterpreted as a raw certificate. Projection removes the tags, passes
minimum parity bases through the shear, and then removes launch/penalty
pairs. The selected pair list comes only from the committed physical
membership flags.
-/
namespace PortTrueExit
open Lean.Grind PortBill PortResidual PortRelease
open RollKernel (Recipe)
open PortChart (chosen addr)
open PortPivot (normalized Bid)
open PortController (step selected tagged answer)
open SinglePortStart (ordinary units)
open StencilPort (header)
open ParityCode ParityRectRun

variable {k : Nat} {a : Recipe .rect (2*k) (4*k+1)} {ret : Nat} {front gap : Program}
  {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

def Witness (sc : Scalars P) (u : Input F P) (B : List Nat) (J : Type) :=
  TerminalOddCertificate.Proof (normalized u) u.rows (ordinary u ++ units u)
    (tagged sc u) (chosen u B) J

def Ready (a : Recipe .rect (2*k) (4*k+1)) (ret : Nat) (front gap : Program)
    (sc : Scalars P) (u : Input F P) (x : Ctrl F P) : Prop :=
  x.pc=addr (before a ret front gap) ∧ x.result=[] ∧ x.index (header a.tab)=physical u.n ∧
    ∃ (d : Bid) (B : List Nat) (J : Type), Archive a.tab u d B x ∧ Nonempty (Witness sc u B J)

theorem exits (tail : Program) (c deg : Nat) (legal : u.Legal) (even : u.m%2=0)
    (h : Ready a ret front gap sc u x) :
    ∃ y j, Segment (step (PortDispatchLedger.body a ret front (back a ret front gap tail)) sc u)
      x y j ∧ j≤period a c deg u.n ∧ PortDriverLink.ExitShape u y ∧
      u.right (answer u y.field (u.m/2)) := by
  obtain ⟨pc,empty,dim,d,B,J,g,⟨proof⟩⟩ := h
  obtain ⟨y,j,e,w,shape,out⟩ :=
    PortChart.commitRun a.tab (before a ret front gap) tail sc legal g.metadata dim empty pc g.flags
  have paid := PortWeightedCost.floor a c deg (Nat.lt_of_lt_of_le legal.1 legal.2.1)
  have sq := Nat.le_self_pow (by decide : 2≠0) u.n
  rw [installed]
  refine ⟨y,j,e,by omega,shape,?_⟩
  apply PortChart.chooseProof (J:=J) sc even
  rw [out]
  exact proof

theorem finish (tail : Program) (c deg : Nat) (legal : u.Legal) (even : u.m%2=0)
    (h : Ready a ret front gap sc u x) :
    ∃ j o, ParitySquare.Walk
      (step (PortDispatchLedger.body a ret front (back a ret front gap tail)) sc u) x j o ∧
      u.right o ∧ j ≤ period a c deg u.n+3*(u.m/2)+5*u.g+3 := by
  obtain ⟨y,j,e,w,h,right⟩ := exits tail c deg legal even h
  obtain ⟨t,size,emit⟩ := PortController.scans
    (PortDispatchLedger.body a ret front (back a ret front gap tail)) sc (u:=u) (x:=y) _
      h.pc h.count h.zero h.width h.empty
  exact ⟨_,_,chain e emit,right,by omega⟩

#print axioms exits
#print axioms finish
end PortTrueExit
