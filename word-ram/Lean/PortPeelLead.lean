import PeelSeal
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Connection to the actual ambient pivot command. The caller supplies
the active raw row and column streams, not a matching or a pivot order.
The successful mathematical solve is used solely to name the post-state. -/
namespace PortPeelLead
open Lean.Grind PortBill ParityRectRun PeelImage StencilPivotCursor PortPivotGuard
open ParityCode (Input Program Ctrl Scalars)
open PortStencilNext (addr)
open RollCode (Tape pack)
open RollKernel (Recipe)
open TensorBlocks (Table)
open FiveStore (Store eval)
open FiveBound (width)
open StencilPivotQueue (Pairs)
open StencilRelink (Buffer)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {x : Tape F} {s : Store F} {t : Table} {N w k D ptr probes : Nat}
  {R C : List Nat} {f : Nat → Nat} {xs : Pairs}

section
variable (sc : Scalars P) (u : Input F P) (ctrl : Ctrl F P) (p back : Program)

set_option maxHeartbeats 1000000 in
theorem segment (b : Buffer t s N w D x) (cap : N≤64*w*w)
    (data : PortPeelABI.Input t N D ptr R C x) (slots : 5*R.length+1≤2*N)
    (nd : (R++C).Nodup) (unique : ParityNonzero.Only (eval s) R C f)
    (limit : ∀ i, i∈R++C → i<N) (found : PortForcedMatch.solve (eval s) R C=some (xs,probes)) :
    ∃ y j, Segment (ParityCode.code (p ++ code t p.length ++ back) sc u)
      (pack ctrl x p.length) (pack ctrl y (p.length+size t)) j ∧
      j≤fee t N w R.length ∧ PortPeelABI.Output t s N w D ptr xs x y := by
  have lo := data.low
  have hi := data.room
  have im : Image t s N w D ptr (PeelSolve.limit ptr R.length) x x (PeelImage.begin x) :=
    Image.init b (by omega) (by unfold PeelSolve.limit;omega)
  obtain ⟨state,r,len,out⟩ := PeelSolve.run data nd unique limit found
  let left := PeelMachine.emit t PeelSolve.cmd p.length
  let right := StencilCode.emit (PeelSeal.cmd t) (p.length+PeelMachine.size t PeelSolve.cmd)
  obtain ⟨z,i,a,l,o⟩ := PeelMachine.machine sc u ctrl p (right++back) r PeelSolve.checked im cap
  rw [←len] at o slots
  obtain ⟨y,g,v⟩ := PeelSeal.run o out lo slots
  obtain ⟨j,e,m⟩ := StencilCode.bounded sc u g ctrl (p++left) back
  simp only [left,List.length_append,PeelMachine.length,List.append_assoc,Nat.add_assoc] at e
  simp only [right,List.append_assoc] at a
  simp only [code,size,List.append_assoc]
  exact ⟨y,_,QuadDetCompiler.join a e,by unfold fee PeelSolve.steps PeelSeal.fee at *;omega,v⟩
end

variable (a : Recipe .rect (2*k) (4*k+1)) (reject done : Nat)
  (sc : Scalars P) (u : Input F P) (ctrl : Ctrl F P) (p back : Program)

theorem installed :
    ∃ tail, PortController.step (PortPivotLoop.body a reject done (front a.tab p) back) sc u =
      ParityCode.code (codeAt (front a.tab p) tail) sc u := by
  obtain ⟨tail,e⟩ := PortPivotLoop.installed a reject done sc u (front a.tab p) back
  rw [PortPivotGate.pre,extEq,PortPivotGate.screen,PortPivotGate.eqn,extEq] at e
  exact ⟨_,e⟩

theorem run (b : Buffer a.tab s (physical u.n) (width u.n) D x)
    (data : PortPeelABI.Input a.tab (physical u.n) D ptr R C x)
    (slots : 5*R.length+1≤2*physical u.n)
    (nd : (R++C).Nodup) (unique : ParityNonzero.Only (eval s) R C f)
    (limit : ∀ i, i∈R++C → i<physical u.n)
    (found : PortForcedMatch.solve (eval s) R C=some (xs,probes)) :
    ∃ y j, Segment (PortController.step (PortPivotLoop.body a reject done (front a.tab p) back) sc u)
      (pack ctrl x (addr p)) (pack ctrl y (addr (front a.tab p))) j ∧
      j≤fee a.tab (physical u.n) (width u.n) R.length ∧
      PortPeelABI.Output a.tab s (physical u.n) (width u.n) D ptr xs x y := by
  obtain ⟨tail,h⟩ := installed a reject done sc u p back
  obtain ⟨y,j,e,m,v⟩ := segment sc u ctrl (PortController.program []++p) tail b
    (PortDispatch.capacity u.n) data slots nd unique limit found
  rw [h,pc]
  refine ⟨y,j,?_,m,v⟩
  simpa only [codeAt,front,addr,List.length_append,List.append_assoc] using e

#print axioms segment
#print axioms installed
#print axioms run
end PortPeelLead
