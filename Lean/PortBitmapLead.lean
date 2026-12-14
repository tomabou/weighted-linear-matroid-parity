import PortBitmapCompact
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! One additional fixed prefix of the exact same PC site used by the
solver and the charged ambient pivot loop. There is no inserted jump. -/
namespace PortBitmapLead
open Lean.Grind PortBill ParityCode ParityRectRun StencilPivotCursor PortBitmap
open RollCode (Tape pack)
open RollKernel (Recipe)
open PortStencilNext (addr)
open FiveBound (width)
open FiveStore (Store)
open StencilRelink (Buffer)
open StencilPort (header)
open TensorBlocks (Table)

def front (t : Table) (p : Program) :=
  p ++ StencilCode.emit (PortBitmapCompact.cmd t) (addr p)

theorem pc (t : Table) (p : Program) :
    addr (front t p)=addr p+StencilCode.size (PortBitmapCompact.cmd t) :=
  PortPivotGuard.extPos p _

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {x : Tape F} {s : Store F} {k D r ptr : Nat} {R C : List Nat}
  (a : Recipe .rect (2*k) (4*k+1)) (reject done : Nat)
  (sc : Scalars P) (u : Input F P) (ctrl : Ctrl F P) (p back : Program)

theorem run (b : Buffer a.tab s (physical u.n) (width u.n) D x)
    (count : x.ix (key D (physical u.n)+3)=r) (le : r≤physical u.n)
    (whereAt : ptr=key D (physical u.n)+8+r)
    (room : ptr+2*physical u.n≤x.ix (header a.tab+1))
    (marked : Marked (physical u.n) ptr R C x) :
    ∃ y j, Segment (PortController.step
      (PortPivotLoop.body a reject done (PortPeelLead.front a.tab (front a.tab p)) back) sc u)
      (pack ctrl x (addr p)) (pack ctrl y (addr (front a.tab p))) j ∧
      j≤PortBitmapCompact.fee (physical u.n) ∧
      PortBitmapCompact.Output a.tab s (physical u.n) (width u.n) D ptr R C x y := by
  obtain ⟨y,r,o⟩ := PortBitmapCompact.run b count le whereAt room marked
  obtain ⟨tail,h⟩ := PortPeelLead.installed a reject done sc u (front a.tab p) back
  let endCode := PortPeelLead.code a.tab (addr (front a.tab p))++tail
  obtain ⟨j,g,l⟩ := PortPivotGuard.blockRun sc u ctrl p endCode r
  refine ⟨y,j,?_,l,o⟩
  rw [h]
  simpa only [PortPivotGuard.codeAt,PortPeelLead.front,front,PortPivotGuard.extend,endCode,
    List.append_assoc] using g

#print axioms pc
#print axioms run
end PortBitmapLead
