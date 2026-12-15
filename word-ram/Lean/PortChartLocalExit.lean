import PortChartOddExit
import PortChartBound

/-! A local stop rule for the actual output code. Restricting the Signed prices to a live shelf is sufficient; zero-priced cuts need no parity postcondition. No feasible answer, known objective or terminal proof object is assumed. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j k l r c a b : Nat}


namespace Exit
open ParityDefect (defect)
open ParityPivotDual (col)
open TensorBlocks (Table)
open PortRelease (Archive)
variable {J : Type} {B N D E : List Nat} {M K : Nat → Nat → F}
    {S : J → Nat → Bool} {cs : List J} {q : J → Lex P} {p : Nat → Lex P}
    {t : Table} {d : Bid}

/-- A single logical endpoint occupies two words of the signed value bank. -/
def atRAM (u : Input F P) (x : Ctrl F P) (i : Nat) : Lex P :=
  ⟨x.value (16+64*u.n+2*i), x.value (16+64*u.n+2*i+1)⟩

structure Feasible (sc : Scalars P) (u : Input F P) (B N D E : List Nat)
    (M K : Nat → Nat → F) (S : J → Nat → Bool) (q : J → Lex P) (cs : List J)
    (p : Nat → Lex P) : Prop where
  shelf : Shelf u B N D E M K
  charges : Charges sc u B N D E S q cs p
  nn : ∀ i∈cs, 0≤q i
  bound : ∀ i j, M i j≠0 → sep S q cs i j≤p i+p j

variable [Std.IsLinearOrder P]

theorem Feasible.ready {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
    (h : Feasible sc u B N D E M K S q cs p) (even : u.m%2=0)
    (done : defect B (Exit.graph u)=0) (saved : Archive a.tab u d B x)
    (ret : Nat) (front gap : Program)
    (pc : x.pc=addr (PortRelease.before a ret front gap)) (empty : x.result=[])
    (dim : x.index (StencilPort.header a.tab)=64*u.n) :
    PortTrueExit.Ready a ret front gap sc u x :=
  ⟨pc,empty,dim,d,B,J,saved,⟨witness even h.shelf h.charges h.nn h.bound done⟩⟩

variable [LT P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem Feasible.run (h : Feasible sc u B N D E M K S q cs p)
    (l : u.Legal) (even : u.m%2=0) (done : defect B (Exit.graph u)=0)
    (saved : Archive t u d B x) (before after : Program) (pc : x.pc=addr before)
    (empty : x.result=[]) (dim : x.index (StencilPort.header t)=64*u.n) :
    ∃ j o, ParitySquare.Walk (PortController.step (commit t before after) sc u) x j o ∧
      j≤4012*u.n ∧ u.right o ∧ Branches u B o :=
  terminalRun t before after sc l even saved.metadata dim empty pc saved.flags
    (witness even h.shelf h.charges h.nn h.bound done)

end Exit

namespace Logical
open Exit
open ParityDefect (defect)
open ParityPivotDual (col)
variable {s : FiveStore.Store F} {Q : ParityInit.Table Nat F} {t : TensorBlocks.Table}
    {d : Bid} {S : Labels} {p : Nat → Lex P}

omit [IntModule P] [LE P] [DecidableLE P] in
theorem Bound.flatShelf (h : Bound t u d s S Q x) (even : u.m%2=0) :
    Shelf u Q.B Q.N [] [] Q.M (fun _ _=>0) := by
  have v := h.image.valid
  have part := v.part
  rw [←fullLabels u even] at part
  refine ⟨part,v.basis,v.rep,?_,rfl⟩
  simp only [List.append_nil]
  exact v.part.nodup_iff.mp h.image.nd

theorem Bound.flat (h : Bound t u d s S Q x) (even : u.m%2=0)
    (pairs : ∀ e∈Exit.graph u,col Q.B p e.1+col Q.B p e.2=tagged sc u e)
    (bound : ∀ i j,Q.M i j≠0 → 0≤p i+p j) :
    Feasible sc u Q.B Q.N [] [] Q.M (fun _ _=>0) (fun (_ : Nat) _=>false) (fun _=>0) [] p := by
  exact ⟨h.flatShelf even,⟨by simpa only [List.append_nil] using pairs,
    fun _ contra=>by contradiction,fun _ contra=>by contradiction,rfl⟩,fun _ contra=>by contradiction,bound⟩

variable [Std.IsLinearOrder P]

theorem Bound.stopFlat {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
    (h : Bound a.tab u d s S Q x) (even : u.m%2=0)
    (pairs : ∀ e∈Exit.graph u,col Q.B p e.1+col Q.B p e.2=tagged sc u e)
    (bound : ∀ i j,Q.M i j≠0 → 0≤p i+p j)
    (done : defect Q.B (Exit.graph u)=0) (ret : Nat) (front gap : Program)
    (pc : x.pc=addr (PortRelease.before a ret front gap)) (empty : x.result=[]) :
    PortTrueExit.Ready a ret front gap sc u x :=
  (h.flat even pairs bound).ready even done h.archive ret front gap pc empty h.buffer.live.dim

#print axioms Bound.stopFlat
#print axioms Exit.Feasible.ready
#print axioms Exit.Feasible.run
end Logical
end PortChart
