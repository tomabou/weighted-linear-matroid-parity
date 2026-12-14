import PortWeighted
import PortChartPublish
import StencilPivotCursor

/-!
Keep the real, user-independent metadata and the even-endpoint flags
across every store call and every pivot queue cursor movement. At the
terminal control point the host owes only the current basis, its matched
certificate and an actual control PC, not an output routine or a guess
at the instruction cost of that routine.
-/
namespace PortRelease
open Lean.Grind PortBill PortPrefix PortResidual
open RollKernel (Recipe)
open TensorBlocks (Table)
open PortChart (Manifest Tagged archive flags tape chosen commit toExit addr)
open PortPivot (Bid)
open PortController (step)
open StencilPort (header)
open StencilStartup (directory)
open StencilPivotCursor (Stable key)
open ParityPriceDigits (count)
open ParityCode ParityRectRun

variable {k : Nat} {a : Recipe .rect (2*k) (4*k+1)} {t : Table} {reject ret c deg : Nat}
  {front gap tail : Program} {F P : Type} {u : Input F P}
  {x y : Ctrl F P} {d : Bid} {B : List Nat}

structure Archive (t : Table) (u : Input F P) (d : Bid) (B : List Nat)
    (x : Ctrl F P) : Prop where
  metadata : Manifest t u d x
  flags : Tagged t u B x
  room : PortChart.flags t u.n+count u≤x.index (header t+1)

theorem Archive.persist (a : Archive t u d B x)
    (s : Stable t (physical u.n) (directory t u.n) (tape x) (tape y)) : Archive t u d B y := by
  have low : key (directory t u.n) (physical u.n) < archive t u.n := by
    rw [PortChart.archiveDir]; unfold key physical;omega
  have off : PortChart.flags t u.n=archive t u.n+6 := rfl
  have hi := a.room
  exact ⟨a.metadata.move (fun i lo edge => s.free i (by omega)
      (by change i<x.index (header t+1);omega)),
    a.flags.move (fun i edge => s.free _ (by omega)
      (by change PortChart.flags t u.n+i<x.index (header t+1);omega)),
    Nat.le_trans hi s.base⟩

theorem Archive.frame (a : Archive t u d B x)
    (s : StencilRelink.Frame t (physical u.n) (directory t u.n) (tape x) (tape y)) :
    Archive t u d B y := a.persist (Stable.frame s)

theorem Archive.returned {tag : Nat} {b : Book F P} [Field F] [DecidableEq F]
    (a : Archive t u d B x)
    (s : PortStoreABI.Returned t u.n (directory t u.n) tag b (tape x) (tape y)) :
    Archive t u d B y := by
  obtain ⟨_,_,_,f,_⟩ := s
  exact a.frame f

def before (a : Recipe .rect (2*k) (4*k+1)) (ret : Nat) (front gap : Program) :=
  front ++ PortStencilPortal.site (PortDispatch.cmd a) (addr front) ret ++ gap

def back (a : Recipe .rect (2*k) (4*k+1)) (ret : Nat) (front gap tail : Program) :=
  gap ++ toExit a.tab (addr (before a ret front gap)) ++ tail

theorem installed (a : Recipe .rect (2*k) (4*k+1)) (ret : Nat) (front gap tail : Program) :
    PortDispatchLedger.body a ret front (back a ret front gap tail) =
    commit a.tab (before a ret front gap) tail := by
  simp only [PortDispatchLedger.body,PortStencilPortal.wrap,before,back,commit,addr,List.append_assoc]

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] {sc : Scalars P}

def Checked (sc : Scalars P) (u : Input F P) (B : List Nat) : Prop :=
  ∃ (J : Type) (z : TerminalOddCheck.Data Nat Nat F P J),
    TerminalOddCheck.accept (SinglePortStart.augmented u) u.rows
      (SinglePortStart.ordinary u ++ SinglePortStart.units u) (SinglePortStart.fullCost u sc)
      (chosen u B) z=true

def Ready (a : Recipe .rect (2*k) (4*k+1)) (ret : Nat) (front gap : Program)
    (sc : Scalars P) (u : Input F P) (x : Ctrl F P) : Prop :=
  x.pc=addr (before a ret front gap) ∧ x.result=[] ∧ x.index (header a.tab)=physical u.n ∧
    ∃ (d : Bid) (B : List Nat), Archive a.tab u d B x ∧ Checked sc u B

theorem run (tail : Program) (c deg : Nat) (legal : u.Legal)
    (h : Ready a ret front gap sc u x) :
    ∃ y j, Segment (step (PortDispatchLedger.body a ret front (back a ret front gap tail)) sc u)
      x y j ∧ j≤period a c deg u.n ∧ PortDriverLink.ExitShape u y ∧ Accepted sc u y := by
  obtain ⟨pc,empty,dim,d,B,g,J,data,ok⟩ := h
  obtain ⟨y,j,e,w,shape,out⟩ :=
    PortChart.commitRun a.tab (before a ret front gap) tail sc legal g.metadata dim empty pc g.flags
  have paid := PortWeightedCost.floor a c deg (Nat.lt_of_lt_of_le legal.1 legal.2.1)
  have sq := Nat.le_self_pow (by decide : 2≠0) u.n
  rw [installed]
  exact ⟨y,j,e,by omega,shape,J,data,by rw [out];exact ok⟩

#print axioms Archive.persist
#print axioms Archive.returned
#print axioms installed
#print axioms run
end PortRelease
