import PortPivotGuard
import StencilClipBuild
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
A fixed oriented border pass placed before the shared store dispatcher.
A real iszero branch protects the inverse. Rejection conserves the
store and costs one observed probe; success leaves the two concrete
masked signed factors, charged to the single rank increment, in memory.
-/
namespace PortClipProducer
open Lean.Grind StencilCode StencilClipBuild PortPivotGuard ParityRectRun ParityCode
open StencilPivotBuild (probe lookup firstFee)
open StencilClipPair (Ready)
open PortStencilNext (addr)
open RollCode (Tape pack)
open RollKernel (Recipe)
open StencilRelink (Buffer Frame)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortBill (physical)
open FiveBound (width)

def front (t : Table) (rev : Bool) (reject : Nat) (pre : Program) :=
  extend (test (extend pre (probe t)) reject) (finish t rev)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {s : Store F} {x : Tape F} {k D N w : Nat} {t : Table}
  {H : Nat→Bool} (rev : Bool) (reject : Nat) (sc : Scalars P) (u : Input F P) (ctrl : Ctrl F P) (pre tail : Program)

theorem guard (b : Buffer t s N w D x) (room : N≤64*w*w)
    (hd : x.ix 22<N) (hr : x.ix 23<N)
    (zeroP : eval s (x.ix 22) (x.ix 23)=0) :
    ∃ y j, Segment (code (codeAt (front t rev reject pre) tail) sc u)
      (pack ctrl x (addr pre)) (pack ctrl y reject) j ∧
      j≤firstFee t w+1 ∧ y.mem 1=0 ∧ Buffer t s N w D y ∧ Frame t N D x y := by
  obtain ⟨z,e,h,v⟩ := lookup b room hd hr
  let p := extend pre (probe t)
  let q := test p reject
  let rest := emit (finish t rev) (addr q)++tail
  obtain ⟨j,g,l⟩ := blockRun sc u ctrl pre (Inst.iszero (.reg 1) reject::rest) e
  have eq := v.trans zeroP
  have zed := PortPivotGuard.zero sc u ctrl p rest reject eq
  rw [testEq] at zed
  have go := PortController.join g zed
  rw [front,extEq,testEq]
  exact ⟨z,_,go,by omega,eq,h.live b,h.frame b⟩

theorem produce (ready : Ready N H x) (b : Buffer t s N w D x) (room : N≤64*w*w)
    (hd : x.ix 22<N) (hr : x.ix 23<N)
    (active : eval s (x.ix 22) (x.ix 23)≠0) :
    ∃ y j, Segment (code (codeAt (front t rev reject pre) tail) sc u)
      (pack ctrl x (addr pre)) (pack ctrl y (addr (front t rev reject pre))) j ∧
      j≤factor t*(N*w) ∧ StencilClipOutput.Output t s N w D H rev (x.ix 22) (x.ix 23) (x.ix 28) (x.ix 29) x y := by
  obtain ⟨z,e,h,v⟩ := lookup b room hd hr
  let p := extend pre (probe t)
  let q := test p reject
  let rest := emit (finish t rev) (addr q)++tail
  obtain ⟨j,g,l⟩ := blockRun sc u ctrl pre (Inst.iszero (.reg 1) reject::rest) e
  have nz : z.mem 1≠0 := by rw [v];exact active
  have zed := PortPivotGuard.nonzero sc u ctrl p rest reject nz
  obtain ⟨y,hf,o⟩ := StencilClipBuild.next rev ready b room hd hr h v nz
  obtain ⟨i,a,r⟩ := blockRun sc u ctrl q tail hf
  rw [testEq] at zed
  rw [extEq] at a
  have go := PortController.join g zed
  have hi : Segment (code (codeAt (test p reject) rest) sc u)
      (pack ctrl x (addr pre)) (pack ctrl z (addr q)) (1+j) := by
    rw [testEq];exact go
  have total := PortController.join hi a
  have bound := charged t (Nat.lt_of_lt_of_le b.live.positive b.live.narrow) b.live.positive
  rw [front,extEq]
  exact ⟨y,_,total,by omega,o⟩

variable (a : Recipe .rect (2*k) (4*k+1)) (ret : Nat) (back : Program)

def body (a : Recipe .rect (2*k) (4*k+1)) (rev : Bool) (reject ret : Nat) (pre back : Program) :=
  PortDispatchLedger.body a ret (front a.tab rev reject pre) back

theorem run (ready : Ready (physical u.n) H x) (b : Buffer a.tab s (physical u.n) (width u.n) D x)
    (hd : x.ix 22<physical u.n) (hr : x.ix 23<physical u.n)
    (active : eval s (x.ix 22) (x.ix 23)≠0) :
    ∃ y j, Segment (PortController.step (body a rev reject ret pre back) sc u)
      (pack ctrl x (addr pre)) (pack ctrl y (addr (front a.tab rev reject pre))) j ∧
      j≤factor a.tab*(physical u.n*width u.n) ∧
      StencilClipOutput.Output a.tab s (physical u.n) (width u.n) D H rev (x.ix 22) (x.ix 23) (x.ix 28) (x.ix 29) x y := by
  rw [body,installed]
  exact produce rev reject sc u ctrl pre _ ready b (PortDispatch.capacity _) hd hr active

theorem rejectZero (b : Buffer a.tab s (physical u.n) (width u.n) D x)
    (hd : x.ix 22<physical u.n) (hr : x.ix 23<physical u.n)
    (zeroP : eval s (x.ix 22) (x.ix 23)=0) :
    ∃ y j, Segment (PortController.step (body a rev reject ret pre back) sc u)
      (pack ctrl x (addr pre)) (pack ctrl y reject) j ∧
      j≤firstFee a.tab (width u.n)+1 ∧ y.mem 1=0 ∧
      Buffer a.tab s (physical u.n) (width u.n) D y ∧ Frame a.tab (physical u.n) D x y := by
  rw [body,installed]
  exact guard rev reject sc u ctrl pre _ b (PortDispatch.capacity _) hd hr zeroP

#print axioms guard
#print axioms produce
#print axioms run
#print axioms rejectZero
end PortClipProducer

