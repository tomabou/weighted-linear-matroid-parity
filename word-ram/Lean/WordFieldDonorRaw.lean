import WordFieldDonorScan
import WordFieldDonorSelect

/-! The ordinary donor deck consists only of index words. The logical
price field of the reused controller has no physical counterpart. -/
namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind Ordinary Native ParityCode ParityRectRun
open ChartNative (code)
open FiveBound (width)
open PortBill (physical)
open PortClip (Live Returned)
open PortGauge.Seek
open StencilClipLane (Bits)
open StencilGaugeLane (flags)
open PortChart (tape)
open ParityPrice (Lex)

set_option maxRecDepth 8200
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {u : Input F P} {b f n i ret : Nat} {x : Ctrl F P}
  {S : FiveStore.Store F} {is : List Nat} {q : Query P}

structure RawBank (u : Input F P) (q : Query P) (x : Ctrl F P) : Prop where
  tip : x.index 24=q.pivot
  addr : 37≤x.index 27
  bits : Bits (tape x) (physical u.n) (flags q.mask q.rev)
  rev : x.index 28=q.rev.toNat
  zero : x.index 29=0

def RawCells (x : Ctrl F P) : Nat→List Nat→Prop
  | _,[] => True
  | p,i::is => x.index p=i ∧ x.index (p+1)=x.index 27+i ∧ RawCells x (p+4) is

structure RawReady (u : Input F P) (q : Query P) (x : Ctrl F P) (is : List Nat) : Prop where
  bank : RawBank u q x
  low : 37≤x.index 30
  stop : x.index 36=x.index 30+4*is.length
  cells : RawCells x (x.index 30) is

def rawQuery (q : Query P) : Query P := {q with target:=0,score:=fun _=>0}
def rawCtrl (x : Ctrl F P) : Ctrl F P := {x with value:=fun _=>0}

theorem RawCells.load {p : Nat} (h : RawCells x p is) : Cells (rawCtrl x) (rawQuery q).score p is := by
  induction is generalizing p with
  | nil => trivial
  | cons j js ih =>
    exact ⟨⟨h.1,h.2.1,rfl⟩,ih h.2.2⟩

theorem RawReady.load (h : RawReady u q x is) : Ready u (rawQuery q) (rawCtrl x) is :=
  ⟨⟨h.bank.tip,rfl,h.bank.addr,h.bank.bits,h.bank.rev,h.bank.zero⟩,h.low,h.stop,h.cells.load⟩

theorem Cells.raw {p : Nat} {s : Nat→Lex P} (h : Cells x s p is) : RawCells x p is := by
  induction is generalizing p with
  | nil => trivial
  | cons j js ih =>
    exact ⟨h.1.raw,h.1.gate,ih h.2⟩

theorem RawCells.congrIndex {y : Ctrl F P} {p : Nat} (h : RawCells x p is)
    (same : y.index=x.index) : RawCells y p is := by
  induction is generalizing p with
  | nil => trivial
  | cons j js ih =>
    change y.index p=j ∧ y.index (p+1)=y.index 27+j ∧ RawCells y (p+4) js
    rw [same]
    exact ⟨h.1,h.2.1,ih h.2.2⟩

theorem Ready.raw (h : Ready u (rawQuery q) x is) : RawReady u q x is :=
  ⟨⟨h.bank.tip,h.bank.addr,h.bank.bits,h.bank.rev,h.bank.zero⟩,h.low,h.stop,Cells.raw h.cells⟩

structure Observed (q : Query P) (s : FiveStore.Store F) (i : Nat) (y : Ctrl F P) : Prop where
  raw : y.index 35=i
  bit : y.index 31=q.bit i
  orient : y.index 28=q.rev.toNat
  row : y.index 22=q.left i
  col : y.index 23=q.right i
  value : y.field 1=q.probe s i

theorem nativeRaw (t : TensorBlocks.Table) (C : Codec F f) (sc : Scalars P) (H : File b)
    (weights : Ix b→Word b) (front back : List Native.Code)
    (live : Live t u S x) (inp : RawReady u q x (i::is)) (hi : i<physical u.n) (hp : q.pivot<physical u.n)
    (pre : Start (code (scan t) front ret back) u (jump x front.length) n)
    (retOk : ret≤n) (room : Small b (n+charge t (width u.n))) :
    ∃ (y : Ctrl F P) (j : Nat),
      Run C ⟨image b C u,weights⟩ (code (scan t) front ret back)
        (state C H (jump x front.length)) (.step (state C H (jump y ret))) j ∧
      j≤charge t (width u.n)+1 ∧ Window x y ∧
      RawReady u q y is ∧ Observed q S i y ∧
      Start (code (scan t) front ret back) u (jump y ret) (n+charge t (width u.n)) := by
  obtain ⟨y,j,run,fee,frame,ready,data,field,start⟩ := native t C sc H weights front back
    (x:=rawCtrl x) live inp.load hi hp ⟨pre.moves,pre.prog,pre.rows,pre.pairs,pre.columns⟩ retOk room
  let z : Ctrl F P := {y with value:=x.value}
  have w : Window x z := ⟨frame.keep,frame.mem,rfl,frame.result⟩
  have r := Ready.raw (q:=q) ready
  have p : RawReady u q z is := ⟨⟨r.bank.tip,r.bank.addr,r.bank.bits,r.bank.rev,r.bank.zero⟩,r.low,r.stop,RawCells.congrIndex r.cells rfl⟩
  exact ⟨z,j,run,fee,w,p,⟨data.raw,data.bit,p.bank.rev,data.row,data.col,field⟩,⟨start.moves,start.prog,start.rows,start.pairs,start.columns⟩⟩

#print axioms nativeRaw
end WordRAM.FieldCPU.DonorScan
