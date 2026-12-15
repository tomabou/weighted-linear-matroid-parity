import WordFieldDonorRaw

/-! Read the two actual donor handles through the fixed index program.
An injective ghost value on indices lets us reuse the price-free scan's
control proof; the ghost is erased and never stored or evaluated. -/
namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind Ordinary Native ParityCode ParityRectRun
open ParityPrice (Lex)
open ChartNative (code)
open FiveBound (width)
open PortBill (physical)
open PortClip (Live)
open PortGauge.Seek
open PortChart.PriceBank (read ptrs)

set_option maxRecDepth 8200
set_option maxHeartbeats 1750000
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {b f n i ret : Nat} {x y : Ctrl F P}
  {S : FiveStore.Store F} {is : List Nat} {q : Query P}

def refs (sc : Scalars P) (d p : Nat) : Lex P := ⟨(d:Int) • sc.unitW,(p:Int) • sc.unitW⟩
def withRef (sc : Scalars P) (x : Ctrl F P) : Ctrl F P := {x with value:=fun n=>(n:Int) • sc.unitW}
def refQuery (sc : Scalars P) (x : Ctrl F P) (q : Query P) (depth price : Nat→Nat) : Query P :=
  {q with target:=refs sc (x.index 25) (x.index 26),score:=fun i=>refs sc (depth i) (price i)}

def Labels (x : Ctrl F P) (depth price : Nat→Nat) : Nat→List Nat→Prop
  | _,[] => True
  | p,i::is => x.index (p+2)=depth i ∧ x.index (p+3)=price i ∧ Labels x depth price (p+4) is

theorem refCells (sc : Scalars P) {d a : Nat→Nat} {p : Nat} (h : RawCells x p is)
    (l : Labels x d a p is) : Cells (withRef sc x) (refQuery sc x q d a).score p is := by
  induction is generalizing p with
  | nil => trivial
  | cons j js ih =>
    refine ⟨⟨h.1,h.2.1,?_⟩,ih h.2.2 l.2.2⟩
    change refs sc (x.index (p+2)) (x.index (p+3))=refs sc (d j) (a j)
    rw [l.1,l.2.1]

theorem labelsKeep {d a : Nat→Nat} {p : Nat} (h:Labels x d a p is)
    (w : Window x y) (lo : 37≤p) : Labels y d a p is := by
  induction is generalizing p with
  | nil => trivial
  | cons j js ih =>
    exact ⟨(w.keep _ (by unfold Fixed;omega)).trans h.1,
      (w.keep _ (by unfold Fixed;omega)).trans h.2.1,ih h.2.2 (by omega)⟩

theorem nativeRefs (t : TensorBlocks.Table) (C : Codec F f) (sc : Scalars P) (H : File b)
    (weights : Ix b→Word b) (front back : List Native.Code)
    (live : Live t u S x) (inp : RawReady u q x (i::is))
    (d a : Nat→Nat) (lab : Labels x d a (x.index 30) (i::is))
    (hi : i<physical u.n) (hp : q.pivot<physical u.n)
    (pre : Start (code (scan t) front ret back) u (jump x front.length) n)
    (retOk : ret≤n) (room : Small b (n+charge t (width u.n))) :
    ∃ (y : Ctrl F P) (j : Nat),
      Run C ⟨image b C u,weights⟩ (code (scan t) front ret back)
        (state C H (jump x front.length)) (.step (state C H (jump y ret))) j ∧
      j≤charge t (width u.n)+1 ∧ Window x y ∧
      RawReady u q y is ∧ Labels y d a (y.index 30) is ∧ Observed q S i y ∧
      y.index 32=d i ∧ y.index 33=a i ∧
      Start (code (scan t) front ret back) u (jump y ret) (n+charge t (width u.n)) := by
  let X:=withRef sc x
  let Q:=refQuery sc x q d a
  have atRef : Ready u Q X (i::is) :=
    ⟨⟨inp.bank.tip,rfl,inp.bank.addr,inp.bank.bits,inp.bank.rev,inp.bank.zero⟩,inp.low,inp.stop,refCells sc inp.cells lab⟩
  obtain ⟨y,j,run,fee,frame,ready,data,field,start⟩ := native t C sc H weights front back
    (x:=X) live atRef hi hp ⟨pre.moves,pre.prog,pre.rows,pre.pairs,pre.columns⟩ retOk room
  let z : Ctrl F P := {y with value:=x.value}
  have w : Window x z := ⟨frame.keep,frame.mem,rfl,frame.result⟩
  have r : RawReady u q z is := ⟨⟨ready.bank.tip,ready.bank.addr,ready.bank.bits,ready.bank.rev,ready.bank.zero⟩,
    ready.low,ready.stop,RawCells.congrIndex (Cells.raw ready.cells) rfl⟩
  have e : refs sc (y.index 32) (y.index 33)=refs sc (d i) (a i) := by
    have e := data.score
    unfold PortChart.PriceBank.read ptrs Adr.atReg at e
    rw [frame.value] at e
    exact e
  have e₁ : y.index 32=d i := Int.ofNat_inj.mp (ParityPriceDigits.inject sc _ _ (congrArg Lex.main e))
  have e₂ : y.index 33=a i := Int.ofNat_inj.mp (ParityPriceDigits.inject sc _ _ (congrArg Lex.aux e))
  have adv : y.index 30=x.index 30+4 := by
    have s := ready.stop
    rw [frame.keep 36 (by unfold Fixed;omega)] at s
    change x.index 36=y.index 30+4*is.length at s
    rw [inp.stop,List.length_cons] at s
    omega
  have tail : Labels z d a (z.index 30) is := by
    change Labels z d a (y.index 30) is
    rw [adv]
    exact labelsKeep lab.2.2 w (by have h:=inp.low;omega)
  exact ⟨z,j,run,fee,w,r,tail,⟨data.raw,data.bit,r.bank.rev,data.row,data.col,field⟩,e₁,e₂,
    ⟨start.moves,start.prog,start.rows,start.pairs,start.columns⟩⟩

#print axioms nativeRefs
end WordRAM.FieldCPU.DonorScan
