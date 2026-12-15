import WordFieldContactBitmap
import WordFieldContactApply
import PortPivotFee

namespace WordRAM.FieldCPU.ContactPeel
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun RollKernel
open RollCode (Tape pack)
open PortChart (tape)
open FiveStore (eval)
open StencilRelink (Buffer)
open StencilPivotQueue (Queue Pairs)
open StencilPort (header)
open PortBill (physical)
open FiveBound (width)
open PortPivotSeries (store Legal)
set_option maxRecDepth 9000
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false

def pivotAt (t : TensorBlocks.Table) (front : List Code) :=
  (afterBitmap t front).length+PortPeelLead.size t+1

def afterPeel (t : TensorBlocks.Table) (front : List Code) :=
  bitmapImage t front [] (pivotAt t front)

theorem peelLength (t : TensorBlocks.Table) (front : List Code) :
    (afterPeel t front).length=pivotAt t front := by
  simp [afterPeel,bitmapImage,image,pivotAt,PortPeelLead.length,Nat.add_assoc]

def applyImage {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (front back : List Code) (ret : Nat) :=
  ChartNative.code (ContactApply.command a) (afterPeel a.tab front) ret back

theorem applyImageSplit {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (front back : List Code) (ret : Nat) :
    ∃ tail,applyImage a front back ret=bitmapImage a.tab front tail (afterPeel a.tab front).length := by
  refine ⟨ChartNative.body (ContactApply.command a) (afterPeel a.tab front).length++
      Code.ordinary (.jump ret)::back,?_⟩
  unfold applyImage
  rw [ChartNative.code]
  unfold afterPeel bitmapImage image
  simp [PortPeelLead.length,List.append_assoc,pivotAt,Nat.add_assoc]

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {u : Input F P} {b f l n D ptr ret r : Nat} {ctrl : Ctrl F P}
  {X : Tape F} {S : FiveStore.Store F} {R K : List Nat} {mate : Nat→Nat}

def bitmapCost (t : TensorBlocks.Table) (N w s : Nat) :=
  PortBitmapCompact.fee N+PortPeelLead.fee t N w s

theorem solveApply (a : Recipe .rect (2*l) (4*l+1)) (sc : Scalars P) (C : Codec F f)
    (H : File b) (weights : Ix b→Word b) (front back : List Code)
    (buffer : Buffer a.tab S (physical u.n) (width u.n) D X)
    (count : X.ix (StencilPivotCursor.key D (physical u.n)+3)=r) (rN : r≤physical u.n)
    (ptrAt : ptr=StencilPivotCursor.key D (physical u.n)+8+r)
    (area : ptr+2*physical u.n≤X.ix (header a.tab+1)) (flags : PortBitmap.Marked (physical u.n) ptr R K X)
    (slots : 5*R.length+1≤2*physical u.n) (nd : (R++K).Nodup)
    (unique : ParityNonzero.Only (eval S) R K mate) (bounded : ∀i∈R++K,i<physical u.n)
    (pre : Start (applyImage a front back ret) u (pack ctrl X front.length) n)
    (returns : ret≤n) (next : (afterPeel a.tab front).length≤n)
    (setup : Small b (n+bitmapCost a.tab (physical u.n) (width u.n) R.length))
    (room : ∀xs, xs.Perm (R.map (fun i=>(i,mate i)))→Legal (physical u.n) (eval S) xs →
      Small b (n+bitmapCost a.tab (physical u.n) (width u.n) R.length+ContactApply.fee a u.n S xs)) :
    ∃ y xs steps,Run C ⟨Ordinary.image b C u,weights⟩ (applyImage a front back ret)
        (state C H (pack ctrl X front.length)) (.step (state C H (jump y ret))) steps ∧
      steps≤bitmapCost a.tab (physical u.n) (width u.n) R.length+ContactApply.fee a u.n S xs+3 ∧
      Buffer a.tab (store u.n S xs) (physical u.n) (width u.n) D (tape y) ∧
      xs.Perm (R.map (fun i=>(i,mate i))) ∧ Legal (physical u.n) (eval S) xs ∧
      PortPeelABI.Archive a.tab (physical u.n) D ptr xs (tape y) ∧
      PortPeelABI.Guard a.tab (physical u.n) D ptr X (tape y) ∧
      Queue a.tab (physical u.n) D (tape y) [] ∧
      eval (store u.n S xs)=PortPivotSeries.ambient (eval S) xs ∧
      y.value=ctrl.value ∧ y.result=ctrl.result ∧
      Start (applyImage a front back ret) u (jump y ret)
        (n+bitmapCost a.tab (physical u.n) (width u.n) R.length+ContactApply.fee a u.n S xs) := by
  obtain ⟨tail,split⟩:=applyImageSplit a front back ret
  rw [split] at pre
  have useSetup : Small b (n+PortBitmapCompact.fee (physical u.n)+PortPeelLead.fee a.tab (physical u.n) (width u.n) R.length) :=
    by simpa only [bitmapCost,Nat.add_assoc] using setup
  obtain ⟨Y,xs,j,initial,pay,out,seq,legal,ready⟩:=bitmapNative sc a.tab C H weights front tail
    buffer (PortDispatch.capacity u.n) count rN ptrAt area flags slots nd unique bounded pre next (by rw [peelLength,pivotAt] at next;omega) useSetup
  rw [←split] at initial ready
  have pre' : Start (applyImage a front back ret) u
       (jump (pack ctrl Y (afterPeel a.tab front).length) (afterPeel a.tab front).length)
       (n+bitmapCost a.tab (physical u.n) (width u.n) R.length) := by
    simpa only [bitmapCost,Nat.add_assoc,show jump (pack ctrl Y (afterPeel a.tab front).length) (afterPeel a.tab front).length=pack ctrl Y (afterPeel a.tab front).length from rfl] using ready
  obtain ⟨z,k,last,fee,buf,empty,stable,table,val,res,start⟩:=
    ContactApply.native sc a C H weights (afterPeel a.tab front) back xs out.buffer out.queue legal pre'
      (Nat.le_trans returns (Nat.le_add_right ..)) (room xs seq legal)
  exact ⟨z,xs,j+k,initial.append last,by unfold bitmapCost;omega,buf,seq,legal,out.archive.hold stable,out.guard.trans stable,
    empty,table,val,res,start⟩

#print axioms solveApply
end WordRAM.FieldCPU.ContactPeel
