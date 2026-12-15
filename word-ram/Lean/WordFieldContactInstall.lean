import WordFieldContactTwin
import WordFieldContactSolveApply
import PortTwinSelect

namespace WordRAM.FieldCPU.ContactSeed
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun RollKernel
open RollCode (Tape pack)
open PortChart (tape queueBase)
open PortChart.Exit (Harvest)
open PortClip (Live)
open PortTwin.Seed (Form Arrival total)
open StencilClipSpec (agrees)
open FiveBound (width)
open PortBill (physical)
open ParityPriceDigits (count)
open StencilStartup (directory)
open StencilPort (header)
open ContactPeel (afterPeel peelLength bitmapNative bitmapImage bitmapCost)
set_option maxRecDepth 9200
set_option maxHeartbeats 1250000
set_option linter.unusedSectionVars false

def copiedAt (t : TensorBlocks.Table) (front : List Code) :=
  (afterPeel t front).length+(PortTwin.Seed.command t).size+1

def afterCopies (t : TensorBlocks.Table) (front : List Code) :=
  ChartNative.code (PortTwin.Seed.command t) (afterPeel t front) (copiedAt t front) []

theorem copiedLength (t : TensorBlocks.Table) (front : List Code) :
    (afterCopies t front).length=copiedAt t front := by
  simp [afterCopies,ChartNative.code,ChartNative.body,PortChart.Cmd.length,copiedAt,Nat.add_assoc]

def installImage {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (front back : List Code) (ret : Nat) :=
  ChartNative.code (PortTwin.cmd a) (afterCopies a.tab front) ret back

theorem installSplit {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (front back : List Code) (ret : Nat) :
    ∃ tail,installImage a front back ret=ChartNative.code (PortTwin.Seed.command a.tab) (afterPeel a.tab front)
      (afterCopies a.tab front).length tail := by
  refine ⟨ChartNative.body (PortTwin.cmd a) (afterCopies a.tab front).length++Code.ordinary (.jump ret)::back,?_⟩
  unfold installImage
  rw [ChartNative.code,copiedLength]
  unfold afterCopies ChartNative.code
  simp only [List.cons_append,List.nil_append,List.append_assoc]

theorem peelSplit {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (front back : List Code) (ret : Nat) :
    ∃ tail,installImage a front back ret=bitmapImage a.tab front tail (afterPeel a.tab front).length := by
  obtain ⟨tail,eq⟩:=installSplit a front back ret
  refine ⟨ChartNative.body (PortTwin.Seed.command a.tab) (afterPeel a.tab front).length++
       Code.ordinary (.jump (afterCopies a.tab front).length)::tail,?_⟩
  rw [eq,ChartNative.code,peelLength]
  unfold afterPeel bitmapImage ContactPeel.image
  simp only [List.append_assoc,List.cons_append,List.nil_append]

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {h : Harvest F P} {S : FiveStore.Store F} {X : Ctrl F P}
  {l b f n ret A J : Nat}

def readCost (t : TensorBlocks.Table) (N w L d : Nat) := bitmapCost t N w L+total N L d

theorem installedNative (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f)
    (H : File b) (weights : Ix b→Word b) (front back : List Code)
    (legal : u.Legal) (contact : h.Contact sc u)
    (live : Live a.tab u S X)
    (matrix : agrees h.front.desk.shelf.M (FiveStore.eval S) h.front.desk.shelf.rows h.front.desk.shelf.cols)
    (range : ∀i∈h.board.X++h.board.Y,i<physical u.n)
    (flags : PortBitmap.Marked (physical u.n) (queueBase a.tab u) h.board.X h.board.Y (tape X))
    (countAt : (tape X).ix (StencilPivotCursor.key (directory a.tab u.n) (physical u.n)+3)=count u)
    (countN : count u≤physical u.n)
    (area : queueBase a.tab u+2*physical u.n≤X.index (header a.tab+1))
    (form : Form a.tab u A J X h.board.newGates)
    (vacant : PortTwin.Vacant (FiveStore.eval S) h.board.newGates)
    (slots : 5*h.board.X.length+1≤2*physical u.n)
    (pre : Start (installImage a front back ret) u (jump X front.length) n)
    (next : (afterCopies a.tab front).length≤n) (retOk : ret≤n)
    (room : ∀j,j*width u.n≤FiveStore.width S+2*h.board.newGates.length →
      Small b (n+readCost a.tab (physical u.n) (width u.n) h.board.X.length h.board.newGates.length+
        PortTwin.fee a u.n h.board.new.length j)) :
    ∃ Y y S' j steps,Run C ⟨image b C u,weights⟩ (installImage a front back ret)
        (state C H (jump X front.length)) (.step (state C H (jump y ret))) steps ∧
      steps≤readCost a.tab (physical u.n) (width u.n) h.board.X.length h.board.newGates.length+
        PortTwin.fee a u.n h.board.new.length j+4 ∧
      Arrival a.tab u S A J X Y h ∧ PortTwin.Built a.tab u S S' (PortTwin.Seed.scratch a.tab u) A J Y y h j ∧
      agrees (h.board.installed h.board.matching) (FiveStore.eval S') h.board.src (h.board.beforeCols++h.board.T) ∧
      Start (installImage a front back ret) u (jump y ret)
        (n+readCost a.tab (physical u.n) (width u.n) h.board.X.length h.board.newGates.length+
          PortTwin.fee a u.n h.board.new.length j) := by
  let base:=bitmapCost a.tab (physical u.n) (width u.n) h.board.X.length
  let prior:=readCost a.tab (physical u.n) (width u.n) h.board.X.length h.board.newGates.length
  have space0 := room 0 (by simp)
  obtain ⟨tail,shape⟩:=peelSplit a front back ret
  have pc : (afterPeel a.tab front).length≤n := by rw [copiedLength,copiedAt] at next;omega
  have pc0 : (ContactPeel.afterBitmap a.tab front).length≤n := by rw [peelLength,ContactPeel.pivotAt] at pc;omega
  have start : Start (bitmapImage a.tab front tail (afterPeel a.tab front).length) u (pack X (tape X) front.length) n := by
    rw [←shape];exact pre
  have pos : queueBase a.tab u=StencilPivotCursor.key (directory a.tab u.n) (physical u.n)+8+count u := by
    rw [queueBase,PortChart.flags,PortChart.archiveDir]
    unfold StencilPivotCursor.key physical
    omega
  have space1 : Small b (n+PortBitmapCompact.fee (physical u.n)+PortPeelLead.fee a.tab (physical u.n) (width u.n) h.board.X.length) := by
    apply space0.down
    unfold readCost bitmapCost
    omega
  have only:=PortTwin.onOld contact matrix
  obtain ⟨T,xs,j,first,f,peeled,exactPairs,_,atPeel⟩:=bitmapNative sc a.tab C H weights front tail live
    (PortDispatch.capacity u.n) countAt countN pos area flags slots contact.exact.2.2.2.1 only range start pc pc0 space1
  rw [←shape] at first atPeel
  obtain ⟨tail',frame⟩:=installSplit a front back ret
  rw [frame] at atPeel
  have s2 : Small b (n+base+total (physical u.n) h.board.X.length h.board.newGates.length) :=
    space0.down (by unfold readCost base bitmapCost;omega)
  obtain ⟨Y,j',second,g,arr,before⟩:=seedNative C H weights (afterPeel a.tab front) tail'
    legal contact form peeled only range exactPairs slots vacant
    (by simpa only [base,bitmapCost,Nat.add_assoc] using atPeel)
    (Nat.le_trans next (Nat.le_add_right ..)) s2
  rw [←frame] at second before
  let Z:=jump Y (afterCopies a.tab front).length
  have before' : Start (installImage a front back ret) u (jump Z (afterCopies a.tab front).length) (n+prior) := by
    simpa only [prior,readCost,base,Nat.add_assoc,show jump Z (afterCopies a.tab front).length=Z from rfl] using before
  obtain ⟨y,S',j'',k,third,m,built,installed,after⟩:=twinNative a C H weights (afterCopies a.tab front) back
    contact arr.site matrix before' (Nat.le_trans retOk (Nat.le_add_right ..)) room
  exact ⟨Z,y,S',j'',j+(j'+k),first.append (second.append third),
    by unfold readCost bitmapCost;omega,arr,built,installed,after⟩

#print axioms installedNative
end WordRAM.FieldCPU.ContactSeed
