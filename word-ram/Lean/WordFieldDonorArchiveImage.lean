import WordFieldDonorArchiveVisit

/-! Pose the retained and touched routes on one input-independent
instruction image. Both routes enter the same post-archive continuation;
the no-donor exit on a logically new gate is a distinct abort. -/
namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind WordRAM Ordinary Native ParityCode
open RollKernel (Recipe)
open WordRAM.Native.Low32.Chrono.Tint.Archive (archiveCmd)

set_option maxRecDepth 8500
set_option maxHeartbeats 2000000

def retained (resume : Nat) : List Code := oldVisitCode++[.ordinary (.jump resume)]
def failAt (front : List Code) := front.length+3
def archiveFront (front : List Code) (resume : Nat) :=
  front++retained resume++[Code.ordinary Inst.abort]

def renewPC {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (front : List Code) (resume : Nat) :=
  (stampedFront a.tab (archiveFront front resume) (failAt front)).length+(PortGauge.cmd a).size+1

def archiveImage {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (front : List Code)
    (resume : Nat) (back : List Code) :=
  stampedImage a (archiveFront front resume) (failAt front) (renewPC a front resume)
    ([.execute false archiveCmd,.ordinary (.jump resume)]++back)

theorem archiveCutpoint {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (front : List Code)
    (resume : Nat) (back : List Code) :
    let lead:=stampedImage a (archiveFront front resume) (failAt front) (renewPC a front resume) []
    lead.length=renewPC a front resume ∧
      archiveImage a front resume back=lead++[.execute false archiveCmd,.ordinary (.jump resume)]++back := by
  unfold archiveImage stampedImage ChartNative.code
  constructor
  · simp [renewPC,ChartNative.body,(PortGauge.cmd a).length,Nat.add_assoc]
  simp only [List.append_assoc,List.cons_append,List.nil_append]

theorem archiveOp {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (front : List Code)
    (resume : Nat) (back : List Code) :
    (archiveImage a front resume back).getD (renewPC a front resume) (Code.ordinary Inst.abort)=.execute false archiveCmd := by
  let lead:=stampedImage a (archiveFront front resume) (failAt front) (renewPC a front resume) []
  let tail : List Code := [.execute false archiveCmd,.ordinary (.jump resume)]++back
  obtain ⟨len,code⟩:=archiveCutpoint a front resume back
  have eq : archiveImage a front resume back=lead++tail := code.trans (List.append_assoc ..)
  have l : lead.length=renewPC a front resume := len
  rw [eq]
  rw [List.getD,List.getElem?_append_right (Nat.le_of_eq l),←l,Nat.sub_self]
  rfl

theorem beforeBody {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (front : List Code)
    (resume : Nat) (back : List Code) :
    ∃ tail,archiveImage a front resume back=front++(retained resume++[Code.ordinary Inst.abort]++tail) := by
  unfold archiveImage stampedImage ChartNative.code stampedFront pivotPrefix
  rw [loopTail]
  unfold deck archiveFront
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  exact ⟨_,rfl⟩

theorem retainedAt {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (front : List Code)
    (resume : Nat) (back : List Code) :
    let prog : List Code := archiveImage a front resume back
    prog.getD front.length (Code.ordinary Inst.abort)=.lit .tj 0 ∧
    prog.getD (front.length+1) (Code.ordinary Inst.abort)=.execute false archiveCmd ∧
    prog.getD (front.length+2) (Code.ordinary Inst.abort)=Code.ordinary (Inst.jump resume) := by
  obtain ⟨tail,q⟩:=beforeBody a front resume back
  intro prog
  change prog=_ at q
  rw [q]
  have g (j : Nat) : (front++(retained resume++[Code.ordinary Inst.abort]++tail)).getD (front.length+j) (Code.ordinary Inst.abort) =
      (retained resume++[Code.ordinary Inst.abort]++tail).getD j (Code.ordinary Inst.abort) := by
    simp only [List.getD,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  exact ⟨g 0,g 1,g 2⟩

#print axioms archiveOp
#print axioms retainedAt
end WordRAM.FieldCPU.DonorScan
