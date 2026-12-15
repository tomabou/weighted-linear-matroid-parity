import WordFieldDonorLabels

/-! One fixed scan-and-test segment. The probe falls into the native
price decision on the very same program, so none of its observed
indices or field values are separately provided. -/
namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind Ordinary Native ParityCode ParityRectRun
open ChartNative (body code)
open PortGauge.Seek (scan)
open WordBootAuxCPU (atPC)

set_option maxRecDepth 8200
set_option maxHeartbeats 1800000

def decideAt (t : TensorBlocks.Table) (front : List Code) := front.length+(scan t).size+1
def program (t : TensorBlocks.Table) (front : List Code) (yes no : Nat) (back : List Code) :=
  let p:=decideAt t front
  code (scan t) front p (DonorSelect.code p yes no++back)

theorem programEq (t : TensorBlocks.Table) (front : List Code) (yes no : Nat) (back : List Code) :
    program t front yes no back =
      (front++body (scan t) front.length++[.ordinary (.jump (decideAt t front))])++
        (DonorSelect.code (decideAt t front) yes no++back) := by
  unfold program ChartNative.code
  simp only [List.append_assoc,List.cons_append,List.nil_append]

theorem decisionPlaced (t : TensorBlocks.Table) (front : List Code) (yes no : Nat) (back : List Code) :
    DonorSelect.Placed (program t front yes no back) (decideAt t front) yes no := by
  let p:=decideAt t front
  let lead:=front++body (scan t) front.length++[.ordinary (.jump p)]
  have len : lead.length=p := by simp [lead,p,body,decideAt,(scan t).length,Nat.add_assoc]
  have atLine (j : Nat) (h:j<8) :
      (program t front yes no back).getD (p+j) (.ordinary .abort)=
      (DonorSelect.code p yes no).getD j (.ordinary .abort) := by
    have e : lead.length≤p+j := by omega
    have e' : p+j-lead.length=j := by omega
    rw [programEq]
    change (lead++(DonorSelect.code p yes no++back)).getD (p+j) _=_
    simp only [List.getD,List.getElem?_append_right e,e']
    exact congrArg (fun o : Option Code=>o.getD (.ordinary .abort))
      (List.getElem?_append_left (show j<(DonorSelect.code p yes no).length from h))
  refine ⟨atLine 0 (by decide),atLine 1 (by decide),atLine 2 (by decide),⟨?_⟩⟩
  intro j h
  change (program t front yes no back).getD (p+3+j) _=_
  rw [Nat.add_assoc,atLine (3+j) (by omega)]
  let g:=DonorGuard.code (p+3) yes no
  let head:List Code:=[.prepare DonorSelect.operands,Equality.branch digitRow compareGram (p+3),.ordinary (.jump no)]
  change (head++g).getD (3+j) _=g.getD j _
  have eq : head.length=3 := rfl
  simp only [List.getD,List.getElem?_append_right (show head.length≤3+j by omega),eq,Nat.add_sub_cancel_left]

#print axioms decisionPlaced
end WordRAM.FieldCPU.DonorScan
