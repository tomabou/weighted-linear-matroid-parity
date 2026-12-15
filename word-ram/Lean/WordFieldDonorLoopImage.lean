import WordFieldDonorDecide

/-! Fixed entry check and loopback, followed by the same price-free
probe and the (exact-class) candidate decision. -/
namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind Ordinary Native ParityCode ParityRectRun
open ChartNative (body)
open PortGauge.Seek (scan)
open WordBootAuxCPU (atPC leAt)

set_option maxRecDepth 8200
set_option maxHeartbeats 2000000

def entry (stop : Nat) : List Code := [.ordinary (.le (.reg 36) (.reg 30) stop)]
def deck (front : List Code) (stop : Nat) := front++entry stop
def candidate (t : TensorBlocks.Table) (front : List Code) (stop : Nat) := decideAt t (deck front stop)
def loopCode (t : TensorBlocks.Table) (front : List Code) (yes stop : Nat) (back : List Code) :=
  let f:=deck front stop
  let p:=candidate t front stop
  ChartNative.code (scan t) f p (DonorClass.decideCode p yes front.length++back)

theorem loopTail (t : TensorBlocks.Table) (front : List Code) (yes stop : Nat) (back : List Code) :
    loopCode t front yes stop back =
      (deck front stop++body (scan t) (deck front stop).length++
        [.ordinary (.jump (candidate t front stop))])++
        (DonorClass.decideCode (candidate t front stop) yes front.length++back) := by
  unfold loopCode ChartNative.code
  simp only [List.append_assoc,List.cons_append,List.nil_append]

theorem exactCandidate (t : TensorBlocks.Table) (front : List Code) (yes stop : Nat) (back : List Code) :
    DonorClass.Decision (loopCode t front yes stop back) (candidate t front stop) yes front.length := by
  let p:=candidate t front stop
  let lead:=deck front stop++body (scan t) (deck front stop).length++[.ordinary (.jump p)]
  let text:=DonorClass.decideCode p yes front.length
  let gate:=DonorGuard.code p (p+5) front.length
  let cmp:=DonorClass.priceCode yes front.length
  have len : lead.length=p := by
    simp [lead,p,body,candidate,decideAt,(scan t).length,Nat.add_assoc]
  have atLine (j : Nat) (h:j<9) :
      (loopCode t front yes stop back).getD (p+j) (.ordinary .abort)=text.getD j (.ordinary .abort) := by
    have e : lead.length≤p+j := by omega
    have e' : p+j-lead.length=j := by omega
    rw [loopTail]
    change (lead++(text++back)).getD (p+j) _=_
    simp only [List.getD,List.getElem?_append_right e,e']
    exact congrArg (fun o : Option Code=>o.getD (.ordinary .abort))
      (List.getElem?_append_left (show j<text.length from h))
  have guardOp (j : Nat) (h:j<5) :
      (loopCode t front yes stop back).getD (p+j) (.ordinary .abort)=gate.getD j (.ordinary .abort) := by
    rw [atLine j (by omega)]
    change (gate++cmp).getD j _=_
    simp only [List.getD,List.getElem?_append_left (show j<gate.length from h)]
  have priceOp (j : Nat) (h:j<4) :
      (loopCode t front yes stop back).getD (p+5+j) (.ordinary .abort)=cmp.getD j (.ordinary .abort) := by
    rw [Nat.add_assoc,atLine (5+j) (by omega)]
    change (gate++cmp).getD (5+j) _=_
    have e : gate.length=5 := rfl
    simp only [List.getD,List.getElem?_append_right (show gate.length≤5+j by omega),e,Nat.add_sub_cancel_left]
  exact ⟨⟨guardOp⟩,⟨priceOp 0 (by decide),priceOp 1 (by decide),
    priceOp 2 (by decide),priceOp 3 (by decide)⟩⟩

theorem entryPlaced (t : TensorBlocks.Table) (front : List Code) (yes stop : Nat) (back : List Code) :
    (loopCode t front yes stop back).getD front.length (.ordinary .abort)
      =.ordinary (.le (.reg 36) (.reg 30) stop) := by
  rw [loopTail]
  unfold deck entry
  simp only [List.append_assoc,List.cons_append,List.nil_append,List.getD,
    List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

#print axioms exactCandidate
#print axioms entryPlaced
end WordRAM.FieldCPU.DonorScan
