import WordGaugeBitmapPairs
namespace WordRAM.FieldCPU.ContactSeed.Invoice
open Lean.Grind ParityCode RollKernel
open PortBill (physical)
open FiveBound (width)
open StencilPort (header)
open TensorBlocks (Table)
open PortGauge
open ContactPeel (bitmapCost installedNumericFee boundConstant)
open PortChart.Exit.RoundState.Rotor (Cursor)
open WordRelative.Source (contactAt after Reach)
open WordRAM.Native.Low32.Chrono.Tint.Alumni
set_option maxRecDepth 8600
set_option maxHeartbeats 980000
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {T:TensorBlocks.Table} {c:Cursor sc u}
  {n l j d N L R:Nat} {a:Recipe .rect (2*l) (4*l+1)}

open PortController (grand span)
open WordRAM.Native.Low32.Chrono.Tint.Archive (count size)
def account (t:TensorBlocks.Table) (R:Nat):=
    bitmapFactor t + 4096*307 + rollRate t R
def installedRate (t:TensorBlocks.Table) (R:Nat):=
    boundConstant t R + (61*4096+rollFactor t+rollRate t R)

theorem counts (legal:u.Legal) (next:Reach T sc u (after c)):
    (src c).board.old.length+2*(src c).board.new.length≤physical u.n ∧
    (src c).board.newGates.length=(src c).board.new.length ∧
    PortController.span u≤physical u.n ∧ count c≤physical u.n ∧ size c≤physical u.n:=by
  have h:=four legal next
  have e:size c=PortController.span u+2*count c:=rfl
  have f:count c=(src c).board.old.length+(src c).board.new.length:=by
    change ((src c).board.old++(src c).board.new).reverse.length=_
    rw [List.length_reverse,List.length_append]
  exact ⟨by omega,by simp [ForestLine.Executable.Proposal.newGates,ParityConnect.reserved],by omega,
    by omega,by omega⟩

theorem first (legal:u.Legal) (re:Reach a.tab sc u (contactAt c).x)
    (next:Reach a.tab sc u (after c)) (m:j*width u.n≤freshLimit c)
    (rect:StencilRepeat.fee a (physical u.n)≤R*(u.n*u.n)):
    repairBase a c j≤account a.tab R*unitCost u.n:=by
  have n:=Nat.lt_of_lt_of_le legal.1 legal.2.1
  obtain ⟨ds,eq,_⟩:=counts legal next
  have x:(src c).board.X.length≤physical u.n:=by have:=(aperture legal re next).2.1;omega
  have k:=bitmap a.tab n x
  obtain ⟨p,_,_,sq⟩:=one n
  have z:=Nat.le_trans (seed p x (show (src c).board.newGates.length≤physical u.n by omega))
    (Nat.mul_le_mul_left _ sq)
  unfold freshLimit at m
  have g:=(pairs n (j:=j) (by omega) rect
    (show (src c).board.new.length≤physical u.n by omega)).1
  unfold repairBase readCost account
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm 4096, Nat.mul_assoc 307]
  exact Nat.add_le_add (Nat.add_le_add k z) g

theorem last (legal:u.Legal) (next:Reach a.tab sc u (after c))
    (m:j*width u.n≤2*((src c).board.old.length+2*(src c).board.new.length))
    (rect:StencilRepeat.fee a (physical u.n)≤R*(u.n*u.n)):
    installedNumericFee a c R j≤installedRate a.tab R*unitCost u.n:=by
  have n:=Nat.lt_of_lt_of_le legal.1 legal.2.1
  have ds:=(counts legal next).1
  have g:=(pairs n (j:=j) (by omega) rect ds).2
  have z:=Nat.mul_le_mul_left 61 (one n).2.2.2
  unfold installedNumericFee Reroll.amount installedRate
  rw [roll,Nat.mul_assoc 61,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  rw [←Nat.mul_assoc 61 4096] at z
  exact Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add z (Nat.le_refl _)) g) _

#print axioms first
#print axioms last
end WordRAM.FieldCPU.ContactSeed.Invoice

