import WordLapsePost
import WordReleaseNative

namespace WordAudit.Clock.Agenda.Send.High.Lapse
open Lean.Grind WordRAM Native Ordinary ParityCode
open PortChart.Exit.RoundState.Rotor
open RollKernel (Recipe)
open PortController (grand)
open PortBill (physical)
open FiveBound (width)
open FieldCPU.Gift.Restore (highRows highWidth)
open PortChart.Exit.Doorway.Resident (quotation)
open WordAudit.Schur (openingCost hitPrice releaseFee price)
set_option maxRecDepth 8200
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false

variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

def nativeFee {k:Nat} (a:Recipe .rect (2*k) (4*k+1))
    (u:ParityCode.Input F P) (x y:Sheet F P) (i:Nat) (inv:WordOrbit.Invoice F P) :=
  openingCost a.tab u x i (width u.n) inv.tick.children.length+2010+400*physical u.n+
    (26+85*grand u)+(hitPrice a.tab (width u.n)+1544+233*highRows u+60*highWidth u+
      23003*physical u.n+409*y.book.cs.length)

theorem earlyFee {k:Nat} (a:Recipe .rect (2*k) (4*k+1))
    (u:ParityCode.Input F P) (x y:Sheet F P) (i:Nat) (inv:WordOrbit.Invoice F P) (legal:u.Legal):
    nativeFee a u x y i inv≤release a u x y i inv+200000*(physical u.n+1) := by
  have g:grand u≤physical u.n:=by have s:=(WordAudit.sizes legal).2.1;omega
  unfold nativeFee release releaseFee
  omega

theorem earlyAddress {k:Nat} (a:Recipe .rect (2*k) (4*k+1))
    {u:ParityCode.Input F P} {x y:Sheet F P} {i j:Nat} (inv:WordOrbit.Invoice F P)
    (disk:j≤quotation a.tab (physical u.n) (width u.n) (WordAudit.qtile u x i).units.length) :
    j+WordAudit.Schur.price a.tab (width u.n)+hitPrice a.tab (width u.n)≤release a u x y i inv := by
  unfold release releaseFee openingCost
  omega

#print axioms earlyFee
#print axioms earlyAddress
end WordAudit.Clock.Agenda.Send.High.Lapse
