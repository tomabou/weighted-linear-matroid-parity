import WordGaugeBitmapTariff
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

open PortController (grand)
def staticCost (t:TensorBlocks.Table) (d R:Nat):=
  auxFactor t+rebaseFactor t+account t R+installedRate t R+deckFactor t d
def totalRate (t:TensorBlocks.Table) (d R coeff power n:Nat):=
  staticCost t d R+PortAdaptive.factor coeff power n*(532480+129*R)

/-- Numeric contact, including the old and fresh bitmap, link aliases, canonical
field rebuild, both support peels, ghost-free copy charge, and class normalization.
The separate producer of the ordinary Form has its own tariff. -/
theorem transition (legal:u.Legal) (re:Reach a.tab sc u (contactAt c).x)
    (next:Reach a.tab sc u (after c)) (d coeff power:Nat) {j₀:Nat}
    (newFee:j₀*width u.n≤freshLimit c)
    (rackFee:j*width u.n≤2*((src c).board.old.length+2*(src c).board.new.length))
    (rect:StencilRepeat.fee a (physical u.n)≤R*(u.n*u.n)):
    Signals.cap c+Flag.charge a.tab c+(rebaseFee a.tab u.n+11)+
      (repairBase a c j₀+4+Flag.Fresh.fullFee a.tab true c+(20+13*grand u+
        installedNumericFee a c R j+contactFee a.tab c d coeff power R))
      ≤totalRate a.tab d R coeff power u.n*(u.n*u.n*width u.n):=by
  have x:=first legal re next newFee rect
  have y:=last legal next rackFee rect
  have z:=flags legal next
  have p:=rebase a.tab (Nat.lt_of_lt_of_le legal.1 legal.2.1)
  have q:=decks legal next d coeff power R
  have eq:
      totalRate a.tab d R coeff power u.n*(u.n*u.n*width u.n)=
      auxFactor a.tab *unitCost u.n + rebaseFactor a.tab*unitCost u.n+
      account a.tab R*unitCost u.n + installedRate a.tab R*unitCost u.n+
      (deckFactor a.tab d*unitCost u.n+
      PortAdaptive.factor coeff power u.n*((532480+129*R)*unitCost u.n)):=by
    unfold totalRate staticCost unitCost;ring
  rw [eq]
  omega

#print axioms transition
end WordRAM.FieldCPU.ContactSeed.Invoice

