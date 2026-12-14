import PortZeroPriority
/-! Strict-priority zero scan after a real clock tick. The two distinguished
root columns are visited first in the actual post-pivot order. -/
namespace PortZero
open PortChart
open TensorBlocks (Table)
open StencilPort (header)

def aim (tab : Table) (k : Nat) : List Atom :=
  [.mov 42 39,.lit 39 (header tab+10+k),.lit 40 0]
def shift12 : List Atom :=
  [.inc 39,.inc 39,.inc 39,.inc 39,.inc 39,.inc 39,
    .inc 39,.inc 39,.inc 39,.inc 39,.inc 39,.inc 39,.inc 40]
def bindRoot : List Atom := [.get 39 39,.lit 40 0]
def shift4 : List Atom := [.inc 42,.inc 42,.inc 42,.inc 42,.inc 40]
def slot (tab : Table) (k : Nat) := block (aim tab k) ;;ₚ
  loop (.le 1 40) (block shift12) ;;ₚ block bindRoot ;;ₚ
    loop (.le 39 40) (block shift4)
def known (tab : Table) (k : Nat) := gate tab ;;ₚ slot tab k ;;ₚ probe tab true
def positiveCmd (tab : Table) := thenTry (known tab 4) (thenTry (known tab 3) (cold tab))

end PortZero
