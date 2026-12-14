import StencilInstall
import StencilWidth
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Physical chart / buffered store boundary. Register 1 is still n
here; no square-root, zero bands or index directory are supplied. -/
namespace StencilStartup
open StencilCode StencilPort
open RollCode (Tape)
open TensorBlocks (Table)
open FiveStore (Mat)

structure Chart {F : Type} (t : Table) (n A : Nat) (M : Mat F) (x : Tape F) : Prop where
  positive : 0<n
  physical : x.ix 0=64*n
  logical : x.ix 1=n
  base : x.ix 9=A
  limit : x.ix 21=A+64*n*(64*n)
  reserve : RollRoute.reserve t≤A
  room : header t+8+12*(64*n)≤A
  data : ∀ i, i<64*n → ∀ j, j<64*n → x.mem (A+i*(64*n)+j)=M i j

def directory (t : Table) (n : Nat) := header t+8+3*(64*n)

def placements (d : Nat) : List Atom := [.mov d 0,.mov (d+7) 1,.set (d+4) (d+8)]
def seed (d : Nat) :=
  ((block (placements d) ;;ₜ StencilBump.cmd (d+4) 0) ;;ₜ .atom (.mov (d+5) (d+4))) ;;ₜ
    StencilBump.cmd (d+5) 0
def publish (t : Table) := StencilRefresh.cmd t ;;ₜ .atom (.set 9 0)
def cmd (t : Table) := ((StencilWidth.cmd ;;ₜ seed (header t)) ;;ₜ publish t) ;;ₜ StencilInstall.cmd t
def fee (n : Nat) := 512*(64*n)^2
end StencilStartup
