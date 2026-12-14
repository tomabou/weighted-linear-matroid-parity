import PortRefreshEpoch
import PortOrderEmit

/-! Stable, side-ordered endpoint streams. The addresses of the
associated role and endpoint records travel with the raw names.
B,N may be filled forward. D,E are right-aligned for prepending. -/
namespace PortStrips
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf)
open PortRoster (Roster)
open PortScanArena (Arena Protected mark)
open PortLaunch.Records (ptr)
open PortRole (bank Words)
open PortClockShift (code)
open ParityGuard (Role)
open PeelArray (Block)
set_option maxHeartbeats 2100000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {F P : Type} {x y z : Ctrl F P} {t : Table} {u : Input F P}
  {R n i j k p q l m : Nat} {xs ys : List Nat} {r : Roster} {a : Desk F P}

def base (n R : Nat) := R+32*physical n
def output (n R : Nat) := R+48*physical n
def stop (n R : Nat) := R+56*physical n
def slab (n R k : Nat) := base n R+8+3*physical n*k

def three (t : Table) (u : Input F P) (R i : Nat) :=
  [i,bank u.n R+i,ptr (queueBase t u) i]
def stream (t : Table) (u : Input F P) (R : Nat) (xs : List Nat) :=
  xs.flatMap (three t u R)

theorem len (t : Table) (u : Input F P) (R : Nat) (xs : List Nat) :
    (stream t u R xs).length=3*xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    rw [stream,List.flatMap_cons,List.length_append]
    rw [stream] at ih
    rw [ih,List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_comm]
    rfl

structure Strip (t : Table) (u : Input F P) (R k : Nat) (xs : List Nat) (x : Ctrl F P) : Prop where
  low : slab u.n R k ≤ x.index (base u.n R+2*k)
  high : x.index (base u.n R+2*k+1) ≤ slab u.n R (k+1)
  size : x.index (base u.n R+2*k+1)=x.index (base u.n R+2*k)+3*xs.length
  block : Block x.index (x.index (base u.n R+2*k)) (stream t u R xs)

structure Board (t : Table) (u : Input F P) (R : Nat) (a : Desk F P) (x : Ctrl F P) : Prop where
  pos : 0<u.n
  B : Strip t u R 0 a.shelf.B x
  D : Strip t u R 1 a.shelf.D x
  N : Strip t u R 2 a.shelf.N x
  E : Strip t u R 3 a.shelf.E x
  rows : x.index (base u.n R+3)=slab u.n R 2
  cols : x.index (base u.n R+7)=slab u.n R 4

def Preserved (n R : Nat) (x y : Ctrl F P) :=
  ∀ i,base n R≤i→i<output n R→y.index i=x.index i

theorem slabBounds (pos : 0<n) (bound : k<4) :
    base n R+8≤slab n R k ∧ slab n R (k+1)≤output n R := by
  have e := Nat.mul_le_mul_left (3*physical n) (show k+1≤4 from bound)
  unfold slab output base physical at *
  omega

theorem Strip.copy (g : Strip t u R k xs x) (pos : 0<u.n) (bound : k<4)
    (keep : Preserved u.n R x y) : Strip t u R k xs y := by
  obtain ⟨start,finish⟩ := slabBounds (R:=R) pos bound
  have a := g.low
  have b := g.high
  have c := g.size
  have eq := keep (base u.n R+2*k) (by omega) (by omega)
  have eq' := keep (base u.n R+2*k+1) (by omega) (by omega)
  refine ⟨by omega,by omega,by omega,?_⟩
  rw [eq]
  apply g.block.copy
  rw [len]
  intro j low high
  exact keep _ (by omega) (by omega)

theorem Board.copy (g : Board t u R a x) (keep : Preserved u.n R x y) : Board t u R a y := by
  have pos := g.pos
  refine ⟨pos,g.B.copy pos (by decide) keep,g.D.copy pos (by decide) keep,
    g.N.copy pos (by decide) keep,g.E.copy pos (by decide) keep,?_,?_⟩
  · exact (keep _ (by omega) (by unfold base output physical;omega)).trans g.rows
  exact (keep _ (by omega) (by unfold base output physical;omega)).trans g.cols

theorem Board.floor (g : Board t u R a x) : base u.n R+8≤output u.n R :=
  by have := g.pos;unfold base output physical;omega

#print axioms Board.copy
end PortStrips
