import PortStripsLane
import PortOrderTrack

/-! Indirect ordered strip selection; no logical row order is
reconstructed from the order of the immutable height banks. -/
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
open PortOrder (Emit spare pick pickRun)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {φ : Role} {ρ : Nat → Role}

open PortOrder (Pass)
open PortChart.Replay (many manyRun)
structure Window (t : Table) (u : Input F P) (R : Nat) (a : Desk F P)
    (x : Ctrl F P) : Prop where
  floor : 100≤R
  active : Board t u R a x
  bound : a.shelf.axes.length≤physical u.n
  words : Words u.n R x a
  high : output u.n R≤x.index 73
  first : x.index 56=base u.n R

theorem Window.same (h : Window t u R a x) (above : y.index 73≤bank u.n R)
    (le : x.index 73≤y.index 73)
    (keep : ∀ j,j=56 ∨ 100≤j → j<x.index 73 ∨ y.index 73≤j → y.index j=x.index j) :
    Window t u R a y := by
  have lo := h.floor
  have out := h.high
  have old := h.active.copy (y:=y) (fun _ b c=>
    keep _ (by unfold base at b;omega) (by omega))
  refine ⟨lo,old,h.bound,?_,by omega,(keep _ (.inl rfl) (by unfold output at out;omega)).trans h.first⟩
  intro i l
  exact (keep _ (by unfold bank;omega) (by omega)).trans (h.words i l)

theorem Window.emit (h : Window t u R a x) (g : Emit x y xs)
    (above : y.index 73≤bank u.n R) : Window t u R a y :=
  h.same above (by rw [g.stop];omega)
    (fun i l=>g.same i (by unfold spare;omega))

theorem Window.pass (h : Window t u R a x) (g : Pass x y i xs)
    (above : y.index 73≤bank u.n R) : Window t u R a y := by
  have := g.reg
  exact h.same above (by rw [g.stop];omega)
    (fun j l=>g.same j (by unfold spare;omega) (by omega))

def openAt (k : Nat) (φ : Role) :=
  (block [.mov 63 56] ;;ₚ many 63 (2*k)) ;;ₚ
  block [.mov 64 63,.inc 64,.get 64 64,.get 63 63,.lit 67 (code φ)]

theorem Window.enter (sc : Scalars P) (φ : Role)
    (h : Window t u R a x) (sl : Strip t u R k xs x) (small : k<4)
    (mem : xs⊆a.shelf.axes) (fit : x.index 73+xs.length≤bank u.n R) :
    ∃ y,Runs sc u (openAt k φ) x y (1+2*k+5) ∧ Emit x y [] ∧
      Ready t u R a.s.g.role φ xs y := by
  let b := setI x 63 (x.index 56)
  let c := setI b 63 (b.index 63+2*k)
  let ops : List Atom := [.mov 64 63,.inc 64,.get 64 64,.get 63 63,.lit 67 (code φ)]
  let y := after sc c ops
  have lo := h.floor
  have out := h.high
  have hi : 100≤x.index 73 := by unfold output at out;omega
  have frame : Emit x y [] := by
    unfold y ops
    simp only [after,act]
    unfold c b
    repeat' apply Emit.set (ok:=by unfold spare;decide) (ne:=by decide)
    exact Emit.id hi
  have addr : c.index 63=base u.n R+2*k := congrArg (·+2*k) h.first
  have readReg (j) (bj : 100≤j) : c.index j=x.index j :=
    (set_ne _ _ (by omega)).trans (set_ne _ _ (by omega))
  have lb : 100≤base u.n R := by unfold base;omega
  have g := sl.low
  have last := sl.size
  obtain ⟨floor,top⟩ := slabBounds (R:=R) h.active.pos small
  have av := sl.high
  let d := setI c 64 (c.index 63)
  let e := setI d 64 (c.index 63+1)
  let f := setI e 64 (e.index (c.index 63+1))
  have start : y.index 63=x.index (base u.n R+2*k) := by
    change f.index (c.index 63)=_
    rw [addr]
    unfold f e d
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),readReg _ (by omega)]
  have finish : y.index 64=x.index (base u.n R+2*k+1) := by
    change e.index (c.index 63+1)=_
    rw [addr]
    unfold e d
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),readReg _ (by omega)]
  have run : Runs sc u (block [.mov 63 56]) x b 1 := straight _ _ _ _
  have adv : Runs sc u (many 63 (2*k)) b c (2*k) := manyRun _ _ _ _ _
  have eq : y.index 73=x.index 73 := rfl
  refine ⟨y,(run.seq adv).seq (straight sc u c ops),frame,by omega,by omega,
    by omega,?_,rfl,by omega,?_⟩
  · rw [start]
    apply sl.block.copy
    rw [len]
    intro i b l
    exact frame.same _ (by unfold spare;omega) (by omega)
  intro i m
  have large : 100≤bank u.n R+i := by unfold bank;omega
  exact ⟨large,(frame.same _ (by unfold spare;omega) (by omega)).trans (h.words _ (mem m))⟩

def sectionCmd (k : Nat) (φ : Role) := openAt k φ ;;ₚ read

theorem Window.readRun (sc : Scalars P) (φ : Role)
    (h : Window t u R a x) (sl : Strip t u R k xs x) (small : k<4)
    (mem : xs⊆a.shelf.axes) (fit : x.index 73+xs.length≤bank u.n R) :
    ∃ y,Runs sc u (sectionCmd k φ) x y (13*xs.length+13) ∧
      Emit x y (selected a.s.g.role φ (queueBase t u) xs) := by
  obtain ⟨b,j,w,v⟩ := h.enter sc φ sl small mem fit
  obtain ⟨y,c,r⟩ := v.scan sc
  exact ⟨y,(j.seq c).mono (by omega),w.before r⟩

#print axioms Window.readRun
end PortStrips
