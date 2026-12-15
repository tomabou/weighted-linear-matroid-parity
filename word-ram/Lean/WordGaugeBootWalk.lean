import WordGaugeBootIO
namespace WordRAM.Native.Pane.Boot
open Ordinary Probe ParityCode Lean.Grind ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span nonbasis)
open WordRelative.Source WordOrbit.Packed WordOrbit.Address
open RollCode (Tape)
open PortBill (physical)
open PortPivot PortEvent SinglePortStart
open ParityPriceDigits (count)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400
variable {F P : Type} [Field F] [DecidableEq F]
  {u : Input F P} {x y : Sheet F P} {T : TensorBlocks.Table}
  {b D N n t i j z k p m l h c a q r : Nat} {d : Bid} {X Y Z : Tape F}
  {S : FiveStore.Store F}

open StencilCode
open RollCode (setI)
variable {xs ys : Entries} {v e o w : Nat}

structure CursorAt (D N j i v : Nat) (X : Tape F) : Prop extends ReadyAt D N j X, Aim D N i v X

def pass (X Y : Tape F) := ∀q,16≤q → q≤26 → Y.ix q=X.ix q
theorem pass.next (x : pass X Y) (y : pass Y Z) : pass X Z :=
  fun q a b=>(y q a b).trans (x q a b)

theorem CursorAt.put (x : CursorAt D N j i v X) (lt : i<N) :
    let y:= StencilCode.after X push
    Runs (block push) X y 7 ∧ Wrote D N j [(i,v)] X y ∧ pass X y ∧ CursorAt D N (j+1) i v y := by
  have ⟨p,f⟩:=pushRun x.toReadyAt x.toAim lt
  exact ⟨straight _ _,p,fun _ l r=>f _ (by unfold quiet;omega),p.stop,
    (f 12 (by unfold quiet;omega)).trans x.key,
    (f 14 (by unfold quiet;omega)).trans x.block,
    (f 15 (by unfold quiet;omega)).trans x.side⟩

theorem walk (x : CursorAt D N j i v X) (eq : i%2=0) :
    let y:=StencilCode.after X [.inc 12]
    Wrote D N j [] X y ∧ pass X y ∧ CursorAt D N j (i+1) v y := by
  have wi : Wrote D N j [] X (StencilCode.after X [.inc 12]) := by
    refine stay x.toReadyAt rfl ?_
    intro q l;simp [StencilCode.after,act,setI,ParityMachine.put,show q≠12 by omega]
  refine ⟨wi,?_,⟨wi.stop,?_,?_,x.side⟩⟩
  · intro q l r;simp [StencilCode.after,act,setI,ParityMachine.put,show q≠12 by omega]
  · change X.ix 12+1=_;rw [x.key];unfold Pane.key;omega
  · change X.ix 14=_;rw [x.block];omega

def bump := [Atom.inc 12,.inc 12,.inc 14]

theorem advance (x : CursorAt D N j i v X) :
    let y:=StencilCode.after X bump
    Wrote D N j [] X y ∧ pass X y ∧ CursorAt D N j (i+2) v y := by
  have wi : Wrote D N j [] X (StencilCode.after X bump) := by
    refine stay x.toReadyAt rfl ?_
    intro q l;simp [bump,StencilCode.after,act,setI,ParityMachine.put,show q≠12 by omega,show q≠14 by omega]
  refine ⟨wi,?_,⟨wi.stop,?_,?_,x.side⟩⟩
  · intro q l r;simp [bump,StencilCode.after,act,setI,ParityMachine.put,show q≠12 by omega,show q≠14 by omega]
  · change X.ix 12+2=_;rw [x.key];unfold Pane.key;omega
  · change X.ix 14+1=_;rw [x.block];omega

def twinEnd := [Atom.inc 12,.inc 14]

theorem restored (x : CursorAt D N j (i+1) v X) (eq : i%2=0) :
    let y:=StencilCode.after X twinEnd
    Wrote D N j [] X y ∧ pass X y ∧ CursorAt D N j (i+2) v y := by
  have wi : Wrote D N j [] X (StencilCode.after X twinEnd) := by
    refine stay x.toReadyAt rfl ?_
    intro q l;simp [twinEnd,StencilCode.after,act,setI,ParityMachine.put,show q≠12 by omega,show q≠14 by omega]
  refine ⟨wi,?_,⟨wi.stop,?_,?_,x.side⟩⟩
  · intro q l r;simp [twinEnd,StencilCode.after,act,setI,ParityMachine.put,show q≠12 by omega,show q≠14 by omega]
  · change X.ix 12+1=_;rw [x.key];unfold Pane.key;omega
  · change X.ix 14+1=_;rw [x.block];omega

inductive Mode where | skip | one | pair
def body : Mode→StencilCode.Cmd
  | .skip=>block bump
  | .one=>block push ;;ₜ block bump
  | .pair=>block push ;;ₜ block [.inc 12] ;;ₜ block push ;;ₜ block twinEnd
def one (i : Nat) : Mode→List Nat
  | .skip=>[]
  | .one=>[i]
  | .pair=>[i,i+1]
def size : Mode→Nat
  | .skip=>3
  | .one=>10
  | .pair=>17

theorem step (x : CursorAt D N j i v X) (g : Mode) (pair : g=.pair→i%2=0) (wide : i<N ∧ (g=.pair→i+1<N)) :
    ∃Y,Runs (body g) X Y (size g) ∧ Wrote D N j (seq (one i g) v) X Y ∧ pass X Y ∧
      CursorAt D N (j+(one i g).length) (i+2) v Y := by
  cases g with
  | skip =>exact ⟨_,straight X bump,advance x⟩
  | one =>
    obtain ⟨r,h,f,y⟩:=x.put wide.1
    obtain ⟨p,g,z⟩:=advance y
    exact ⟨_,r.seq (straight _ bump),h.pad p,f.next g,z⟩
  | pair =>
    obtain ⟨r,h,f,y⟩:=x.put wide.1
    obtain ⟨p,g,z⟩:=walk y (pair rfl)
    obtain ⟨r₂,h₂,f₂,y₂⟩:=z.put (wide.2 rfl)
    obtain ⟨p₂,g₂,z₂⟩:=restored y₂ (pair rfl)
    exact ⟨_,r.seq ((straight _ [.inc 12]).seq (r₂.seq (straight _ twinEnd))),
      (h.pad p).next (h₂.pad p₂),f.next (g.next (f₂.next g₂)),z₂⟩

#print axioms step
end WordRAM.Native.Pane.Boot
