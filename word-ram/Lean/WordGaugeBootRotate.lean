import WordGaugeBootStream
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

theorem Wrote.skip (x : Wrote D N j [] X Y) (y : Wrote D N j xs Y Z) : Wrote D N j xs X Z :=
  x.next y

theorem Wrote.of (x : Wrote D N j xs X Y) (q : Nat) (k : 17≤q ∧ q≤22) : Y.ix q=X.ix q :=
  x.fixed _ (Or.inr k)

theorem pass.at (f : pass X Y) (q : Nat) (k : 16≤q ∧ q≤26) : Y.ix q=X.ix q := f _ k.1 k.2

def jump (rk rb v : Nat) := [Atom.mov 12 rk,.mov 14 rb,.set 15 v]
def send (rk rb v : Nat) := block (jump rk rb v) ;;ₜ block push
theorem point {rk rb : Nat} (x : ReadyAt D N j X) (k : X.ix rk=Pane.key D N i)
    (b : X.ix rb=i/2) (nb : rb≠12) (v : Nat) :
    let y:=StencilCode.after X (jump rk rb v)
    Wrote D N j [] X y ∧ pass X y ∧ CursorAt D N j i v y := by
  have wi : Wrote D N j [] X (StencilCode.after X (jump rk rb v)) := by
    refine stay x rfl ?_
    intro q l;simp [jump,StencilCode.after,act,setI,ParityMachine.put,show q≠12 by omega,
      show q≠14 by omega,show q≠15 by omega]
  refine ⟨wi,?_,wi.stop,k,?_,rfl⟩
  · intro q l h;simp [jump,StencilCode.after,act,setI,ParityMachine.put,show q≠12 by omega,
      show q≠14 by omega,show q≠15 by omega]
  simp [jump,StencilCode.after,act,setI,ParityMachine.put,nb,b]

theorem shoot {rk rb : Nat} (x : ReadyAt D N j X) (k : X.ix rk=Pane.key D N i)
    (b : X.ix rb=i/2) (nb : rb≠12) (v : Nat) (lt : i<N) :
    ∃Y,Runs (send rk rb v) X Y 10 ∧ Wrote D N j [(i,v)] X Y ∧ pass X Y ∧ Y.ix 15=v := by
  obtain ⟨w,f,c⟩:=point x k b nb v
  obtain ⟨r,w',f',endp⟩:=c.put lt
  exact ⟨_,(straight X _).seq r,w.skip w',f.next f',endp.side⟩

def select := [Atom.mov 24 12,.mov 25 12,.inc 25,.set 23 0]
def swap := [Atom.mov 24 25,.mov 25 12,.inc 23]
def turn := block select ;;ₜ StencilCode.Cmd.loop 23 22 (block swap)
def oriented (X : Tape F) (l t r : Nat) :=
   (X.ix 22=0 ∧ t=2*l+1 ∧ r=2*l) ∨ (X.ix 22=1 ∧ t=2*l ∧ r=2*l+1)

theorem rotate (x : CursorAt D N j (2*l) 0 X) (o : oriented X l t r) :
    ∃Y,Runs turn X Y 10 ∧ Wrote D N j [] X Y ∧ Y.ix 16=X.ix 16 ∧
      Y.ix 25=Pane.key D N t ∧ Y.ix 24=Pane.key D N r := by
  let z:=StencilCode.after X select
  have base : Wrote D N j [] X z := by
    refine stay x.toReadyAt rfl ?_
    intro q a
    simp [z,select,StencilCode.after,act,setI,ParityMachine.put,show q≠23 by omega,
      show q≠24 by omega,show q≠25 by omega]
  have p : z.ix 24=Pane.key D N (2*l):=x.key
  have n : z.ix 25=Pane.key D N (2*l+1):=by
    change X.ix 12+1=_
    rw [x.key];unfold Pane.key;omega
  have b : z.ix 23=0:=rfl
  have e : z.ix 22=X.ix 22:=rfl
  rcases o with ⟨off,rfl,rfl⟩|⟨on,rfl,rfl⟩
  · exact ⟨z,((straight X select).seq (show Runs (.loop 23 22 (block swap)) z z 1 from
      ⟨_,.stop (by omega),by decide⟩)).mono (by decide),base,rfl,n,p⟩
  let y:=StencilCode.after z swap
  have add : Wrote D N j [] z y := by
    refine stay base.stop rfl ?_
    intro q a;simp [y,swap,StencilCode.after,act,setI,ParityMachine.put,show q≠23 by omega,
      show q≠24 by omega,show q≠25 by omega]
  have b' : y.ix 23=1:=rfl
  have e' : y.ix 22=X.ix 22:=rfl
  obtain ⟨j,h,jj⟩:=straight z swap
  have bound : j≤3:=jj
  exact ⟨y,(straight X select).seq (show Runs (.loop 23 22 (block swap)) z y 6 from
    ⟨_,.again (by omega) h (.stop (show y.ix 22≤y.ix 23 from by omega)),by omega⟩),base.pad add,rfl,x.key,n⟩

def launch := turn ;;ₜ send 25 19 0 ;;ₜ send 24 19 0
theorem front (x : CursorAt D N 0 (2*l) 0 X) (o : oriented X l t r) (line : X.ix 19=l)
    (lt : 2*l+1<N) :
    ∃Y,Runs launch X Y 30 ∧ Wrote D N 0 (seq [t,r] 0) X Y ∧ Y.ix 16=X.ix 16 ∧ Y.ix 15=0 := by
  obtain ⟨Y,run,wi,f,t₀,r₀⟩:=rotate x o
  unfold oriented at o
  obtain ⟨Z,left,w,g,_⟩:=shoot wi.stop t₀ ((wi.of 19 (by decide)).trans (by omega)) (by decide) 0 (by omega)
  obtain ⟨U,right,h,k,last⟩:=shoot w.stop ((g.at 24 (by decide)).trans r₀)
    ((g.at 19 (by decide)).trans ((wi.of 19 (by decide)).trans (by omega))) (by decide) 0 (by omega)
  exact ⟨U,run.seq (left.seq right),wi.skip (w.next h),
    (k.at 16 (by decide)).trans ((g.at 16 (by decide)).trans f),last⟩

#print axioms front
end WordRAM.Native.Pane.Boot
