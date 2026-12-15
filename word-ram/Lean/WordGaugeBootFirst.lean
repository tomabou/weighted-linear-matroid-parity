import WordGaugeBootRotate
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

structure Start (D N : Nat) (X : Tape F) : Prop where
  low : 42≤D+11*N
  slot : ∀i,i<N→X.ix (Pane.key D N i)=address D N i
  next : X.ix 13=Pane.order D N 0
  zero : X.ix 12=Pane.key D N 0

def init := [Atom.set 11 0,.set 14 0,.set 15 0,.mov 16 12]
theorem beginAt (x : Start D N X) :
    let y:=StencilCode.after X init
    Wrote D N 0 [] X y ∧ y.ix 16=Pane.key D N 0 ∧ CursorAt D N 0 0 0 y := by
  have low:=x.low
  have stable (q : Nat) (h : q≤10 ∨ q=12 ∨ q=13 ∨ 17≤q) :
      (StencilCode.after X init).ix q=X.ix q := by
    simp [init,StencilCode.after,act,setI,ParityMachine.put,show q≠11 by omega,
      show q≠14 by omega,show q≠15 by omega,show q≠16 by omega]
  have r : ReadyAt D N 0 (StencilCode.after X init):=
    ⟨low,fun i m=>(stable _ (by unfold Pane.key;omega)).trans (x.slot i m),rfl,x.next⟩
  exact ⟨⟨r,rfl,fun _ h=>stable _ (by omega),fun _ h=>stable _ (by omega)⟩,x.zero,r,x.zero,rfl,rfl⟩

def restart := [Atom.mov 12 16,.set 14 0]
theorem back (x : ReadyAt D N j X) (k : X.ix 16=Pane.key D N 0) (s : X.ix 15=v) :
    let y:=StencilCode.after X restart
    Wrote D N j [] X y ∧ pass X y ∧ CursorAt D N j 0 v y := by
  have wi : Wrote D N j [] X (StencilCode.after X restart) := by
    refine stay x rfl ?_
    intro q l;simp [restart,StencilCode.after,act,setI,ParityMachine.put,show q≠12 by omega,
      show q≠14 by omega]
  refine ⟨wi,?_,wi.stop,k,rfl,s⟩
  intro q l h;simp [restart,StencilCode.after,act,setI,ParityMachine.put,show q≠12 by omega,
    show q≠14 by omega]

def first := block init ;;ₜ stream .skip 19 ;;ₜ launch ;;ₜ block restart ;;ₜ stream .skip 17
theorem firstRun (x : Start D N X) (o : oriented X l t r) (line : X.ix 19=l)
    (cnt : X.ix 17=c) (le : l<c) (wide : 2*c≤N) :
    ∃Y,Runs first X Y (38+10*c) ∧ Wrote D N 0 (seq [t,r] 0) X Y ∧
      Y.ix 16=Pane.key D N 0 ∧ CursorAt D N 2 (2*c) 0 Y := by
  obtain ⟨w₀,k₀,c₀⟩:=beginAt x
  obtain ⟨Y,rs,ws,fs,cs⟩:=play (g:=.skip) (l:=0) (o:=0) c₀ ((w₀.of 19 (by decide)).trans line)
    (by decide) (by omega) (by omega) (by decide) (by simp)
  have o' : oriented Y l t r:=by unfold oriented;rw [fs.at 22 (by decide),w₀.of 22 (by decide)];exact o
  obtain ⟨Z,rf,wf,ff,sf⟩:=front cs o' ((fs.at 19 (by decide)).trans ((w₀.of 19 (by decide)).trans line)) (by omega)
  have keyZ := ff.trans ((fs.at 16 (by decide)).trans k₀)
  obtain ⟨wb,fb,cb⟩:=back wf.stop keyZ sf
  have before := w₀.skip (ws.skip (wf.pad wb))
  obtain ⟨U,ru,wu,fu,cu⟩:=play (g:=.skip) (l:=0) (o:=0) cb ((before.of 17 (by decide)).trans cnt)
    (by decide) (by omega) wide (by decide) (by simp)
  refine ⟨U,((straight X init).seq (rs.seq (rf.seq ((straight _ restart).seq ru)))).mono ?_,
    before.pad wu,(fu.at 16 (by decide)).trans ((fb.at 16 (by decide)).trans keyZ),cu⟩
  simp only [init,restart,List.length_cons,List.length_nil,size];omega
#print axioms firstRun
end WordRAM.Native.Pane.Boot
