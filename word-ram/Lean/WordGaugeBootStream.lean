import WordGaugeBootWalk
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

def route (l h o : Nat) : Mode→List Nat
  | .skip=>[]
  | .one=>singles l h o
  | .pair=>doubles l h
def stream (g : Mode) (r : Nat) := StencilCode.Cmd.loop 14 r (body g)

theorem route_succ {g : Mode} (lt : l<h) (pair : g=.pair → o=0) :
    route l h o g = one (2*l+o) g ++ route (l+1) h o g := by
  cases g with
  | skip=>rfl
  | one=>
    simp only [route,one,singles,show h-l=h-(l+1)+1 by omega,List.range'_succ,List.map_cons];rfl
  | pair=>
    simp only [route,one,doubles,pair rfl,show 2*h-2*l=2*h-2*(l+1)+1+1 by omega,
      List.range'_succ,show 2*l+1+1=2*(l+1) by omega];rfl

@[simp] theorem length_seq (ns : List Nat) (v : Nat) : (seq ns v).length=ns.length := by simp [seq]
theorem seq_append (ns ms : List Nat) (v : Nat) : seq (ns++ms) v=seq ns v++seq ms v :=List.map_append
theorem play {g : Mode} (x : CursorAt D N j (2*l+o) v X) (hr : X.ix r=h)
    (reg : 17≤r ∧ r≤22) (le : l≤h) (wide : 2*h≤N) (off : o≤1) (pair : g=.pair→o=0) :
    ∃Y,Runs (stream g r) X Y ((h-l)*(size g+2)+1) ∧ Wrote D N j (seq (route l h o g) v) X Y ∧
      pass X Y ∧ CursorAt D N (j+(route l h o g).length) (2*h+o) v Y := by
  suffices aux : ∀n,h=l+n →
      ∃Y,Runs (stream g r) X Y ((h-l)*(size g+2)+1) ∧ Wrote D N j (seq (route l h o g) v) X Y ∧
        pass X Y ∧ CursorAt D N (j+(route l h o g).length) (2*h+o) v Y from aux _ (Nat.add_sub_of_le le).symm
  intro n
  induction n generalizing X j l with
  | zero =>
    intro he;have eq : l=h:=by omega
    subst l
    have emp : route h h o g=[]:=by cases g <;> simp [route,doubles,singles]
    rw [emp,Nat.sub_self,Nat.zero_mul]
    have blk:=x.block
    exact ⟨X,⟨_,.stop (by omega),by decide⟩,x.toReadyAt.id,fun _ _ _=>rfl,x⟩
  | succ n ih =>
    intro he
    have blk:=x.block
    obtain ⟨Z,⟨a,p,u⟩,w,f,c⟩:=step x g (fun eg=>by rw [pair eg];omega) ⟨by omega,fun eg=>by rw [pair eg];omega⟩
    rw [show 2*l+o+2=2*(l+1)+o by omega] at c
    obtain ⟨Y,⟨b,t,hb⟩,w',f',c'⟩:=ih c ((f r (by omega) (by omega)).trans hr) (by omega) (by omega)
    rw [route_succ (by omega : l<h) pair,seq_append,List.length_append,←Nat.add_assoc]
    refine ⟨Y,⟨_,.again (by omega) p t,?_⟩,w.next (by rw [length_seq];exact w'),f.next f',c'⟩
    rw [show h-l=h-(l+1)+1 by omega,Nat.succ_mul];omega

#print axioms play
end WordRAM.Native.Pane.Boot
