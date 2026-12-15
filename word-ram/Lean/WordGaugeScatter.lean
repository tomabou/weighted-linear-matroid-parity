import WordGaugePhysical
/-! Fixed one-pass stores on the ordinary IX bank; the read-only packet
area follows the destination pane. Only scratch 10/12/13 is advanced. -/
namespace WordRAM.Native.Pane
open Ordinary Probe ParityCode Lean.Grind ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordRelative.Source WordOrbit.Packed WordOrbit.Address
open RollCode (Tape)
open PortBill (physical)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7200
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y : Sheet F P} {T : TensorBlocks.Table}
  {b D N n t i j z k p : Nat} {s : Frontline F P} {name : Nat→Nat} {X Y : Tape F}
  {S : FiveStore.Store F}

namespace Scatter
open StencilCode ParityMachine
open RollCode (setI pack)
abbrev Jobs := List (Nat×Nat)
def runIx (f : Nat→Nat) : Jobs→Nat→Nat
  | []=>f
  | p::ps=>runIx (ParityMachine.put f p.1 p.2) ps

def words : Jobs→List Nat
  | []=>[]
  | p::ps=>p.1::p.2::words ps

def Ink (X : Tape F) (r : Nat) : Jobs→Prop
  | []=>True
  | p::ps=>X.ix r=p.1 ∧ X.ix (r+1)=p.2 ∧ Ink X (r+2) ps

def Solid (l r : Nat) (jobs : Jobs) := ∀ p∈jobs,l≤p.1 ∧ p.1<r
def reserved (j : Nat) := j≠10 ∧ j≠12 ∧ j≠13
def line : List Atom := [.get 12 10,.inc 10,.get 13 10,.inc 10,.save 12 13]
def paint : StencilCode.Cmd := .loop 10 11 (block line)
variable {ps qs : Jobs} {l r : Nat} {f g : Nat→Nat}
theorem join (f : Nat→Nat) (xs ys : Jobs) :
    runIx f (xs++ys) = runIx (runIx f xs) ys := by
  induction xs generalizing f with
  | nil => rfl
  | cons p xs ih => exact ih _
theorem shadow (f : Nat→Nat) (ok : Solid l r ps) (out : j<l ∨ r≤j) : runIx f ps j=f j := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    have e:=ok p (List.mem_cons_self ..)
    rw [runIx,ih _ (fun q m=>ok q (List.mem_cons_of_mem _ m))]
    exact ite_eq_right (by omega)

theorem congr (eq : ∀i,reserved i → f i=g i) (ps : Jobs) :
    ∀i,reserved i → runIx f ps i=runIx g ps i := by
  induction ps generalizing f g with
  | nil=>exact eq
  | cons p ps ih =>
    apply ih
    intro i hi;unfold ParityMachine.put;split
    · rfl
    exact eq _ hi

theorem Ink.kept (src : Ink X r ps) (h : ∀i,r≤i→Y.ix i=X.ix i) : Ink Y r ps := by
  induction ps generalizing r with
  | nil=>trivial
  | cons p ps ih =>
    refine ⟨(h _ (by omega)).trans src.1,(h _ (by omega)).trans src.2.1,
      ih src.2.2 (fun i v=>h i (by omega))⟩

theorem first (X : Tape F) (src : 14≤X.ix 10) (dest : 14≤X.ix (X.ix 10)) :
    let Y:=StencilCode.after X line
    Y.ix 10=X.ix 10+2 ∧ Y.mem=X.mem ∧
    ∀i,reserved i → Y.ix i=ParityMachine.put X.ix (X.ix (X.ix 10)) (X.ix (X.ix 10+1)) i := by
  let Z:=StencilCode.after X [.get 12 10,.inc 10,.get 13 10,.inc 10]
  have lead : Z.ix 10=X.ix 10+2 := rfl
  have dst : Z.ix 12=X.ix (X.ix 10) := rfl
  have val : Z.ix 13=X.ix (X.ix 10+1) := by
    simp [Z,StencilCode.after,act,setI,ParityMachine.put,show X.ix 10+1≠12 by omega,show X.ix 10+1≠10 by omega]
  have old (i : Nat) (p : reserved i) : Z.ix i=X.ix i := by
    simp [Z,StencilCode.after,act,setI,ParityMachine.put,p.1,p.2.1,p.2.2]
  change (setI Z (Z.ix 12) (Z.ix 13)).ix 10 = _ ∧ _ ∧ _
  refine ⟨by simp [setI,ParityMachine.put,dst,show 10≠X.ix (X.ix 10) by omega,lead],rfl,?_⟩
  intro i hi
  change (setI Z (Z.ix 12) (Z.ix 13)).ix i=_
  simp only [setI,ParityMachine.put,dst,val,old i hi]

theorem paintRun (bound : 14≤l) (before : r≤X.ix 10) (wide : l≤r)
    (solid : Solid l r ps) (src : Ink X (X.ix 10) ps)
    (stop : X.ix 11=X.ix 10+2*ps.length) :
    ∃Y,Runs paint X Y (7*ps.length+1) ∧ Y.mem=X.mem ∧
      ∀i,reserved i → Y.ix i=runIx X.ix ps i := by
  induction ps generalizing X with
  | nil =>
    refine ⟨X,⟨_,.stop (by simpa using Nat.le_of_eq stop),by decide⟩,rfl,fun _ _=>rfl⟩
  | cons p ps ih =>
    let Z:=StencilCode.after X line
    have good:=solid p (List.mem_cons_self ..)
    have start:=src.1
    have words:=src.2.1
    obtain ⟨lead,same,goodIx⟩:=first X (by omega) (by omega)
    change Z.ix 10=_ at lead
    change ∀i,reserved i → Z.ix i=_ at goodIx
    rw [start,words] at goodIx
    have here : Z.ix 11=X.ix 11 := (goodIx 11 (by unfold reserved;decide)).trans (ite_eq_right (by omega))
    have tail : Ink Z (Z.ix 10) ps := by
      rw [lead]
      exact Ink.kept src.2.2 (fun i h=>(goodIx i (by unfold reserved;omega)).trans (ite_eq_right (by omega)))
    rw [List.length_cons] at stop
    obtain ⟨Y,⟨cost,e,le⟩,m,kept⟩:=ih (X:=Z) (by omega)
      (fun q h=>solid q (List.mem_cons_of_mem _ h)) tail (by omega)
    obtain ⟨j,v,lt⟩:=straight X line
    have : j≤5:=lt
    refine ⟨Y,⟨_,.again (by omega) v e,by rw [List.length_cons];omega⟩,m.trans same,?_⟩
    intro i hi
    exact (kept _ hi).trans (congr goodIx ps i hi)

#print axioms paintRun
end Scatter
end WordRAM.Native.Pane
