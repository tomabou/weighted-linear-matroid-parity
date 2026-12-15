import WordFieldGiftStage
namespace WordRAM.FieldCPU.Gift
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open PortController (grand)
open ParityPriceDigits (count)
open ParityMachine (put)
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortEpoch.Physical.Sparse (reals)
open WordOrbit (Contact)
open Native.Pane (Directory)
open RollCode (Tape pack)
set_option maxHeartbeats 1700000
set_option maxRecDepth 7800
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f n j k pc t d R i : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H G L : File b} {weights : Ix b→Word b}
  {x y z : Ctrl F P} {q : List Code} {s : Sheet F P}
  {X : Tape F} {name : Nat→Nat} {D N : Nat} {front back : List Code}
  {α : Nat→Int}

open PortBill (physical)
open StencilStartup (directory)
open StencilPort (header)
open StencilCode
open RollCode (setI)
open PortChart.Exit (graph)
open ForestLine.Executable
variable {T : TensorBlocks.Table} {Y Z : Tape F} {l : Nat}

open Native.Low32.Salary
open Native.Low32.Salary.Carry.Switch (receive dispatch spanAt)
open Native.Low32.Salary.Gather (Setup desc)
open Consult.Roster (Common Slots)
open WordFredman (Cell)

variable {V : Store} {M ot : Nat→Int} {en : Enabled T sc u s} {Q : Slots}
  {owner : Cell→Nat} {role : ParityGuard.Role} {w m K : Nat}


variable {no : Nat}


open WordBootAuxCPU (atPC)
open WordBootGate (save captureAt ownEnv captured)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open Native.Low32.Salary.Carry.Switch.Residual (Dues Outside grant sizeGrant)
variable {σ : State b f} {I : InputROM b f}


def dest (T : TensorBlocks.Table) (front : List Code) (no : Nat) :=
  Debt.visit T (lead front) no

def program (T : TensorBlocks.Table) (front : List Code) (no : Nat) (back : List Code) :=
  Pull.program T (dest T front no) back

theorem divide (T : TensorBlocks.Table) (front : List Code) (no : Nat) (back : List Code) :
    ∃ tail,program T front no back=Debt.program T (lead front) (dest T front no).length no tail := by
  rw [dest,Debt.visitLen]
  let h:=Debt.visit T (lead front) no
  let tail:=place (Pull.load T) h.length (Pull.destAt T h.length)++
    (Pull.suffixAt (Pull.destAt T h.length)++back)
  refine ⟨tail,?_⟩
  unfold program Pull.program
  rw [link,List.append_assoc]
  change h++tail=Debt.head T (lead front)++(Debt.fork (Debt.cut T (lead front).length+2) no++tail)
  exact List.append_assoc _ _ _

theorem prep (T : TensorBlocks.Table) (front : List Code) (no : Nat) (back : List Code) :
    ∃ tail,program T front no back=lead front++tail := by
  obtain ⟨tail,h⟩:=divide T front no back
  rw [h]
  simp only [Debt.program,link,List.append_assoc]
  exact ⟨_,rfl⟩

structure Closed (T : TensorBlocks.Table) (sc : Scalars P) (u : Input F P) (s : Sheet F P)
    (X : Tape F) (H : File b) (name : Nat→Nat) (Q : Slots)
    (V : Store) (M : Nat→Int) (m R w K t : Nat) : Prop where
  ready : PortChart.Exit.RoundState.Rotor.Ready sc u s
  touch : Contact s
  table : Directory b t (directory T u.n) (physical u.n) X s.line name
  bound : ∀i∈s.line.desk.shelf.axes,name i<physical u.n
  dim : X.ix (header T)=physical u.n
  archive : Seal.kept (directory T u.n) (physical u.n) u X
  origin : X.ix 23=Q.origin
  sizeAt : X.ix 16=grand u
  width : 0<w
  cap : grand u≤R*w
  tab : TripleTable H V M m R w K
  roster : ∃ (en : Enabled T sc u s) (role : ParityGuard.Role) (ot : Nat→Int) (owner : Cell→Nat),
    Common en Q role (desc w (grand u)) R w m M V ot owner

theorem Closed.limits (h : Closed T sc u s X H name Q V M m R w K t) :
    u.Legal ∧ 1≤u.n ∧ cost u ≤ 2704*u.n ∧ spec (grand u)≤4010*u.n := by
  obtain ⟨en,_⟩:=h.roster
  have legal:=en.legal
  have pos:=Nat.lt_of_lt_of_le legal.1 legal.2.1
  have cnt : count u≤u.n := by have:=legal.2.1;unfold count Input.n at *;omega
  have tot : grand u≤2*u.n := by have:=legal.2.1;unfold grand;omega
  exact ⟨legal,pos,by unfold cost;omega,by unfold spec;omega⟩

theorem joint (C : Codec F f) (weights : Ix b→Word b)
    (h : Closed T sc u s X H name Q V M m R w K t)
    (pre : Start (program T front no back) u (pack x X front.length) n)
    (space : Small b (n+8484*u.n)) :
    let dst:=if (s.reenter sc u).debt u=0 then (dest T front no).length else no
    ∃(L : File b) (Y : Tape F) (i : Nat),
      Native.Run C (env C u weights) (program T front no back)
        (state C H (pack x X front.length)) (.step (state C L (pack x Y dst))) i ∧
      i≤8484*u.n ∧ Start (program T front no back) u (pack x Y dst) (n+8484*u.n) ∧
      Received H L Q u sc s V M m R w K ∧ Debt.Frame X Y ∧ Y.ix 14=s.debt u ∧ Y.ix 15=2 ∧
      Directory b t (directory T u.n) (physical u.n) Y s.line name ∧
      Y.ix (header T)=physical u.n ∧ Seal.kept (directory T u.n) (physical u.n) u Y := by
  intro dst
  obtain ⟨legal,pos,bill,range⟩:=h.limits
  obtain ⟨en,role,ot,owner,common⟩:=h.roster
  obtain ⟨tail,eq⟩:=prep T front no back
  rw [eq] at pre
  obtain ⟨L,i,run,le,st,issued⟩:=stage C weights h.ready h.touch h.origin h.sizeAt h.width h.cap h.tab
    common pre (space.down (by omega))
  rw [←eq] at run st
  obtain ⟨post,e⟩:=divide T front no back
  rw [e] at st
  obtain ⟨Y,j,f,d,two,path,next,ratio⟩:=Debt.route (H:=L) C weights legal h.ready h.touch h.table
    h.dim h.archive st (space.down (by omega))
  rw [←e] at path next
  refine ⟨L,Y,i+j,run.append path,by omega,?_,issued,f,d,two,Debt.directoryOn h.table f,
    f.resident h.dim h.archive⟩
  have l : n+20+j≤n+8484*u.n:=by omega
  exact ⟨⟨Nat.le_trans next.moves.1 l,fun k=>Nat.le_trans (next.moves.2 k) l⟩,
    Nat.le_trans next.prog l,Nat.le_trans next.rows l,Nat.le_trans next.pairs l,
    Nat.le_trans next.columns l⟩

#print axioms joint
end WordRAM.FieldCPU.Gift
