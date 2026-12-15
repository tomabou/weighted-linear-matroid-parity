import WordFieldDebtGate
namespace WordRAM.FieldCPU.Debt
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


def cut (T : TensorBlocks.Table) (p : Nat) := p+size (scan T)+1
def head (T : TensorBlocks.Table) (front : List Code) :=
  front++place (scan T) front.length (cut T front.length)
def program (T : TensorBlocks.Table) (front : List Code) (yes no : Nat) (back : List Code) :=
  link front (scan T) (cut T front.length) (fork yes no++back)

theorem length (T : TensorBlocks.Table) (front : List Code) :
    (head T front).length=cut T front.length := by
  simp [head,cut,place,StencilCode.length,Nat.add_assoc]

variable {yes no : Nat}

theorem route (C : Codec F f) (weights : Ix b→Word b)
    (legal : u.Legal) (a : PortChart.Exit.RoundState.Rotor.Ready sc u s) (c : Contact s)
    (table : Directory b t (directory T u.n) (physical u.n) X s.line name)
    (dim : X.ix (header T)=physical u.n)
    (archive : Seal.kept (directory T u.n) (physical u.n) u X)
    (pre : Start (program T front yes no back) u (pack x X front.length) n)
    (space : Small b (n+5780*u.n)) :
    let dst:= if (s.reenter sc u).debt u=0 then yes else no
    ∃Y j, Frame X Y ∧ Y.ix 14=s.debt u ∧ Y.ix 15=2 ∧
       Native.Run C (env C u weights) (program T front yes no back)
         (state C H (pack x X front.length)) (.step (state C H (pack x Y dst))) j ∧
       Start (program T front yes no back) u (pack x Y dst) (n+j) ∧ j≤5780*u.n := by
  intro dst
  let q:=program T front yes no back
  let pc:=cut T front.length
  have first : q.getD pc (.ordinary .abort)=.ordinary (.le (.reg 14) (.reg 15) yes) := by
    change (head T front++(fork yes no++back)).getD (cut T front.length) _=_
    rw [←length]
    simp [List.getD,fork]
  have last : q.getD (pc+1) (.ordinary .abort)=.ordinary (.jump no) := by
    change (head T front++(fork yes no++back)).getD (cut T front.length+1) _=_
    rw [←length]
    simp [List.getD,fork]
  obtain ⟨Y,g,v,h,k⟩:=account a c table dim archive
  have bound:=charge_le legal
  obtain ⟨j,sm,p,r⟩:=FieldCPU.run sc C H weights front (fork yes no++back) pc g pre
    (space.down (by omega))
  have pos : front.length+size (scan T)≤n+j:=p.moves.1
  have st : Start q u (pack x Y pc) (n+j+1) :=
    ⟨⟨Nat.succ_le_succ pos,fun i=>Nat.le_succ_of_le (p.moves.2 i)⟩,
      Nat.le_succ_of_le p.prog,Nat.le_succ_of_le p.rows,Nat.le_succ_of_le p.pairs,
      Nat.le_succ_of_le p.columns⟩
  have drop : s.debt u=(s.reenter sc u).debt u+2:=(WordAudit.renewal a c).compact.drop
  obtain ⟨i,le,z,t⟩:=split (H:=H) C weights sc rfl first last (h.trans drop) k st
    (space.down (by omega))
  exact ⟨Y,_,v,h,k,r.append t,by rw [show n+(j+1+i)=n+j+1+i by omega];exact z,by omega⟩

#print axioms route
end WordRAM.FieldCPU.Debt
