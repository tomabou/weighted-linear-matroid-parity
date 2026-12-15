import WordFieldGiftJoint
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


theorem live (C : Codec F f) (weights : Ix b→Word b)
    (h : Closed T sc u s X H name Q V M m R w K t)
    (pre : Start (program T front no back) u (pack x X front.length) n)
    (space : Small b (n+8484*u.n)) (busy : 0<(s.reenter sc u).debt u) :
    ∃(L : File b) (Y : Tape F) (i : Nat),
      Native.Run C (env C u weights) (program T front no back)
        (state C H (pack x X front.length)) (.step (state C L (pack x Y no))) i ∧
      i≤8484*u.n ∧ Start (program T front no back) u (pack x Y no) (n+8484*u.n) ∧
      Received H L Q u sc s V M m R w K ∧ Debt.Frame X Y ∧ Y.ix 14=s.debt u ∧ Y.ix 15=2 ∧
      Directory b t (directory T u.n) (physical u.n) Y s.line name ∧
      Y.ix (header T)=physical u.n ∧ Seal.kept (directory T u.n) (physical u.n) u Y := by
  simpa only [ite_eq_right (Nat.ne_of_gt busy)] using joint C weights h pre space

theorem finish (C : Codec F f) (weights : Ix b→Word b)
    (h : Closed T sc u s X H name Q V M m R w K t)
    (empty : x.result=[])
    (pre : Start (program T front no back) u (pack x X front.length) n)
    (space : Small b (n+14400*(u.n*u.n))) (done : (s.reenter sc u).debt u=0) :
    ∃o j, Native.Run C (env C u weights) (program T front no back)
      (state C H (pack x X front.length)) (.finish o) j ∧
      reveal o=s.harvest.result sc u ∧ j≤14400*(u.n*u.n) ∧ u.right (reveal o) := by
  obtain ⟨legal,pos,_⟩:=h.limits
  have sq : u.n≤u.n*u.n:=by simpa using Nat.mul_le_mul_right u.n pos
  have o:=joint C weights h pre (space.down (by omega))
  simp only [done,ite_true] at o
  obtain ⟨L,Y,j,r,l,p,used,_,_,_,table,g,k⟩:=o
  have bill:=Pull.total_le legal
  change Start (Pull.program T (dest T front no) back) u _ _ at p
  obtain ⟨ans,i,out,got,le⟩:=Pull.opened C weights legal h.ready h.touch table h.bound
    g k used.banked empty p (space.down (by omega))
  have valid : u.right (s.harvest.result sc u):=(WordAudit.renewal h.ready h.touch).compact.terminal done
  exact ⟨_,_,r.append out,got,by omega,by rw [got];exact valid⟩

#print axioms live
#print axioms finish
end WordRAM.FieldCPU.Gift
