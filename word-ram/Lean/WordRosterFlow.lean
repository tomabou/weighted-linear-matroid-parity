import WordRosterGift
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



open Native.Low32
open WordRelative.Source (contactAt after)
open PortController (span)
open WordOrbit.Address (axes)
variable {c : Cursor sc u} {r : Nat} {dir : Nat→Nat}

def endPC (T : TensorBlocks.Table) (front : List Code) := landing T front+11

theorem issue (C : Codec F f) (weights : Ix b→Word b)
    (h : Closed T sc u (contactAt c).x X H name Q V M m R w K t)
    (cash : Accounted H u sc (contactAt c).x r dir)
    (pre : Start (cycleAt T front back) u (pack x X front.length) n)
    (space : Small b (n+8484*u.n+11)) (busy : 0<(after c).debt u) :
    ∃(L G : File b) (Y : Tape F) (i : Nat),
      Native.Run C (env C u weights) (cycleAt T front back)
        (state C H (pack x X front.length)) (.step (state C G (pack x Y (endPC T front)))) i ∧
      i≤8484*u.n+Roster.tariff u (after c).book.cs.length (axes (after c)).length ∧
      Start (cycleAt T front back) u (pack x Y (endPC T front)) (n+8484*u.n+11) ∧
      Received H L Q u sc (contactAt c).x V M m R w K ∧ Roster.Done L G c dir ∧
      Debt.Frame X Y ∧ Y.ix 14=(contactAt c).x.debt u ∧ Y.ix 15=2 ∧
      Directory b t (directory T u.n) (physical u.n) Y (contactAt c).x.line name ∧
      Y.ix (header T)=physical u.n ∧ Seal.kept (directory T u.n) (physical u.n) u Y := by
  obtain ⟨L,Y,j,run,le,ready,recv,tape⟩:=live (no:=landing T front) (back:=Roster.resume++back)
    C weights h pre (space.down (by omega)) busy
  obtain ⟨en,_⟩:=h.roster
  have source:=en.reached.renew busy
  obtain ⟨ok,_,_,_,_,act⟩:=source.authorized
  have dim : (axes (after c)).length≤6*grand u:=(ok.state.bounded act).2
  have eq:=PortController.totalColumns u en.even
  have ⟨card,order⟩:=Roster.dims c
  have pos:=h.limits.2.1
  have cnt:=h.limits.2.2.2
  unfold spec at cnt
  have room:=space.down (show 2*PortController.span u+2*(contactAt c).x.harvest.ledger.cs.length+1≤
      n+8484*u.n+11 by omega)
  obtain ⟨seed,src,ptr,rows⟩:=cash.access en recv room
  have atP : landing T front≤n+8484*u.n:=ready.moves.1
  have len:=prefixLen T front
  let σ:=lower b C (pack x Y (landing T front))
  obtain ⟨G,k,moved,bill,got⟩:=Roster.run (C:=C) (I:=env C u weights) (σ:=σ)
    (prefixAt T front) back (space.down (by omega)) seed src en source ptr
    (fun i mi=>Nat.lt_of_le_of_lt dim (cash.bound i mi)) rows
  rw [len,←cycleEq] at moved
  have next : Start (cycleAt T front back) u (pack x Y (endPC T front)) (n+8484*u.n+11):=
    ⟨⟨by change landing T front+11≤_;omega,fun t=>Nat.le_trans (ready.moves.2 t) (Nat.le_add_right ..)⟩,
      Nat.le_trans ready.prog (Nat.le_add_right ..),Nat.le_trans ready.rows (Nat.le_add_right ..),
      Nat.le_trans ready.pairs (Nat.le_add_right ..),Nat.le_trans ready.columns (Nat.le_add_right ..)⟩
  exact ⟨L,G,Y,_,run.append moved,Nat.add_le_add le bill,next,recv,got,tape⟩

#print axioms issue
end WordRAM.FieldCPU.Gift

