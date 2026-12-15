import WordRosterRoll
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

open WordGram
open Consult.Roster (Slot)
variable {D₀ : Nat→Nat} {L₀ : Nat→Nat→Int} {dec : Coord→Option Nat}

def queued (T : TensorBlocks.Table) (front back : List Code) :=
  cycleAt T front (Roster.rollAt (endPC T front)++back)

def highFront (T : TensorBlocks.Table) (front : List Code) :=
  restarted T front++Roster.rollAt (endPC T front)

theorem highEq (T : TensorBlocks.Table) (front back : List Code) :
    queued T front back=highFront T front++back:=by
  rw [queued,tailEq,highFront,List.append_assoc]

theorem highPC (T : TensorBlocks.Table) (front : List Code) :
    (highFront T front).length=endPC T front+16:=by
  rw [highFront,List.length_append,endEq,Roster.rollLength]

theorem prefixQueued (T : TensorBlocks.Table) (front back : List Code) :
    ∃ suffix,queued T front back=front++suffix :=
  coldPrefix _ _ _

structure High (H : File b) (sc : Scalars P) (s : Sheet F P) (D : Nat→Nat) (L : Nat→Nat→Int)
    (dec : Coord→Option Nat) (V : Store) (M : Nat→Int) (m R : Nat) : Prop where
  small : Small b m
  blocks : Small b (2*R)
  live : Repack.Active.Live s.harvest H.main D m
  slots : ∀i∈axes s,Slot sc M V dec m (D i) (s.book.p i) (L i)

theorem highIssue (C : Codec F f) (weights : Ix b→Word b)
    (h : Closed T sc u (contactAt c).x X H name Q V M m R w K t)
    (cash : Accounted H u sc (contactAt c).x r dir)
    (old : High H sc (contactAt c).x D₀ L₀ dec V M m R)
    (pre : Start (queued T front back) u (pack x X front.length) n)
    (space : Small b (n+8484*u.n+27)) (busy : 0<(after c).debt u) :
    ∃(L G B : File b) (Y : Tape F) (i : Nat),
      Native.Run C (env C u weights) (queued T front back)
        (state C H (pack x X front.length)) (.step (state C B (pack x Y (highFront T front).length))) i ∧
      i≤60000*(u.n*u.n)+(112+Repack.Active.fee R ((axes (after c)).length+1) w) ∧
      Start (queued T front back) u (pack x Y (highFront T front).length) (n+8484*u.n+27) ∧
      Received H L Q u sc (contactAt c).x V M m R w K ∧ Roster.Done L G c dir ∧
      Roster.PackedRoll G B c D₀ L₀ dec V M R w K ∧
      Debt.Frame X Y ∧ Y.ix 14=(contactAt c).x.debt u ∧ Y.ix 15=2 ∧
      Directory b t (directory T u.n) (physical u.n) Y (contactAt c).x.line name ∧
      Y.ix (header T)=physical u.n ∧ Seal.kept (directory T u.n) (physical u.n) u Y := by
  obtain ⟨L,G,Y,j,run,le,ready,recv,post,tape⟩:=issue (back:=Roster.rollAt (endPC T front)++back)
    C weights h cash pre (space.down (by omega)) busy
  obtain ⟨en,_⟩:=h.roster
  have lim:=Nat.le_trans le (upper en busy)
  have pos : endPC T front≤n+8484*u.n+11:=ready.moves.1
  have oldLive : Repack.Active.Live (contactAt c).x.harvest L.main D₀ m:=by
    refine ⟨old.live.zero,?_,old.live.bound⟩
    intro i mi;exact (recv.outside.pages 13 (recv.setup.space.down (by decide)) (by decide)
      (by decide) (by decide) _ _).trans (old.live.row i mi)
  let δ:=lower b C (pack x Y (endPC T front))
  have eq:=endEq T front
  obtain ⟨B,k,step,cost,roll⟩:=Roster.roll (C:=C) (I:=env C u weights) (σ:=δ)
    (restarted T front) back (space.down (by omega)) post recv.tab oldLive old.slots old.small old.blocks
  rw [eq] at step
  rw [Carry.lengths] at cost
  have elev : Start (queued T front back) u (pack x Y (highFront T front).length) (n+8484*u.n+27):=
    ⟨⟨by change (highFront T front).length≤_;rw [highPC];omega,
      fun i=>Nat.le_trans (ready.moves.2 i) (by omega)⟩,
      Nat.le_trans ready.prog (by omega),Nat.le_trans ready.rows (by omega),
      Nat.le_trans ready.pairs (by omega),Nat.le_trans ready.columns (by omega)⟩
  rw [highPC] at elev ⊢
  rw [tailEq] at run
  simp only [queued,tailEq] at elev ⊢
  rw [List.append_assoc] at step
  exact ⟨L,G,B,Y,_,run.append step,Nat.add_le_add lim cost,elev,recv,post,roll,tape⟩

#print axioms highIssue
end WordRAM.FieldCPU.Gift

