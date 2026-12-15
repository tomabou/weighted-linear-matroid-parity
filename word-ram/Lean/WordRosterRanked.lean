import WordRosterRank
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

open Roster.Previous (decodeAt addr decodeLen decodeRun)


structure AtContact (H : File b) (sc : Scalars P) (u : Input F P) (s : Sheet F P)
    (D : Nat→Nat) (L : Nat→Nat→Int) (V : Store) (M : Nat→Int) (m R w : Nat) : Prop where
  src : Roster.Journal.Placed H.main s
  cur : Chrono.Index H.main (physical u.n) s.book
  high : High H sc s D L (desc w (grand u)) V M m R
  raw : WordRoll.Raw sc u s.harvest L

def leadRank (T : TensorBlocks.Table) (front : List Code) := front++rankCode T
def rankReady (T : TensorBlocks.Table) (front back : List Code) :=
  loaded T (leadRank T front) back
def basePC (T : TensorBlocks.Table) (front : List Code) := highFront T (leadLow (leadRank T front))

theorem rankPrefix (T : TensorBlocks.Table) (front back : List Code) :
    ∃tail, rankReady T front back=front++tail:=by
  obtain ⟨tail,h⟩:=prefixLoaded T (leadRank T front) back
  exact ⟨_,h.trans (List.append_assoc ..)⟩

theorem rankEq (T : TensorBlocks.Table) (front back : List Code) :
    rankReady T front back=basePC T front++back:=loadedEq ..

theorem leadRankLen (T : TensorBlocks.Table) (front : List Code) :
    (leadRank T front).length=front.length+6:=by rw [leadRank,List.length_append,rankLen]

theorem rankRun (C : Codec F f) (weights : Ix b→Word b)
    (h : Closed T sc u s X H name Q V M m R w K t)
    (src : AtContact H sc u s D₀ L₀ V M m R w)
    (pre : Start (rankReady T front back) u (pack x X front.length) n)
    (space : Small b (n+66*u.n)) (head : Small b (header T)) :
    ∃(B : File b), Native.Run C (env C u weights) (rankReady T front back)
      (state C H (pack x X front.length))
      (.step (state C B (pack x X (leadRank T front).length))) 22 ∧
      Start (rankReady T front back) u (pack x X (leadRank T front).length) (n+6) ∧
      Closed T sc u s X B name Q V M m R w K t ∧ B.main=H.main ∧ SourceRows B sc u s D₀ L₀ V M m R w:=by
  have pos:=h.limits.2.1
  have lim:=h.limits.2.2.2
  unfold spec at lim
  have room : front.length≤n:=pre.moves.1
  let σ:=lower b C (pack x X front.length)
  have capture (i : Nat) (v : Small b i) : labelAt σ (.reg i)=X.ix i:=by
    change (WordRAM.idx b (X.ix (WordRAM.idx b i).val)).val=_
    have used : X.ix i≤n:=pre.moves.2 i
    rw [idx_eq v,idx_eq (space.down (by omega))]
  obtain ⟨tail,z⟩:=prefixLoaded T (leadRank T front) back
  obtain ⟨B,e,d,r,q⟩:=rankAt (C:=C) (I:=env C u weights) front tail (space.down (by omega))
    h ((capture _ head).trans h.dim) ((capture 16 (space.down (by omega))).trans h.sizeAt)
    (space.down (by omega)) (space.down (by omega))
  have next : Start (rankReady T front back) u (pack x X (leadRank T front).length) (n+6):=
    ⟨⟨by change (leadRank T front).length≤_;rw [leadRankLen];omega,
      fun i=>Nat.le_trans (pre.moves.2 i) (by omega)⟩,
      Nat.le_trans pre.prog (by omega),Nat.le_trans pre.rows (by omega),
      Nat.le_trans pre.pairs (by omega),Nat.le_trans pre.columns (by omega)⟩
  refine ⟨B,?_,next,d,q,r,by rw [q];exact src.src,by rw [q];exact src.cur,
    ⟨src.high.small,src.high.blocks,by rw [q];exact src.high.live,src.high.slots⟩,src.raw⟩
  rw [rankReady,z,leadRankLen];exact e

theorem rankDone (C : Codec F f) (weights : Ix b→Word b)
    (h : Closed T sc u s X H name Q V M m R w K t)
    (src : AtContact H sc u s D₀ L₀ V M m R w)
    (empty : x.result=[])
    (pre : Start (rankReady T front back) u (pack x X front.length) n)
    (space : Small b (n+14400*(u.n*u.n)+35)) (head : Small b (header T))
    (done : (s.reenter sc u).debt u=0) :
    ∃o j, Native.Run C (env C u weights) (rankReady T front back)
      (state C H (pack x X front.length)) (.finish o) j ∧
      reveal o=s.harvest.result sc u ∧ j≤22400*(u.n*u.n)+22 ∧ u.right (reveal o) :=by
  have pos:=h.limits.2.1
  have sq : u.n≤u.n*u.n:=by simpa using Nat.mul_le_mul_right u.n pos
  obtain ⟨A,e,next,a,_,live⟩:=rankRun C weights h src pre (space.down (by omega)) head
  obtain ⟨o,j,t,z,lim,valid⟩:=loadedFinish (front:=leadRank T front) (back:=back)
    C weights a live empty next (space.down (by omega)) done
  exact ⟨o,_,e.append t,z,by omega,valid⟩

#print axioms rankRun
#print axioms rankDone
end WordRAM.FieldCPU.Gift

