import WordRosterDecoder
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

structure SourceRows (H : File b) (sc : Scalars P) (u : Input F P) (s : Sheet F P)
    (D : Nat→Nat) (L : Nat→Nat→Int) (V : Store) (M : Nat→Int) (m R w : Nat) : Prop where
  rank : atReg H.env .hit u.m
  src : Roster.Journal.Placed H.main s
  cur : Chrono.Index H.main (physical u.n) s.book
  high : High H sc s D L (desc w (grand u)) V M m R
  raw : WordRoll.Raw sc u s.harvest L

def leadLow (front : List Code) := front++decodeAt front.length

theorem leadLowLen (front : List Code) : (leadLow front).length=front.length+29:=by
  rw [leadLow,List.length_append,decodeLen]

def loaded (T : TensorBlocks.Table) (front back : List Code) := queued T (leadLow front) back

theorem prefixLoaded (T : TensorBlocks.Table) (front back : List Code) :
    ∃suffix, loaded T front back=front++suffix:=by
  obtain ⟨z,h⟩:=prefixQueued T (leadLow front) back
  exact ⟨_, h.trans (List.append_assoc ..)⟩

theorem loadedEq (T : TensorBlocks.Table) (front back : List Code) :
    loaded T front back=highFront T (leadLow front)++back:=highEq .. 

theorem loadAt (C : Codec F f) (weights : Ix b→Word b)
    (h : Closed T sc u s X H name Q V M m R w K t)
    (src : SourceRows H sc u s D₀ L₀ V M m R w)
    (pre : Start (loaded T front back) u (pack x X front.length) n)
    (space : Small b (n+66*u.n)) :
    ∃(B : File b) (j : Nat), Native.Run C (env C u weights) (loaded T front back)
      (state C H (pack x X front.length)) (.step (state C B (pack x X (leadLow front).length))) j ∧
      j≤8000*(u.n*u.n) ∧ Start (loaded T front back) u (pack x X (leadLow front).length) (n+29) ∧
      Closed T sc u s X B name Q V M m R w K t ∧
      Roster.Previous.Frame H.main B.main ∧ Accounted B u sc s (14*grand u+1) (addr u s) ∧
      High B sc s D₀ L₀ (desc w (grand u)) V M m R :=by
  obtain ⟨en,_⟩:=h.roster
  obtain ⟨ok,_,_,_,_,act⟩:=en.reached.authorized
  have dim : (axes s).length≤6*grand u:=(ok.state.bounded act).2
  have eq:=PortController.totalColumns u en.even
  have card:=(PortChart.Exit.Compact.Indexed.station ok.state.mounted.st ok.state.even).all.length_eq
  rw [PortChart.Exit.Compact.count] at card
  change PortController.span u+2*s.book.cs.length=(axes s).length at card
  have legal:=en.legal
  have pos:=Nat.lt_of_lt_of_le legal.1 legal.2.1
  have countSz : ParityPriceDigits.count u≤u.n:=by have:=legal.2.1;unfold ParityPriceDigits.count Input.n at *;omega
  have g : grand u≤2*u.n:=by have:=legal.2.1;unfold grand;omega
  have ng : 0<grand u:=by have:=en.big;unfold grand;omega
  have room : front.length≤n:=pre.moves.1
  have high : physical u.n≤n:=h.dim ▸ (show X.ix (header T)≤n from pre.moves.2 _)
  have bound (i : Nat) (mi : i∈axes s) : Small b (i+1):=by
    have z:=(WordOrbit.Packed.high legal en.reached).2 i mi
    exact space.down (by omega)
  let σ:=lower b C (pack x X front.length)
  have cnt : labelAt σ (.reg 16)=grand u:=by
    change (WordRAM.idx b (X.ix (WordRAM.idx b 16).val)).val=_
    have used : X.ix 16≤n:=pre.moves.2 16
    rw [idx_eq (space.down (show 16≤n+66*u.n by omega)),idx_eq (space.down (show X.ix 16≤n+66*u.n by omega)),h.sizeAt]
  obtain ⟨tail,z⟩:=prefixQueued T (leadLow front) back
  obtain ⟨B,j,e,le,frame,cash,old,tab⟩:=decodeRun (C:=C) (I:=env C u weights) front tail
    (space.down (by omega)) h.ready (WordAudit.renewal h.ready h.touch).restart.contact
    src.src src.cur src.rank cnt (space.down (by omega)) (space.down (by omega))
    (space.down (by omega)) dim bound ng src.high h.tab src.raw h.cap h.width
  have cap : j≤8000*(u.n*u.n):=by
    have sq : u.n≤u.n*u.n:=by simpa using Nat.mul_le_mul_right u.n pos
    have mul:=Nat.mul_le_mul (show 121+48*grand u≤217*u.n by omega)
      (show (axes s).length≤12*u.n by omega)
    rw [Nat.mul_assoc 217, Nat.mul_left_comm u.n,←Nat.mul_assoc] at mul
    unfold Roster.Previous.tariff Roster.Previous.feeEnd at le
    omega
  have next : Start (loaded T front back) u (pack x X (leadLow front).length) (n+29):=
    ⟨⟨by change (leadLow front).length≤_;rw [leadLowLen];omega,
      fun i=>Nat.le_trans (pre.moves.2 i) (by omega)⟩,
      Nat.le_trans pre.prog (by omega),Nat.le_trans pre.rows (by omega),
      Nat.le_trans pre.pairs (by omega),Nat.le_trans pre.columns (by omega)⟩
  refine ⟨B,j,?_,cap,next,
    ⟨h.ready,h.touch,h.table,h.bound,h.dim,h.archive,h.origin,h.sizeAt,h.width,h.cap,tab,h.roster⟩,
    frame,cash,old⟩
  rw [loaded,z,leadLowLen]
  exact e

#print axioms loadAt
end WordRAM.FieldCPU.Gift

