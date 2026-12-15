import WordRosterRelay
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


open WordRoll.Buckets (Job cuts)
open WordSize (maxPrice)
open Carry (remaining)
open Native.Linear (RoomFor)
variable {W : Nat}

open WordRoll.Buckets (rate)

open WordRoll.Buckets (freeBound)

open WordRoll.Buckets (Revalued startAt finishAt)
open WordRoll (moved)
variable {A B E : File b}

structure Warmed (c : Cursor sc u) (H B : File b) (L₀ : Nat→Nat→Int) (R w K : Nat) : Prop where
  prices : InputAt sc (grand u) (after c) B.main Ingest.dir (physical u.n+1) 0
  index : Flat.Index B.main (after c).book (axes (after c)) Ingest.dir (physical u.n+1)
  prev : Ingest.previousAt (contactAt c).x.harvest u B.main (remaining (contactAt c).x.harvest u)
  labels : ∀j<cuts (contactAt c).x.harvest,
    get B.main .gram 5 (j+1) 5=WordOrbit.Packed.old (contactAt c).x.harvest j
  turns : ∀j<cuts (contactAt c).x.harvest,
    get B.main .gram 5 (j+1) 7=Ingest.sw (contactAt c).x.harvest j
  roster : ∀j<(axes (after c)).length,
    get B.main .gram 5 (j+1) 6=Ingest.dir (Flat.atAxis (axes (after c)) j)
  history : ∀p,p=7∨p=15→∀i j,get B.main .gram p i j=get H.main .gram p i j
  reg : Repack.Active.Published B (remaining (contactAt c).x.harvest u) (finishAt (contactAt c).x.harvest u)
  dir : Repack.Active.Directory B.main (fun i=>startAt (contactAt c).x.harvest u+i)
    (axes (after c)) (finishAt (contactAt c).x.harvest u)
  raw : WordRoll.Raw sc u (after c).harvest (moved (contactAt c).x.harvest u L₀)
  slots : ∃V M, TripleTable B V M (finishAt (contactAt c).x.harvest u) R w K ∧
    Slot sc M V (desc w (grand u)) (finishAt (contactAt c).x.harvest u) 0 0 (fun _=>0) ∧
    ∀i∈axes (after c),Slot sc M V (desc w (grand u)) (finishAt (contactAt c).x.harvest u)
      (startAt (contactAt c).x.harvest u+i) ((after c).book.p i) (moved (contactAt c).x.harvest u L₀ i)

theorem warm (frame : Roster.Previous.Frame H.main A.main)
    (recv : Received A L Q u sc (contactAt c).x V M m R w K)
    (post : Roster.Done L G c (addr u (contactAt c).x))
    (e : Revalued c G B L₀ (desc w (grand u)) R w K) :
    Warmed c H B L₀ R w K :=by
  have space:=e.reg.fixed.space
  have cop (p : Nat) (z : p≤12) := e.keep p (space.down (by omega)) (by omega) (by omega)
  have has (i : Nat) (a : ParityPrice.Lex P) (v : Has sc G.main (grand u) i a) :
      Has sc B.main (grand u) i a:=by
    obtain ⟨f,p,w⟩:=v.present
    exact ⟨_,⟨p.addr,fun _ mi=>(cop 0 (by decide) _ _).trans (p.read _ mi),p.bound⟩,w⟩
  refine ⟨⟨fun i mi=>⟨(post.prices.base i mi).1,has _ _ (post.prices.base i mi).2⟩,
    post.prices.zero.1,has _ _ post.prices.zero.2⟩,
    ⟨post.index.dim,
     fun _ mj=>(cop 2 (by decide) _ _).trans (post.index.lhs _ mj),
     fun _ mj=>(cop 2 (by decide) _ _).trans (post.index.rhs _ mj),
     fun _ mj=>(cop 2 (by decide) _ _).trans (post.index.tipAt _ mj),
     fun _ mj=>(cop 3 (by decide) _ _).trans (post.index.ptr _ mj),
     fun _ mj _ mi=>(cop 4 (by decide) _ _).trans (post.index.mask _ mj _ mi)⟩,
    fun _ mi=>(cop 5 (by decide) _ _).trans (post.view.prev _ mi),
    fun _ mj=>(cop 5 (by decide) _ _).trans (post.labels _ mj),
    fun _ mj=>(cop 5 (by decide) _ _).trans (post.turns _ mj),
    fun _ mj=>(cop 5 (by decide) _ _).trans (post.roster _ mj),
    ?_,e.reg,e.dir,e.raw,e.slots⟩
  intro p hp i j
  have sp:=space.down (show p≤66 by omega)
  rw [e.keep _ sp (by omega) (by omega),post.pages _ sp (by omega),
    recv.outside.pages _ sp (by omega) (by omega) (by omega),
    frame.fresh space p (by omega) (by omega) (by omega) (by omega)]

#print axioms warm
end WordRAM.FieldCPU.Gift

