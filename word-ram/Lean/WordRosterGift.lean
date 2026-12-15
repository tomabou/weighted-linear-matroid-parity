import WordRosterResume
import WordFieldGiftRun
import WordFieldRosterStart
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

/-- Materialized bank at a contact *before* signed receipt is evaluated.
    In particular this interface asks for no next-mask/turn/pulse data. -/
structure Accounted (H : File b) (u : Input F P) (sc : Scalars P) (s : Sheet F P)
    (r : Nat) (dir : Nat→Nat) : Prop where
  rank : atReg H.env .hit u.m
  journal : Roster.Journal.State H.main s.harvest.board.B s.harvest.board.N s.harvest.ledger.cs
  current : Chrono.Index H.main (physical u.n) s.harvest.ledger
  ptr : Cash.Dir H.main (axes s) dir
  raw : InputAt sc (grand u) s H.main dir r 0
  cutoff : r≤spec (grand u)
  bound : ∀i∈axes s,6*grand u<dir i

theorem Accounted.access (a : Accounted H u sc s r dir) (en : Enabled T sc u s)
    (recv : Received H L Q u sc s V M m R w K)
    (room : Small b (2*PortController.span u+2*s.harvest.ledger.cs.length+1)) :
    Roster.Cold L s.harvest u ∧ Roster.SourceAt L.main s.harvest u (physical u.n) ∧
    Cash.Dir L.main (axes s) dir ∧ InputAt sc (grand u) s L.main dir r 0 := by
  have live:=recv.setup.toConst
  have q:=recv.outside
  have f₂:=q.pages 2 (live.space.down (by decide)) (by decide) (by decide) (by decide)
  have f₅:=q.pages 5 (live.space.down (by decide)) (by decide) (by decide) (by decide)
  have f₇:=q.pages 7 (live.space.down (by decide)) (by decide) (by decide) (by decide)
  have f₁₀:=q.pages 10 (live.space.down (by decide)) (by decide) (by decide) (by decide)
  have f₁₄:=q.pages 14 (live.space.down (by decide)) (by decide) (by decide) (by decide)
  have low (i : Nat) (lt : i<r) (X : ParityPrice.Lex P)
      (u₀ : Has sc H.main (grand u) i X) : Has sc L.main (grand u) i X := by
    obtain ⟨β,z,sh⟩:=u₀.present
    exact ⟨β,⟨z.addr,fun k mk=>(q.data i (Nat.lt_of_lt_of_le lt a.cutoff) k mk).trans
      (z.read _ mk),z.bound⟩,sh⟩
  have rank : atReg L.env .hit u.m:=by unfold atReg;rw [recv.hit];exact a.rank
  exact ⟨⟨live,rank,recv.countAt,(f₅ _ _).trans a.journal.count,room⟩,
    ⟨fun _ mj=>(f₁₄ _ _).trans (a.journal.left _ mj),fun _ mj=>(f₁₄ _ _).trans (a.journal.right _ mj),
      fun _ mj=>(f₁₄ _ _).trans (a.journal.keys _ mj),(WordOrbit.Packed.high en.legal en.reached).2,
      ⟨fun _ mk=>(f₂ _ _).trans (a.current.first _ mk),fun _ mk=>(f₂ _ _).trans (a.current.last _ mk),
        fun _ mk _ mi=>(f₇ _ _).trans (a.current.bits _ mk _ mi)⟩,recv.turns⟩,
    fun _ mi=>(f₁₀ _ _).trans (a.ptr _ mi),⟨fun i mi=>⟨(a.raw.base i mi).1,
      low _ (a.raw.base i mi).1 _ (a.raw.base i mi).2⟩,a.raw.zero.1,low _ a.raw.zero.1 _ a.raw.zero.2⟩⟩

def arm (T : TensorBlocks.Table) (front : List Code) (no : Nat) :=
  Pull.before T (dest T front no)++Pull.suffixAt (Pull.before T (dest T front no)).length

def landing (T : TensorBlocks.Table) (front : List Code) := (arm T front 0).length
def prefixAt (T : TensorBlocks.Table) (front : List Code) := arm T front (landing T front)

def cycleAt (T : TensorBlocks.Table) (front back : List Code) :=
  program T front (landing T front) (Roster.resume++back)

theorem prefixLen (T : TensorBlocks.Table) (front : List Code) :
    (prefixAt T front).length=landing T front:=by
  simp only [prefixAt,landing,arm,List.length_append,Pull.beforeLen,dest,Debt.visitLen]

theorem cycleEq (T : TensorBlocks.Table) (front back : List Code) :
    cycleAt T front back=prefixAt T front++Roster.resume++back:=by
  rw [cycleAt,program,Pull.programEq,prefixAt,arm];simp only [List.append_assoc]

#print axioms Accounted.access
#print axioms prefixLen
#print axioms cycleEq
end WordRAM.FieldCPU.Gift

