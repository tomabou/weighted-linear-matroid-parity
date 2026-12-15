import WordBiasAppend
import WordClockExhausted
namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable WordRelative WordRelative.Signed
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordRadixTrace WordTags 
open PortController (grand)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {h : Enabled T sc u a} {x : a.line.desk.s.Sender}
  {o y : Nat→Int} {i j k : Nat}


namespace Origin
open Alarm (bias halfTag Label Ground)
open Stitch (putAt before Resident)
open Linear (Rule RoomFor)
open WordClockMin (hgt)
open WordSize (mainAxis maxPrice)
open WordBootAuxCPU (atPC)
variable {K n d : Nat} {X Y : ParityPrice.Lex P} {α β : Nat→Int}
    {z t : Int} {v : Coord→Int} {D : File b}

open Bias (Focused)
open Virtual (StateOf vector prices)
open WordAudit.Clock.Cap (Offer)
open WordBootGate (captureAt ownEnv captured)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open WordWide (lit)
variable {L R : Nat→Nat} {N : Nat} {left right : Adr}



open WordRAM.FieldCPU.Repair.Reseat (WiredHit Selected)
open ParityBud ParityRoute Reopen PortChart.Exit.RoundState
variable {τ:State b f} {J:File b} {ok : Rotor.Ready sc u a} {G E:PortLedger.Record}
    {bill:Bill} {post:Sheet F P}

theorem chargedOrigin (tr : Debit ok G post E bill) (tick : 0<bill.ticks)
    (clock : a.pre.time sc=some (WordClockMin.o a.pre + X)) :
    WordClockMin.o post= -X ∧ post.line.desk.shelf.B=a.pre.line.desk.shelf.B := by
  have eq (δ:ParityPrice.Lex P) (d:a.pre.time sc=some δ) :
      WordClockMin.o a.pre - δ= -X := by
    have e:=Option.some.inj (d.symm.trans clock)
    rw [e];grind only
  constructor
  · cases tr.event with
    | edit | join | rise => exact False.elim ((Nat.lt_irrefl 0) tick)
    | pulse _ _ _ p => exact eq _ p.event.timed
    | release c trail _ same names evt _ gate _ =>
      exact (WordRelative.release gate evt same names).origin.trans (eq _ evt.timed)
  rw [tr.basis]
  cases tr.event with
  | edit | join | rise => exact False.elim ((Nat.lt_irrefl 0) tick)
  | pulse _ trail _ _ | release _ trail _ _ _ _ _ _ _ => exact trail.structural.2.2.2.2.1.symm

def upgrade := issue (.ptr 10) (.ptr 11)

theorem installed (h:Enabled T sc u a) (input:WordSize.Axis.Integers sc u W)
    (size:maxPrice u W≤K) (step:ok.step=some post)
    (tr:Debit ok G post E bill) (tick:0<bill.ticks)
    (front tail:List Code) (pc:Small b (front.length+34)) (here:τ.pc.val=front.length)
    (sel:Selected sc a.pre τ X)
    (wire:WiredHit sc u a.pre σ τ H J dec N m r w K V M L R X)
    (cover:WordRoll.Covers dec (grand u))
    (room:RoomFor b 4 1 K w 1 1) (sm:Small b (m+1)) (low:Small b 66) :
    ∃D q V' M',Run C I (front++upgrade++tail) ⟨τ,J⟩
      (.step (atPC τ D (front.length+35))) q ∧ q≤fee r w m ∧
      TripleTable D V' M' (m+1) r w K ∧ ReadyAt D (m+1) ∧ Low32.Const D.env ∧
      D.main .gram=(put J.main .gram 13 0 1 m) .gram ∧
      get D.main .gram 13 0 1=m ∧
      Focused sc u post V' M' dec (m+1) m ∧
      Resident sc (Ground u) V' M' dec (m+1) m (WordClockMin.o post) ∧
      (∀l<m,V' l=V l ∧ M' l=M l) := by
  have small := (WordSize.localBound h.big h.even h.legal input (h.move step).reached).2.1.mono size
  obtain ⟨oo,bb⟩:=chargedOrigin tr tick sel.1
  have addr : go τ front.length=τ := by
    have e:idx b front.length=τ.pc:=by
      apply Fin.ext
      exact (idx_eq (pc.down (by omega))).trans here.symm
    simp [go,e]
  have start : atPC τ J front.length=⟨τ,J⟩:=by rw [atPC,addr]
  rw [←start]
  exact append front tail pc (actualIndirect (i:=10) (j:=11) wire.got)
    wire.price ⟨wire.row,wire.blk,wire.dig⟩ low
    (fun c l e=>List.mem_range.mpr (cover c l e)) oo bb small room sm

#print axioms installed
end Origin
end WordRAM.Native
