import WordAliasIdle
import WordAliasWrite
import WordClockFeed
namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable WordRelative WordRelative.Signed
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordRadixTrace WordTags 
open PortController (grand)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {h : Enabled T sc u a} {x : a.line.desk.s.Sender}
  {o y : Nat→Int} {i j k : Nat}

variable {K : Nat} {ls : List Nat} {X Y Z : Lex P} {α β γ η : Nat→Int}

namespace Virtual
open WordRAM.Alias (Registry expand)
variable {N:Nat} {L R:Nat→Nat}


open WordOrbit.Raw (Stable LowBank)
open WordOrbit.Raw.Affine
open WordOrbit.Address (axes)
open WordClockMin (role hgt)
open Alarm (Ground)
variable {buf:Nat→Nat→Int} {z:Sheet F P} {p:Nat→Int}


open WordAudit.Clock
variable {name:Nat→Nat} {side:Bool}

structure IdleRows (sc:Scalars P) (u:Input F P) (z a:Sheet F P)
    (buf:Nat→Nat→Int) (V:Store) (M:Nat→Int) (L R name:Nat→Nat) (N:Nat)
    (dec:Coord→Option Nat) : Prop where
  slots: ∀i∈axes a, role a i=.idle →
    0<name i ∧ name i<N ∧
    (WordSize.mainAxis sc).R (basic z i (boss a i)) (M (L (name i))) ∧
    (WordSize.mainAxis sc).R (offset z a i) (M (R (name i))) ∧
    V (L (name i))=fill dec (originRow z buf (grand u) i (boss a i)) ∧
    ∃ p, Tagged sc (Ground u) (a.book.p (boss a i)) p ∧ (∀l,-12≤p l ∧ p l≤12) ∧
      V (R (name i))=fill dec (biasRow z a buf (grand u) i p)

theorem booked {y:Sheet F P} {g:Bill} {D E:PortLedger.Record} {v:Ready sc u a}
    (tr:Debit v D y E g) (on:g.ticks=1)
    (h:Enabled T sc u a) (a₀:Ready sc u z) (stable:Stable z.book a)
    (bank:LowBank sc (grand u) z.book buf)
    (rows:IdleRows sc u z a buf V M L R name N dec)
    (st:StateOf H V M m r w K L R N)
    (order:(WordRAM.order r w).filterMap dec=(List.range (grand u)).reverse)
    (covers:∀c j,dec c=some j → j∈List.range (grand u))
    (size:Small b (8*K)) (room:Room b 8 1 16 w) :
    Equipped a.pre false side H name dec N r w (grand u) K (vector V L R) (prices M L R) sc := by
  refine ⟨st.table,?_,order,covers,size,room⟩
  intro i hit
  obtain ⟨ma,status,neg⟩:=Alarm.laneInfo hit
  have idle:role a.pre i=.idle:=by grind
  obtain ⟨eq,axesEq⟩:=preState tr on
  have live:i∈axes a:=by rw [←axesEq];exact ma
  unfold role at idle
  rw [eq] at idle
  obtain ⟨lo,top,left,right,l,p,tiny,bound,d⟩:=rows.slots i live idle
  change Alarm.Label _ _ _ _ _ _ _ (a.pre.line.desk.s.g.h i)
  rw [eq]
  exact resolveIdle h a₀ stable bank live idle tiny bound lo top left right l d

#print axioms booked
end Virtual
end WordRAM.Native


