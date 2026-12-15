import WordAliasQuote
import WordThreadAffine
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

/-- Unlike the coarser macro bounds, these two constituents admit
direct individual table packing.  Use the signs for +H rather than
the -H queried in the separate static partner search. -/
def basic (z:Sheet F P) (i d:Nat) := -firstPrice z i d
def offset (z a:Sheet F P) (i:Nat) := -secondPrice z (WordOrbit.Raw.Affine.active a i) (WordOrbit.Raw.Affine.key a i)
def originRow (z:Sheet F P) (buf:Nat→Nat→Int) (n i d l:Nat) := -firstDigit z buf n i d l
def biasRow (z a:Sheet F P) (buf:Nat→Nat→Int) (n i:Nat) (p:Nat→Int) (l:Nat) :=
  -secondDigit z buf n (WordOrbit.Raw.Affine.active a i) (boss a i) p l

theorem ranges (h:Enabled T sc u a) (m:i∈axes a) (idle:role a i=.idle) :
    Tiny sc u 12 (a.book.p (boss a i)) ∧
    ∀p:Nat→Int,(∀l,-12≤p l ∧ p l≤12) → ∀l,
      (originRow z buf (grand u) i (boss a i) l).natAbs≤4 ∧
      (biasRow z a buf (grand u) i p l).natAbs≤16 := by
  obtain ⟨_,ma,role0,eq⟩:=WordOrbit.Raw.Affine.center h.reached.authorized.1 m idle
  have t:=exposed h.big h.even h.legal h.reached ma role0
  rw [eq] at t
  refine ⟨t,?_⟩
  intro p hp l
  rw [originRow,biasRow,Int.natAbs_neg,Int.natAbs_neg]
  exact smallPair _ _ _ _ _ _ hp l

theorem resolveIdle (h:Enabled T sc u a) (a₀:Ready sc u z) (stable:Stable z.book a)
    (bank:LowBank sc (grand u) z.book buf) (m:i∈axes a) (idle:role a i=.idle)
    (pt:Tagged sc (Ground u) (a.book.p (boss a i)) p) (hp:∀l,-12≤p l ∧ p l≤12)
    (valid:0<j) (room:j<N)
    (l:(WordSize.mainAxis sc).R (basic z i (boss a i)) (M (L j)))
    (r:(WordSize.mainAxis sc).R (offset z a i) (M (R j)))
    (vl:V (L j)=fill dec (originRow z buf (grand u) i (boss a i)))
    (vr:V (R j)=fill dec (biasRow z a buf (grand u) i p)) :
    Alarm.Label sc (Ground u) (vector V L R) (prices M L R) dec N j (hgt a i) := by
  obtain ⟨_,eq,t⟩:=WordOrbit.Raw.Affine.resolve h a₀ stable bank m idle
  obtain ⟨g,bound⟩:=t p pt hp
  refine ⟨⟨room,?_,_,g,?_,?_⟩,valid⟩
  · have value:= (WordSize.mainAxis sc).add l r
    have e:basic z i (boss a i)+offset z a i=hgt a i:=by unfold basic offset WordClockMin.hgt;grind only
    rw [e] at value;exact value
  · intro l;have:=bound l;omega
  funext c
  cases pos:dec c <;> simp [vector,vl,vr,fill,originRow,biasRow,value,pos] <;> omega

theorem preState {g:Bill} {D E:PortLedger.Record} {v:Ready sc u a}
    (tr:Debit v D z E g) (on:g.ticks=1) :
    a.pre.line.desk.s=a.line.desk.s ∧ axes a.pre=axes a := by
  cases tr.event with
  | edit | join | rise => contradiction
  | pulse _ trail _ _ =>exact ⟨trail.structural.1,trail.structural.2.2.2.1⟩
  | release _ trail _ _ _ _ _ _ _ =>exact ⟨trail.structural.1,trail.structural.2.2.2.1⟩

#print axioms resolveIdle
#print axioms preState
end Virtual
end WordRAM.Native

