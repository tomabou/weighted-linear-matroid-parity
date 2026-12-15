import WordSpotStage
namespace WordRAM.Native.Spot
open Mixed Ordinary ParityCode ParityPrice Lean.Grind Probe Dense Threaded WordPairMachine
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {b f m t n pc done hit addr base x y l r : Nat}
  {H : File b} {σ τ : State b f} {v : Nat → ParityPrice.Lex P}
  {R w u : Nat} {M : Nat → Int} {V : Store}
  {C : Codec F f} {I : InputROM b f} {prog : List Code}


open WordFredman
open ParityGuard ForestLine.Executable PortChart.Exit.RoundState.Rotor
open Exact (look solves Solves scale opposite)
variable {a : Sheet F P} {inp : Input F P} {T : TensorBlocks.Table} {h : Enabled T sc inp a}
  {j d s t K : Nat} {role : Role} {xs : List Cell} {name : Cell → Nat}
  {dec : Coord → Option Nat}


open Alarm (legs Ground quotePair Label)
open Virtual (vector prices)
open Virtual.Feed (Quoted Map firstKey highKey rows plus)
open WordClockMin (hgt o pair both score task)
open WordAudit.Clock.Cuts (launch)
open Alarm (raw admitted)
variable {A:Virtual.Feed.Map} {L U:Nat→Nat} {lane:Bool} {p N i:Nat}


open WordAudit.Clock (united Broadcast)
open WordAudit.Clock.Agenda (population pointer aliasOf)
open Alarm (bankKey)
open Consult Consult.Track.Live
open Consult.Alias (AliasHeader)
open RollCode (Tape)
variable {D l:Nat} {X:Tape F} {sender js:List Nat} {owner:Cell→Nat}



open FieldCPU StencilCode WordAudit.Clock.Agenda
open RollCode (pack)
variable {Y Z:Tape F} {control:Ctrl F P} {S:FiveStore.Store F} {stage top:Nat}


open StencilRelink (Buffer)
open PortBill (physical)
open ParityMachine (put)
open RollCode (setI)
variable {front back:List Code} {ret:Nat} {weights:Ix b→Word b} {tab:TensorBlocks.Table}

/-- Both probes reuse the tree job space. Select the senders' half or
full label list and that role's roster, then run the same median walk. -/
def setup (lane:Bool) := [Atom.mov 8 40,.mov 10 41,
  .mov 11 (if lane then 42 else 43),.mov 12 (if lane then 37 else 38),
  .mov 27 (if lane then 44 else 45)]
def loadCode (lane:Bool) := block (setup lane) ;;ₜ Build.whole

structure ReadyTree (X:Tape F) (a:Sheet F P) (b f n D N p d:Nat) (A:Virtual.Feed.Map)
    (lane:Bool):Prop extends Cabinet X a b n D N p A where
  cur:X.ix 27=recBase D N lane
  loaded:LoadedTree X b f (D+108*N) (D+60*N) (grow d 0 (senders a D N p A lane))

theorem generate (q:Cabinet X a b n D N p A) (lane:Bool) (fit:(population a).length<2^d)
    (small:Small b n) (buf:Buffer tab S N w D X)
    (head:StencilPort.header tab≤D) (space:D+120*N≤X.ix (StencilPort.header tab+1)):
    ∃Y,Runs (loadCode lane) X Y (18+Build.fee d (population a).length) ∧
      Buffer tab S N w D Y ∧ ReadyTree Y a b f n D N p d A lane ∧
      D+120*N≤Y.ix (StencilPort.header tab+1) ∧
      (∀i,high D N i→Y.ix i=X.ix i):=by
  let B:=StencilCode.after X (setup lane)
  have run:Runs (block (setup lane)) X B 5:=straight _ _
  have pos:=q.pos
  have pop:=q.pop
  have start:B.ix 8=D+90*N:=q.tree
  have root:B.ix 10=D+108*N:=q.root
  have read:B.ix 11=sendBase D N lane:=by cases lane<;>exact q.fromReg _
  have endAt:B.ix 12=sendBase D N lane+2*(population a).length:=by cases lane<;>exact q.endReg _
  have roster:B.ix 27=recBase D N lane:=by cases lane<;>exact q.recReg _
  have lo:46≤StencilPort.header tab:=by
    unfold StencilPort.header RollRowRoute.fence RollRowRoute.bank RollRoute.base;omega
  have keep (i:Nat) (ok:i<7 ∨ i=9 ∨ 28≤i):B.ix i=X.ix i:=by
    simp [B,setup,StencilCode.after,StencilCode.act,setI,ParityMachine.put];grind
  have temp:Buffer tab S N w D B:=by
    refine Arena.preserve buf (fun i pin=>keep i ?_) rfl
    unfold Arena.pinned at pin;omega
  have highB:D+120*N≤B.ix (StencilPort.header tab+1):=by rw [keep _ (by omega)];exact space
  have table:=q.move (Y:=B) (Nat.le_refl _) (fun i h=>keep i (.inr (.inr (Nat.le_of_lt h.1))))
  have sp:Build.Layout B (senders a D N p A lane).length:=by
    have l:D+112*N≤sendBase D N lane:=by unfold sendBase;split<;>omega
    rw [sendLen];constructor<;>omega
  have data:Build.Values B (B.ix 11) (D+60*N) (senders a D N p A lane):=by
    rw [read];exact table.values lane
  have lim:=q.hi
  obtain ⟨Y,r,e⟩:=Build.generate (f:=f) sp (by rw [sendLen];exact fit)
    (small.down (by rw [sendLen];omega)) data
  have out:=e.buffer sp temp (by omega) (by rw [sendLen];omega)
  have survive(i:Nat) (ok:i=27 ∨ high D N i):
      Y.ix i=B.ix i:=by
    unfold high at ok
    apply e.keep i (by unfold Build.quiet;omega) (by omega)
    rw [sendLen];omega
  have mapped:=table.move (Y:=Y) (Nat.le_refl _) (fun i h=>survive i (.inr h))
  have tree:=e.tree
  rw [root] at tree
  rw [sendLen] at r
  refine ⟨Y,?_,out,⟨mapped,(survive _ (.inl rfl)).trans roster,tree⟩,?_,fun i h=>(survive i (.inr h)).trans (keep i (.inr (.inr (Nat.le_of_lt h.1))))⟩
  · rw [show 18+Build.fee d (population a).length=5+(13+Build.fee d (population a).length) by omega]
    exact run.seq r
  rw [survive _ (by unfold high;omega)]
  exact highB

#print axioms generate
end WordRAM.Native.Spot
