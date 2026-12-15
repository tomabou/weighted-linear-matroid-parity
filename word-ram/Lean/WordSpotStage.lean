import WordSpotRows
import WordThreadGenerate
import WordSpotPlan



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


/-- High controls and both sorted streams live through either lookup. -/
def high (D N i:Nat) := 28<i ∧ (i<D+90*N ∨ D+110*N≤i)
def sendBase (D N:Nat) (lane:Bool):=if lane then D+112*N else D+114*N
def recBase (D N:Nat) (lane:Bool):=if lane then D+82*N else D+86*N
def kind (lane:Bool):Role:=if lane then .plus else .idle
def senders (a:Sheet F P) (D N p:Nat) (A:Virtual.Feed.Map) (lane:Bool):=
  (population a).map (token D N p A (kind lane))

structure Cabinet (X:Tape F) (a:Sheet F P) (b n D N p:Nat) (A:Virtual.Feed.Map):Prop where
  pos:0<N
  size:3*(task a).xs.length≤N
  hi:D+120*N≤n
  low:p≤52*N
  panel:PanelAt a b n D N A X
  tree:X.ix 40=D+90*N
  root:X.ix 41=D+108*N
  fromReg:∀lane:Bool,X.ix (if lane then 42 else 43)=sendBase D N lane
  endReg:∀lane:Bool,X.ix (if lane then 37 else 38)=sendBase D N lane+2*(population a).length
  recReg:∀lane:Bool,X.ix (if lane then 44 else 45)=recBase D N lane
  values:∀lane:Bool,Build.Values X (sendBase D N lane) (D+60*N) (senders a D N p A lane)
  entries:∀lane:Bool,Receivers a X D N p (recBase D N lane) A (a.line.desk.domain (kind lane))

theorem Cabinet.domain (q:Cabinet X a b n D N p A) (role:Role):
    3*(a.line.desk.domain role).length≤N:=
  Nat.le_trans (Nat.mul_le_mul_left 3 (show (a.line.desk.domain role).length≤(task a).xs.length
    from List.length_filter_le _ _)) q.size

theorem Cabinet.pop (q:Cabinet X a b n D N p A):
    3*(population a).length≤N:=by
  rw [(sorted a).exactList.length_eq]
  exact q.domain .plus

@[simp] theorem sendLen (a:Sheet F P) (D N p:Nat) (A:Virtual.Feed.Map) (lane:Bool):
    (senders a D N p A lane).length=(population a).length:=by simp [senders]

theorem Cabinet.move (q:Cabinet X a b n D N p A) (le:n≤stage)
    (keep:∀i,high D N i→Y.ix i=X.ix i):Cabinet Y a b stage D N p A:=by
  have pos:=q.pos
  have lo:=q.panel.lo
  have eq (i) (v:29≤i) (u:i≤45):Y.ix i=X.ix i:=keep i (by unfold high;omega)
  refine ⟨pos,q.size,Nat.le_trans q.hi le,q.low,?_,(eq _ (by decide) (by decide)).trans q.tree,
    (eq _ (by decide) (by decide)).trans q.root,?_,?_,?_,?_,?_⟩
  · refine ⟨q.panel.inject,q.panel.bound,lo,?_,q.panel.cap,?_⟩
    · intro i m
      have s:=q.panel.header i m
      have hi:=q.panel.bound i m
      refine ⟨s.base,Nat.le_trans s.endAt le,s.cap,?_,?_,?_,Nat.le_trans s.limit le⟩
      · rw [keep _ (by unfold high Pane.address;omega)];exact s.block
      · rw [keep _ (by unfold high Pane.address;omega)];exact s.row
      · rw [keep _ (by unfold high Pane.address;omega)];exact s.label
    intro i m
    have hi:=q.panel.bound i m
    rw [keep _ (by unfold high pointer;omega)]
    exact q.panel.shadow _ m
  · intro c;rw [eq _ (by cases c<;>decide) (by cases c<;>decide),q.fromReg]
  · intro c;rw [eq _ (by cases c<;>decide) (by cases c<;>decide),q.endReg]
  · intro c;rw [eq _ (by cases c<;>decide) (by cases c<;>decide),q.recReg]
  · intro c j z mem
    have l:D+112*N≤sendBase D N c:=by unfold sendBase;split<;>omega
    rw [keep _ (by unfold high;omega),keep _ (by unfold high;omega)]
    exact q.values _ _ _ mem
  intro c
  have s:=q.domain (kind c)
  have l:D+82*N≤recBase D N c ∧ recBase D N c≤D+86*N:=by unfold recBase;split<;>omega
  constructor
  · intro j i mem
    have lt:j<(a.line.desk.domain (kind c)).length:=(List.getElem?_eq_some_iff.mp mem).choose
    rw [keep _ (by unfold high;omega),keep _ (by unfold high;omega),keep _ (by unfold high;omega)]
    exact (q.entries c).1 _ _ mem
  rw [keep _ (by unfold high;omega)]
  exact (q.entries c).2

#print axioms Cabinet.move
end WordRAM.Native.Spot
