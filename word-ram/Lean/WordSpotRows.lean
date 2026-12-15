import WordThreadPick
import WordSpotView
import WordGaugeDirectory
import WordSpotSort
import WordClockWire
import WordGiftLoose
import WordHighServe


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


structure PanelAt (a:Sheet F P) (b n D N:Nat) (A:Virtual.Feed.Map) (X:Tape F):Prop where
  inject:∀i∈(task a).xs,∀j∈(task a).xs,A.name i=A.name j→i=j
  bound:∀i∈(task a).xs,A.name i<N
  lo:42≤D+11*N
  header:∀i∈(task a).xs,Header b n X a.line A.name i (Pane.address D N (A.name i))
  cap:Small b (D+60*N)
  shadow:∀i∈(task a).xs,X.ix (pointer D N A.name i)=Pane.address D N (A.name i)

theorem PanelAt.headers (y:PanelAt a b n D N A X) (o:Ordered a sender) (p:Nat) (role:Role):
    ∀z∈sender.map (token D N p A role),
      AliasHeader b n X a.line A.name (codebook a D N A z) z.1:=by
  intro z mz
  obtain ⟨i,mi,rfl⟩:=List.mem_map.mp mz
  have live:(i∈(task a).xs):=(List.mem_filter.mp (o.exactList.mem_iff.mp mi)).1
  have lt:=y.bound i live
  have small:=y.lo
  rw [locate o y.inject mi]
  refine ⟨by unfold token pointer;simp only;omega,y.cap.down (by unfold token pointer;simp only;omega),?_,?_⟩
  · change Header _ _ _ _ _ _ (X.ix (pointer D N A.name i))
    rw [y.shadow _ live];exact y.header i live
  change 28≤X.ix (pointer D N A.name i)
  rw [y.shadow _ live];unfold Pane.address;omega

def Receivers (_a:Sheet F P) (X:Tape F) (D N p l:Nat) (A:Virtual.Feed.Map)
    (js:List Nat):Prop:=
  (∀k j,js[k]?=some j→X.ix (l+3*k)=Pane.address D N (A.name j) ∧
    X.ix (l+3*k+1)=firstKey p A j ∧ X.ix (l+3*k+2)=plus p N) ∧
  X.ix (l+3*js.length)=0

theorem entries (en:Enabled T sc inp a)
    (q:Quoted sc inp a A H dec m R w K p N V M L U) (y:PanelAt a b n D N A X)
    (o:Ordered a sender) (roleOK:role=.plus ∨ role=.idle)
    (sub:js⊆a.line.desk.domain role) (lo:28≤l) (hi:l+3*js.length≤n)
    (s:Receivers a X D N p l A js):
    ListOK (Item a X A.name b n (rows p N)
      (allow en role (sender.map (token D N p A role)) (codebook a D N A) dec R w M V L U (rows p N)))
      X n l js:=by
  induction js generalizing l with
  | nil=>exact ⟨lo,by simpa using hi,by simpa using s.2⟩
  | cons j js ih=>
    obtain ⟨u,v,w⟩:=s.1 0 j rfl
    simp only [Nat.mul_zero,Nat.add_zero] at u v w
    have mj:=sub (List.mem_cons_self ..)
    have mem:j∈(task a).xs:=(List.mem_filter.mp mj).1
    rw [List.length_cons] at hi
    have lt:=y.bound j mem
    have bound:=y.lo
    refine ⟨⟨mem,lo,by omega,by rw [u];exact y.header _ mem,by rw [u];unfold Pane.address;omega,
      by rw [v];unfold firstKey rows;omega,by rw [w];unfold plus rows;omega,?_⟩,
      ih (fun _ m=>sub (List.mem_cons_of_mem _ m)) (by omega) (by omega) ?_⟩
    · rw [v,w];exact visible en q o roleOK y.inject mj
    refine ⟨?_,?_⟩
    · intro k z hit
      rw [show l+3+3*k=l+3*(k+1) by omega]
      exact s.1 (k+1) z (by simpa using hit)
    rw [show l+3+3*js.length=l+3*(j::js).length by simp;omega]
    exact s.2

#print axioms entries
#print axioms PanelAt.headers
end WordRAM.Native.Spot
