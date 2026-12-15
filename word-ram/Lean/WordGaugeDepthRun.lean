import WordGaugeDepth
import WordGaugeConnect
namespace WordRAM.Native.Low32.Flat
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open Reopen Reopen.Gauge
open PortController (span)
open WordRelative.Source
open Ingest (dir)
open Ordinary
set_option linter.unusedSectionVars false
set_option maxRecDepth 7400
set_option maxHeartbeats 2600000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {w : Books P} {r t i j b n : Nat}
  {c : Cursor sc u} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}

def Handle (r t x : Nat) := x=0 ∨ ∃j<t,x=r+2*j+1

theorem handle (w : Books P) (r t i : Nat) : Handle r t (top r w i t) := by
  induction t with
  | zero=>exact Or.inl rfl
  | succ t ih=>
    rw [top]
    split
    · exact .inr ⟨t,by omega,rfl⟩
    rcases ih with z|⟨k,h,e⟩
    · exact .inl z
    exact .inr ⟨k,by omega,e⟩

theorem aliasDepth (w : Books P) (a d : Compact.Alias) (i : Nat) :
    Spine.depths (Compact.ledger a d w) i=Spine.depths w (a.get i) := by
  suffices ∀xs,ParityShieldPort.depth (Compact.ledger a d w).sets (Compact.ledger a d w).q
      (xs.map d.put) i=ParityShieldPort.depth w.sets w.q xs (a.get i) from this _
  intro xs
  induction xs with
  | nil=>rfl
  | cons k xs ih=>
    rw [List.map_cons,ParityShieldPort.depth,ParityShieldPort.depth,ih]
    simp only [Compact.ledger,d.decode]

def baseBook (c : Cursor sc u) := reserve (contactAt c).x.harvest.board
def fromAxis (c : Cursor sc u) := (Compact.axis (span u) (baseBook c)).get
def fromCut (c : Cursor sc u) := (Compact.cut (baseBook c)).get

theorem key_dense (c : Cursor sc u) (hj : j<(after c).book.cs.length) :
    key (after c).book j=j := by
  unfold key
  rw [(WordOrbit.Packed.renew c).1,List.getElem?_eq_getElem (by simpa),List.getElem_range]
  rfl

def dep (c : Cursor sc u) (r : Nat) := grow (after c).book r (after c).book.cs.length

structure Addressed (c : Cursor sc u) (h : Mem b) (r : Nat) : Prop where
  zero : dep c r 0=0
  edge : ∀j<(after c).book.cs.length,∃p,Handle r j p ∧
    get h .gram 1 (r+2*j+1) 0=p ∧
    dep c r (r+2*j+1)=dep c r p+(baseBook c).q (fromCut c j) ∧
    get h .gram 1 (r+2*j) 0=dir (span u+2*j) ∧
    get h .gram 1 (r+2*j) 1=dir (span u+2*j+1)
  leaf : ∀j<(axes (after c)).length,let i:=atAxis (axes (after c)) j; let row:=r+2*(after c).book.cs.length+j
    ∃p,Handle r (after c).book.cs.length p ∧ get h .gram 1 row 0=dir i ∧
      get h .gram 1 row 1=p ∧ dep c r p=Spine.depths (baseBook c) (fromAxis c i)

theorem addressed {h : Mem b} (a : Ready sc u (after c))
    (tap : Tape h (after c).book (axes (after c)) dir r) (pos : 0<r) :
    Addressed c h r := by
  have d:=Slice.docket a.state.mounted.st a.state.mounted.stock.cab
  have L:Links (after c).book r (dep c r):=grown pos _ _
  refine ⟨L.1,?_,?_⟩
  · intro j hj
    have roll:=tap.roll j hj
    have raw:=tap.links j hj
    rw [(WordOrbit.Packed.renew c).2 _ (key_mem hj),key_dense c hj] at raw
    refine ⟨_,handle _ _ _ _,roll.left,?_,raw.left,raw.right⟩
    rw [L.2 _ hj]
    apply congrArg
    rw [key_dense c hj]
    rfl
  intro j hj
  have leaf:=tap.leaf _ hj
  refine ⟨_,handle _ _ _ _,leaf.left,leaf.right,?_⟩
  rw [L.full d]
  exact aliasDepth _ _ _ _

theorem compileDepth (re : Reach T sc u (after c))
    (data : Index file.main (after c).book (axes (after c)) dir r)
    (reg : Regime file.env (after c).book (axes (after c)) n r)
    (inst : Native.fetch code σ=.execute false schedule) :
    ∃ h q, Run C I code ⟨σ,file⟩ (.step ⟨next σ,{file with main:=h}⟩) q ∧
      Clean file.main h ∧ Addressed c h r ∧
      q≤9+(103+30*(after c).book.cs.length)*((after c).book.cs.length+(axes (after c)).length) := by
  have rd:=re.authorized.1
  obtain ⟨h,q,ev,cl,tap,fee⟩:=program rd data reg
  refine ⟨h,q+1,.one ?_,cl,addressed rd tap reg.pos,by omega⟩
  unfold Tick;rw [inst];exact .execute ev

#print axioms compileDepth
end WordRAM.Native.Low32.Flat
