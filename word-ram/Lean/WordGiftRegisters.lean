import WordGiftRestore
namespace WordRAM.FieldCPU.Gift.Restore
open Ordinary Native ParityCode Lean.Grind
open Native.Probe (index set set_index set_ok Lines)
open WordBootAuxCPU (atPC inst jumpAt)
open WordBootGate (save captureAt ownEnv sameEnv)
open WordBootWeightInit (litAt)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400
set_option linter.unusedSectionVars false
variable {F : Type} [Lean.Grind.Field F] [DecidableEq F] {b f n i j k p t : Nat}
  {C : Codec F f} {I : InputROM b f} {σ τ : State b f} {H G L : File b}
  {prog : List Code}

open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open StencilRelink (Buffer)
open RollCode (Tape pack)
open StencilPort (header)
open StencilStartup (directory)
open PortBill (physical)
open PortController (grand)
open WordOrbit (Contact)
open WordOrbit.Address (axes)
open Native.Pane (Directory)
open Native.Low32
open Native.Low32.Salary
open Native.Low32.Salary.Gather (desc)
open Native.Consult.Roster (Common Slot Slots)
open WordRelative.Source (contactAt after)
open WordFredman (Cell)
open WordAudit.Foreign.Weave (emit recover cacheCost width OnHeader)
open Arena (Shown liftTape)
variable {P : Type} [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {s : Sheet F P}
  {V : Store} {M : Nat→Int} {Q : Slots} {m R w K W top : Nat}
  {x : Ctrl F P} {X : Tape F} {S : FiveStore.Store F} {name : Nat→Nat}
  {c : Cursor sc u} {D : Nat→Nat} {L₀ : Nat→Nat→Int}
  {front back : List Code} {weights : Ix b→Word b}

abbrev Entry (sc : Scalars P) (u : Input F P) (V : Store) (M : Nat→Int) (m w i : Nat)
    (price : ParityPrice.Lex P) :=
  Stitch.Resident sc (List.range (grand u)) V M (desc w (grand u)) m i price

structure Registers (sc : Scalars P) (u : Input F P) (s : Sheet F P)
    (V : Store) (M : Nat→Int) (Q : Slots) (m w : Nat) : Prop where
  orig : Entry sc u V M m w Q.origin s.line.desk.s.origin
  sender : ∀i : s.line.desk.s.Sender, Entry sc u V M m w (Q.sender i.val)
      (s.line.desk.s.g.h i.val-s.line.desk.s.origin)

theorem valid (w n : Nat) : ∀c l,desc w n c=some l→l∈List.range n:=by
  intro c l hit
  unfold desc at hit
  split at hit
  · rw [List.mem_range];have:=Option.some.inj hit;omega
  contradiction

theorem emitted (e : Enabled T sc u s) (reg : Registers sc u s V M Q m w)
    (i : s.line.desk.s.Sender) :
    Slot sc M V (desc w (grand u)) m (Q.sender i.val)
      (s.line.desk.s.g.h i.val-s.line.desk.s.origin) (Mixed.digit e .idle i) :=by
  have p:=reg.sender i
  refine ⟨p.live,p.main,?_⟩
  have sz : ∀l,-12≤Mixed.digit e .idle i l∧Mixed.digit e .idle i l≤12:=by
    intro l
    have:=e.catalogue.tree.bounded i l
    change -12≤e.catalogue.tree.digit i l+e.catalogue.tree.digit i l ∧
      e.catalogue.tree.digit i l+e.catalogue.tree.digit i l≤12
    omega
  rw [p.exactAux ⟨(Gather.offset e i).1,sz⟩ (valid w _)]
  exact fun _=>rfl

theorem distinguish (e : Enabled T sc u s) (reg : Registers sc u s V M Q m w)
    {i j : s.line.desk.s.Sender} (eq : Q.sender i.val=Q.sender j.val) : i=j:=by
  apply ForestSidon.injective e.catalogue.tree.model
  intro l
  change e.catalogue.tree.digit i l=e.catalogue.tree.digit j l
  by_cases h : l<grand u
  · let c : Coord:=(0,grand u-1-l)
    have hl : desc w (grand u) c=some l:=by
      simp only [desc,c,Nat.zero_mul,Nat.zero_add]
      rw [ite_eq_left (by omega),show grand u-1-(grand u-1-l)=l by omega]
    have z:=(emitted e reg i).dig c
    rw [eq,(emitted e reg j).dig,hl] at z
    change e.catalogue.tree.digit j l+e.catalogue.tree.digit j l=
      e.catalogue.tree.digit i l+e.catalogue.tree.digit i l at z
    omega
  have no : l∉s.line.desk.s.ls:=by
    rw [e.reached.authorized.1.state.folios.correspon.labels,List.mem_range];exact h
  exact (e.catalogue.tree.supported i l no).trans (e.catalogue.tree.supported j l no).symm

theorem assemble (e : Enabled T sc u s) (a : Contact s) (cap : grand u≤R*w)
    (reg : Registers sc u s V M Q m w) :
    ∃ owner,Common e Q .idle (desc w (grand u)) R w m M V (Pulse.delta sc u s) owner:=by
  classical
  let pred (z : Cell) (i : s.line.desk.s.Sender) := Q.sender i.val=z.1
  let owner (z : Cell):=if h : ∃i,pred z i then (Classical.choose h).val else 0
  have o:=Pulse.exactTag e.reached.authorized.1 a
  have small (l : Nat) : -2≤Pulse.delta sc u s l∧Pulse.delta sc u s l≤2:=by
    have:=Pulse.small (B:=s.line.desk.shelf.B)
      (xs:=PortEpoch.Physical.Sparse.reals sc u s.harvest) l
    unfold Pulse.delta;omega
  refine ⟨owner,o,fun l=>?_,?_,⟨reg.orig.live,reg.orig.main,?_⟩,emitted e reg,?_⟩
  · have:=small l;have:=WordRelative.Signed.center s.line.desk.shelf.B l;omega
  · rw [e.reached.authorized.1.state.folios.correspon.labels];exact Gather.order cap
  · rw [reg.orig.exactAux ⟨o,fun l=>by have:=small l;omega⟩ (valid w _)]
    exact fun _=>rfl
  intro i mi
  let z := Consult.Roster.cells Q i
  have witness : ∃v,pred z v:=⟨⟨i,mi⟩,rfl⟩
  change owner z=i
  rw [show owner z=(Classical.choose witness).val from dite_eq_left witness]
  exact congrArg Subtype.val (distinguish e reg (j:=⟨i,mi⟩) (Classical.choose_spec witness))

#print axioms assemble
end WordRAM.FieldCPU.Gift.Restore
