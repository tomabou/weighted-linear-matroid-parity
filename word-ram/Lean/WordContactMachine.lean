import WordContactView
import WordFieldGiftRun

/-! At an actual contact, the native file and header determine which
terminal branch runs. This connects the signed-origin parser to the
physical arena without equating unrelated scratch registers. -/
namespace WordContactMachine
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode ForestLine.Executable
open WordRAM.FieldCPU (Start state env)
open WordRAM.FieldCPU.Arena (Shown liftTape)
open WordRAM.FieldCPU.Gift (Closed)
open WordRAM.FieldCPU.Seal (kept slot)
open WordRAM.Native.Pane (Directory)
open WordRAM.Native.Probe (index)
open WordRAM.Native.Low32.Salary.Gather (desc)
open WordAudit.Foreign.Weave (OnHeader)
open StencilRelink (Buffer)
open StencilPort (header)
open StencilStartup (directory)
open PortBill (physical)
open PortController (grand)
open RollCode (Tape pack)
open TensorBlocks (Table)
open PortChart.Exit.RoundState.Rotor
open PortChart.Exit PortChart.Exit.Chronicle
open WordOrbit (Contact)
open WordRAM.Native.Consult.Roster (Common Slots)
open WordFredman (Cell)

set_option maxRecDepth 7500
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f n p w m R K : Nat} {C : Codec F f} {u : Input F P} {sc : Scalars P}
  {X : Tape F} {T : Table} {x : Ctrl F P} {σ : State b f} {H : File b} {prog : List Code}
  {s : Sheet F P} {name : Nat→Nat} {S : FiveStore.Store F} {Q : Slots}
  {V : Store} {M : Nat→Int}

structure Seen (T : Table) (C : Codec F f) (u : Input F P) (sc : Scalars P)
    (s : Sheet F P) (name : Nat→Nat) (S : FiveStore.Store F) (x : Ctrl F P) (X : Tape F)
    (σ : State b f) (H : File b) (n : Nat) (Q : Slots) (V : Store) (M : Nat→Int) (m R w K : Nat) : Prop where
  ready : Ready sc u s
  contact : Contact s
  shown : Shown C x T (physical u.n) (directory T u.n) X σ n
  buffer : Buffer T S (physical u.n) (FiveBound.width u.n) (directory T u.n) X
  dir : Directory b n (directory T u.n) (physical u.n) X s.line name
  headers : OnHeader σ X (directory T u.n) (physical u.n)
  names : ∀i∈s.line.desk.shelf.axes,name i<physical u.n
  axes : ∀i∈s.line.desk.shelf.axes,i<physical u.n
  length : s.line.desk.shelf.axes.length≤physical u.n
  archiveRoom : Small b (slot (directory T u.n) (physical u.n)+1)
  pairs : index σ (slot (directory T u.n) (physical u.n))=u.g
  count : index σ (slot (directory T u.n) (physical u.n)+1)=ParityPriceDigits.count u
  headerRoom : Small b (max (header T) 23)
  dim : index σ (header T)=physical u.n
  origin : index σ 23=Q.origin
  sizeAt : index σ 16=grand u
  width : 0<w
  cap : grand u≤R*w
  prices : TripleTable H V M m R w K
  roster : ∃ (en : Enabled T sc u s) (role : ParityGuard.Role) (ot : Nat→Int) (owner : Cell→Nat),
    Common en Q role (desc w (grand u)) R w m M V ot owner

theorem expose (h : Seen T C u sc s name S x X σ H n Q V M m R w K)
    (pAt : σ.pc.val=p) (limits : Start prog u (pack x X p) n) :
    let Y := liftTape X σ
    lower b C (pack x Y p)=σ ∧ Start prog u (pack x Y p) n ∧
      Closed T sc u s Y H name Q V M m R w K n := by
  obtain ⟨e,room,_,dir,bound⟩ := WordContactView.from_native h.shown pAt limits h.buffer
    h.dir h.names h.axes h.length h.headers h.archiveRoom h.pairs h.count
  have read (i : Nat) (pos : Small b i) : (liftTape X σ).ix i=index σ i := ite_eq_left pos
  exact ⟨e,room,h.ready,h.contact,dir,h.names,
    (read _ (h.headerRoom.down (Nat.le_max_left _ _))).trans h.dim,bound,
    (read _ (h.headerRoom.down (Nat.le_max_right _ _))).trans h.origin,
    (read _ (h.headerRoom.down (by omega))).trans h.sizeAt,h.width,h.cap,h.prices,h.roster⟩

theorem finish {front back : List Code} {no : Nat} {weights : Ix b→Word b}
    (h : Seen T C u sc s name S x X σ H n Q V M m R w K)
    (pAt : σ.pc.val=front.length) (blank : σ.out=[])
    (limits : Start (WordRAM.FieldCPU.Gift.program T front no back) u (pack x X front.length) n)
    (space : Small b (n+14400*(u.n*u.n))) (done : (s.reenter sc u).debt u=0) :
    ∃ o j, Run C (env C u weights) (WordRAM.FieldCPU.Gift.program T front no back) ⟨σ,H⟩ (.finish o) j ∧
      reveal o=s.harvest.result sc u ∧ j≤14400*(u.n*u.n) ∧ u.right (reveal o) := by
  obtain ⟨eq,room,closed⟩ := expose h pAt limits
  have empty : x.result=[] := by
    have e := h.shown.out
    rw [blank] at e
    exact List.map_eq_nil_iff.mp e.symm
  obtain ⟨out,c,r,p,b,right⟩ := WordRAM.FieldCPU.Gift.finish C weights closed empty room space done
  unfold state at r
  rw [eq] at r
  exact ⟨out,c,r,p,b,right⟩

theorem renew {front back : List Code} {no : Nat} {weights : Ix b→Word b}
    (h : Seen T C u sc s name S x X σ H n Q V M m R w K)
    (pAt : σ.pc.val=front.length)
    (limits : Start (WordRAM.FieldCPU.Gift.program T front no back) u (pack x X front.length) n)
    (space : Small b (n+8484*u.n)) (busy : 0<(s.reenter sc u).debt u) :
    ∃ (L : File b) (Y : Tape F) (i : Nat),
      Run C (env C u weights) (WordRAM.FieldCPU.Gift.program T front no back) ⟨σ,H⟩
        (.step (state C L (pack x Y no))) i ∧
      i≤8484*u.n ∧ Start (WordRAM.FieldCPU.Gift.program T front no back) u (pack x Y no) (n+8484*u.n) ∧
      WordRAM.FieldCPU.Gift.Received H L Q u sc s V M m R w K ∧
      WordRAM.FieldCPU.Debt.Frame (liftTape X σ) Y ∧ Y.ix 14=s.debt u ∧ Y.ix 15=2 ∧
      Directory b n (directory T u.n) (physical u.n) Y s.line name ∧
      Y.ix (header T)=physical u.n ∧ kept (directory T u.n) (physical u.n) u Y := by
  obtain ⟨eq,room,closed⟩ := expose h pAt limits
  obtain ⟨L,Y,i,run,fee,st,recv,frame,more,row,directory,dim,save⟩ :=
    WordRAM.FieldCPU.Gift.live C weights closed room space busy
  change Run C (env C u weights) (WordRAM.FieldCPU.Gift.program T front no back)
    ⟨lower b C (pack x (liftTape X σ) front.length),H⟩ (.step (state C L (pack x Y no))) i at run
  rw [eq] at run
  exact ⟨L,Y,i,run,fee,st,recv,frame,more,row,directory,dim,save⟩

#print axioms renew
#print axioms finish
end WordContactMachine
