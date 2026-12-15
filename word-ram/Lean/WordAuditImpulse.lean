import WordAuditFolio
import WordAuditRatio
import WordAuditSense
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Weave
open WordAudit.Foreign.Select
open WordAudit.Foreign.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


open WordOrbit.Address (axes)

open WordAudit.Anchor (Pinned matrix bid)
open WordOrbit.Raw (LowBank)
open PortChart.Exit.Doorway (Sites)
open FiveIndexCost (depth)
variable {buf:Nat→Nat→Int} {Y:File b} {cursor p miss front:Nat}


open WordRAM.FieldCPU (Driver Start env)
open WordRAM.FieldCPU.Arena (Shown)
open WordRAM.FieldCPU.Portal (Holes dest)
open WordRAM.FieldCPU.Portal.Loop (Armed enter complete Doors)
open WordRAM.FieldCPU.Joined (Exits)
open StencilRelink (Buffer)
open RollCode (Tape pack)
variable {X:Tape F} {ctrl:Ctrl F P} {seed:Nat} {out:Exits}
   {recipe:RollKernel.Recipe .rect (2*seed) (4*seed+1)} {S:FiveStore.Store F}
   {N W ptr:Nat} {weights : Ix b→Word b}
   {es : List (FiveStore.Op F)} {bills reads host : Nat} {post : Machine b f→Prop}


open WordRAM.Native.Pane (Directory address order)
open RollCode (Tape)
open WordRAM.FieldCPU.Gauss (arena high)
open StencilPort (header)
open PortChart (Job)
variable {R B A resume:Nat} {job:Job F P} {tab:TensorBlocks.Table}




open PortEpoch.Physical.Sparse (bitReal)

open WordAudit.Sensor (Control Progress)
variable {h:Mem b} {t:WordAudit.Tick F P} {bill:Bill}
structure Triggered (sc:Scalars P) (u:Input F P) (x:Sheet F P)
    (k:Nat) (h:Mem b) (g:Nat) : Prop where
  active:∀d<grand u,WordRAM.get h .coeff d 3 g=
    bit (decide (2*d∈bitReal sc u x.pre.line x.book k))
  real:∀i<2*grand u,WordRAM.get h .coeff i 4 g=
    bit (decide (i∈bitReal sc u x.pre.line x.book k))

structure Figures (u:Input F P) (x:Sheet F P) (j:Nat) (h:Mem b)
    (name:Nat→Nat) (c:Nat) : Prop where
  tip:WordRAM.get h .label c 2 1=name (x.book.tip j)
  member:∀i∈axes x,WordRAM.get h .label (name i) 5 c=bit (x.book.sets j i)
  route:∀i∈axes x,WordRAM.get h .coeff (name i) 5 c=bit (decide (i∈x.routes j))
  orientation:∀d<grand u,WordRAM.get h .coeff d 1 0=ForestLine.coeff x.pre.line.desk.shelf.B d
  owner:∀d<grand u,WordRAM.get h .coeff d 2 c=bit (x.book.sets j (2*d))
  child:∀i<2*grand u,WordRAM.get h .label i 4 c=bit (x.book.sets j i)

theorem Figures.triggered {old:Mem b} (p:Figures u x j old name c)
    (small:Small b 5) (f:Sensor.Change old h g) (r:Triggered sc u x k h g) :
    Stamps sc u x k j h name c g := by
  have l (i d v:Nat) := f.keep (l:=.label) (i:=i) (j:=d) (k:=v) (.inl (by decide))
  have cf (i d v:Nat) (s:d≤5) (q:d≠3) (u:d≠4) :=
    f.keep (l:=.coeff) (i:=i) (j:=d) (k:=v) (.inr (.inl ⟨small.down s,q,u⟩))
  exact ⟨(l _ _ _).trans p.tip,fun i hi=>(l _ _ _).trans (p.member _ hi),
    fun i hi=>(cf _ 5 _ (by decide) (by decide) (by decide)).trans (p.route _ hi),
    ⟨fun i hi=>(cf _ 1 _ (by decide) (by decide) (by decide)).trans (p.orientation _ hi),
      fun i hi=>(cf _ 2 _ (by decide) (by decide) (by decide)).trans (p.owner _ hi),r.active⟩,
    fun i hi=>(l _ _ _).trans (p.child _ hi),r.real⟩

theorem observed {old:Mem b} (p:Sensor.Progress old h (name (Notify.entry x k))
    (name (x.book.tip k)) g (grand u)) (sig:Anchor.Witness sc u x k old name) :
    Triggered sc u x k h g := by
  have val (d:Nat) (lt:d<grand u) (i:Nat) (hi:i=2*d ∨ i=2*d+1) :
      Sensor.value old (name (Notify.entry x k)) (name (x.book.tip k)) d =
      bit (decide (i∈bitReal sc u x.pre.line x.book k)):=by
    unfold Sensor.value bit
    simp only [decide_eq_true_eq,sig.unit d lt i hi]
    split <;> simp_all only [ne_eq,not_true_eq_false,ite_false]
  refine ⟨fun d lt=>(p.digits d lt).trans (val _ lt _ (.inl rfl)),?_⟩
  intro i lt
  have d:i/2<grand u:=by omega
  have pos:i=2*(i/2) ∨ i=2*(i/2)+1:=by omega
  exact (p.pairs _ d _ pos).trans (val _ d _ pos)

theorem awaken (orig:Ready sc u z) (bank:LowBank sc (grand u) z.book buf)
    (pin:Pinned z x name top) (paid:Debit a D y E bill) (issue:Issued u x bill D E t)
    (key:t.key=some (k,δ))
    (table:Radix.Ready h (axes z).length (grand u)
      (flat (matrix z buf (grand u) straight)) (grand u))
    (control:Control ρ (name (Notify.entry x k)) (name (x.book.tip k)) g (grand u)) :
    ∃h',Exec h ρ Sensor.paint h' (4+grand u*(57+3)) ∧ Sensor.Change h h' g ∧
      Triggered sc u x k h' g ∧
      Radix.Ready h' (axes z).length (grand u) (flat (matrix z buf (grand u) straight)) (grand u) := by
  have sig:=Anchor.signal orig bank pin paid issue key (fun _ _=>rfl) table
  have cap (d:Nat) (lt:d<grand u) :
      (WordRAM.get h .digit (name (Notify.entry x k)) d 0-
        WordRAM.get h .digit (name (x.book.tip k)) d 0).natAbs≤2:=by
    rw [sig.price d lt]
    unfold Anchor.delta
    rcases Slice.trit x.pre.line.desk.shelf.B (Anchor.rawMask u x k) d with eq|eq|eq <;> rw [eq] <;> decide
  obtain ⟨M,run,f⟩:=Sensor.loop control cap
  refine ⟨M,run,f.change,observed f sig,⟨table.bound,?_⟩,?_⟩
  · intro i hi d lt
    rw [f.change.keep (.inl (by decide))]
    exact table.cell _ hi _ lt
  intro i hi
  rw [f.change.keep (.inl (by decide))]
  exact table.rank _ hi

#print axioms awaken
end Foreign.Weave
end WordAudit
