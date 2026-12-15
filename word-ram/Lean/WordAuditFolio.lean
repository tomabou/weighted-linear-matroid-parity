import WordAuditSalute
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
def straight (d:Coord) := some d.1

structure Stamps (sc:Scalars P) (u:Input F P) (x:Sheet F P) (k j:Nat)
    (h:Mem b) (name:Nat→Nat) (c g:Nat) : Prop where
  tip:WordRAM.get h .label c 2 1=name (x.book.tip j)
  member:∀i∈axes x,WordRAM.get h .label (name i) 5 c=bit (x.book.sets j i)
  route:∀i∈axes x,WordRAM.get h .coeff (name i) 5 c=bit (decide (i∈x.routes j))
  mask:Layout sc u x k j h straight 3 1 c g
  child:∀i<2*grand u,WordRAM.get h .label i 4 c=bit (x.book.sets j i)
  real:∀i<2*grand u,WordRAM.get h .coeff i 4 g=bit (decide (i∈bitReal sc u x.pre.line x.book k))

theorem live_at {bill:Bill} {t:WordAudit.Tick F P}
    (paid:Debit a D y E bill) (issue:Issued u x bill D E t)
    (mj:j∈t.children) (key:t.key=some (k,δ)) :
    x.book.tip j∈axes x ∧ Notify.entry x k∈axes x := by
  rcases issue.origin with ⟨rfl,_⟩|⟨p,d,rfl,_,won,_,mask⟩
  · exact False.elim (List.not_mem_nil mj)
  cases Option.some.inj key
  obtain ⟨rev,checked⟩:=List.mem_filter.mp mj
  have child:=(mask j (List.mem_reverse.mp rev)).mp checked
  cases paid.event with
  | release closed trail clean same names evt cap old fee =>
    have sites:=Doorway.sites old evt same
    have eq:=Option.some.inj (old.selected.symm.trans won)
    subst k
    let pre:=a.before closed
    have h:=pre.state.mounted.st
    have dk:=Slice.docket h pre.state.mounted.stock.cab
    unfold axes
    rw [←trail.structural.2.2.2.1]
    refine ⟨h.escrow.loc.scope _ child.key _ (dk.both child.key).1,?_⟩
    exact h.rowOrder.mem_iff.mpr (sites.door.reach _ sites.lay.gate).1
  | _ => contradiction

theorem Stamps.read {bill:Bill} {t:WordAudit.Tick F P} 
    (h:Stamps sc u x k j H.aux name c g)
    (pin:Pinned z x name top) (paid:Debit a D y E bill) (issue:Issued u x bill D E t)
    (mj:j∈t.children) (key:t.key=some (k,δ)) (low:Small b 17)
    (alloc:Small b top) (raw:Small b (2*grand u))
    (labels:Small b (axes z).length) (child:Small b c)
    (table:Radix.Ready H.aux (axes z).length (grand u)
      (flat (matrix z buf (grand u) straight)) (grand u))
    (regs:Regs Y.env c) (dims:Call Y.env 2 3 1) (memory:Y.aux=H.aux) :
    Resident sc u z x buf k j Y name straight c g top 3 1 := by
  obtain ⟨mt,me⟩:=live_at paid issue mj key
  refine ⟨?_,regs,dims,⟨low.down (by decide),low.down (by decide),low.down (by decide)⟩,
    labels,child,fun _ _=>rfl,memory.symm ▸ table,memory.symm ▸ h.mask,?_⟩
  · rw [memory]
    exact ⟨pin.ok,alloc,mt,h.tip,h.member,h.route⟩
  rw [memory]
  exact ⟨h.child,h.real,h.member _ me,raw⟩

theorem Stamps.keep {h h':Mem b}
    (t:Stamps sc u x k j h name c g) (small:Small b 5) (e:Keep h h') :
    Stamps sc u x k j h' name c g := by
  have l (i d v:Nat) (p:d≤5) (q:d≠0) :=
    e .label i d v (.inr (.inr ⟨.inl rfl,small.down p,q⟩))
  have a' (i d v:Nat) (p:d≤5) (q:d≠0) :=
    e .coeff i d v (.inr (.inr ⟨.inr rfl,small.down p,q⟩))
  exact ⟨(l _ 2 _ (by decide) (by decide)).trans t.tip,
    fun i hi=>(l _ 5 _ (by decide) (by decide)).trans (t.member _ hi),
    fun i hi=>(a' _ 5 _ (by decide) (by decide)).trans (t.route _ hi),
    ⟨fun i hi=>(a' _ 1 _ (by decide) (by decide)).trans (t.mask.orientation _ hi),
     fun i hi=>(a' _ 2 _ (by decide) (by decide)).trans (t.mask.owner _ hi),
     fun i hi=>(a' _ 3 _ (by decide) (by decide)).trans (t.mask.active _ hi)⟩,
    fun i hi=>(l _ 4 _ (by decide) (by decide)).trans (t.child _ hi),
    fun i hi=>(a' _ 4 _ (by decide) (by decide)).trans (t.real _ hi)⟩

#print axioms Stamps.keep
#print axioms Stamps.read
end Foreign.Weave
end WordAudit
