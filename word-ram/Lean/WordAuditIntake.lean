import WordGaugeDecode
import WordGaugePaint
import WordAuditImpulse
import WordAuditRailway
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

open WordRAM.Native.Low32
open WordRAM.Native.Low32.Flat hiding axes
open WordRAM.Native.Low32.Flat.Freeze (passage)


structure Intake (h:Mem b) (N:Nat) (x:Sheet F P) (name:Nat→Nat) : Prop where
  index:Chrono.Index h N x.book
  active:Chrono.Present h N (axes x)
  view:∀i∈axes x,Chrono.Decode.Data h x.line name i
  route:∀j∈x.book.cs,∀i∈axes x,WordRAM.get h .gram 15 j (i+1)=bit (decide (i∈x.routes j))

theorem Intake.fromDecode {Z:File b}
    (trace:Chrono.Decode.Progress Z H N N x.line name) (lim:∀i∈axes x,i<N)
    (data:Chrono.Index H.main N x.book)
    (route:∀j∈x.book.cs,∀i∈axes x,WordRAM.get H.main .gram 15 j (i+1)=bit (decide (i∈x.routes j))) :
    Intake H.main N x name :=
  ⟨data,trace.active,fun i hi=>trace.partials _ (lim i hi) hi,route⟩

theorem Intake.apex (e:Intake h N x name) (lim:∀i∈axes x,i<N)
    (auth:Ready sc u x) (small:Small b N) (mj:j∈x.book.cs) :
    Shuttle.Apex h j (name (x.book.tip j)) := by
  have each (i:Nat) (flag:i=(x.book.link j).1 ∨ i=(x.book.link j).2) : i∈axes x:=by
    apply auth.state.mounted.st.rowOrder.mem_iff.mpr
    apply List.mem_append_right
    apply ParityTight.ends_iff.mpr
    exact ⟨x.book.link j,List.mem_map_of_mem mj,flag⟩
  have left:=each _ (.inl rfl)
  have right:=each _ (.inr rfl)
  have small₁:=lim _ left
  have small₂:=lim _ right
  refine ⟨_,_,small.down small₁,small.down small₂,?_,?_,?_⟩
  · simpa [Ingest.dir] using e.index.first _ mj
  · simpa [Ingest.dir] using e.index.last _ mj
  have bit₁:=e.index.bits j mj _ small₁
  unfold Ingest.dir Ingest.bit at bit₁
  rw [bit₁]
  unfold Books.tip
  cases x.book.sets j (x.book.link j).1
  · simpa using (e.view _ right).fwd
  simpa using (e.view _ left).fwd

theorem Intake.near (e:Intake h N x name) (pin:Pinned z x name top) (sm:Small b top) :
    Shuttle.Near h N (axes x) name :=
  ⟨e.active,fun _ hi=>(e.view _ hi).fwd,fun _ hi=>sm.down (Nat.le_of_lt (pin.ok.lt _ hi)),
    pin.ok.inj⟩

theorem Intake.project (e:Intake h N x name) (lim:∀i∈axes x,i<N)
    (auth:Ready sc u x) (mj:j∈x.book.cs)
    (basis:x.pre.line.desk.shelf.B=x.line.desk.shelf.B)
    (raw:2*grand u≤N) {old y:Mem b}
    (m:Shuttle.Map h old y N j (name (x.book.tip j)) (grand u) (axes x) name) :
    Figures u x j y name j := by
  have flag (i:Nat) (lt:i<N) : Shuttle.Band.flag h j i=bit (x.book.sets j i):=
    e.index.bits j mj _ lt
  refine ⟨m.tip,fun i hi=>(m.masks i (lim i hi) hi).1.trans (flag _ (lim i hi)),
    fun i hi=>(m.masks i (lim i hi) hi).2.trans (e.route _ mj _ hi),?_,
    fun d lt=>(m.direct d lt).2.trans (flag _ (by omega)),fun i hi=>(m.marked _ hi).trans (flag _ (by omega))⟩
  intro d lt
  have s:=auth.state.mounted.st
  have plain:2*d∈ParityBud.ends (graph u):=_root_.of_decide_eq_true
    ((PortEpoch.Physical.Sparse.raw_iff auth.state.even _).mpr (by omega))
  have live:2*d∈axes x:=s.rowOrder.mem_iff.mpr (List.mem_append_left _ plain)
  rw [(m.direct _ lt).1,Shuttle.Band.coeff,(e.view _ live).row,Chrono.Decode.side,basis,
    ForestLine.coeff,ParityGrowth.sign]
  by_cases yes:2*d∈x.line.desk.shelf.B
  · rw [ite_eq_left ((s.bareBit plain).mpr yes),ite_eq_left yes];decide
  rw [ite_eq_right (mt (s.bareBit plain).mp yes),ite_eq_right yes];decide


theorem applyNow (e:Intake H.main N x name) (lim:∀i∈axes x,i<N)
    (pin:Pinned z x name top) (alloc:Small b top) (raw:2*grand u≤N)
    (paid:Debit a D y E bill) (issue:Issued u x bill D E t)
    (mj:j∈t.children)
    (table:Radix.Ready H.aux (axes z).length (grand u)
      (flat (matrix z buf (grand u) straight)) (grand u))
    (L:Lines b pc (Shuttle.full pc) prog) (atPc:σ.pc.val=pc) (space:Small b 66)
    (child:index σ 17=j) (span:index σ 19=N) (scale:index σ 15=grand u):
    ∃Y q,Run C I prog ⟨σ,H⟩ (.step ⟨go σ (pc+25),Y⟩) q ∧ Y.main=H.main ∧
      Figures u x j Y.aux name j ∧
      Radix.Ready Y.aux (axes z).length (grand u)
        (flat (matrix z buf (grand u) straight)) (grand u) ∧
      (∀k g,Triggered sc u x k H.aux g→Triggered sc u x k Y.aux g) ∧
      q≤Shuttle.fee N (grand u) := by
  have mk:j∈x.book.cs:=by
    rcases issue.origin with ⟨rfl,_⟩|⟨_,_,rfl,_⟩
    · exact False.elim (List.not_mem_nil mj)
    exact List.mem_reverse.mp (List.mem_filter.mp mj).1
  have basis:x.pre.line.desk.shelf.B=x.line.desk.shelf.B:=by
    cases paid.event with
    | release _ trail _ _ _ _ _ _ _ => exact trail.structural.2.2.2.2.1
    | _ => rcases issue.origin with ⟨rfl,_⟩|⟨_,_,rfl,_,h,_⟩
           · exact False.elim (List.not_mem_nil mj)
           · contradiction
  have sm:Small b N:=span ▸ inside σ 19
  have tip:=a.state.mounted.st.escrow.loc.scope _ mk _
    ((Slice.docket a.state.mounted.st a.state.mounted.stock.cab).both mk).1
  have small:Small b (name (x.book.tip j)):=alloc.down (Nat.le_of_lt (pin.ok.lt _ tip))
  obtain ⟨Y,q,run,same,data,fee⟩:=Shuttle.build (C:=C) (I:=I) (e.near pin alloc)
    (e.apex lim a sm mk) L space small (sm.down raw) child span scale
  have pos:go σ (pc+0)=σ:=(stepEq (σ:=σ) (pos:=pc) atPc rfl rfl rfl).symm
  unfold passage at run
  rw [pos] at run
  refine ⟨Y,q,run,same,e.project lim a mk basis raw data,⟨⟨table.bound,?_⟩,?_⟩,?_,fee⟩
  · intro i hi d hd
    have digit:Y.aux .digit=H.aux .digit:=by
      funext a j k
      have v:=data.silent .digit a.val j.val k.val j.isLt (.inr (.inl rfl))
      apply Subtype.ext
      simpa only [WordRAM.get,show idx b a.val=a from Fin.ext (idx_eq a.isLt),
        show idx b j.val=j from Fin.ext (idx_eq j.isLt),
        show idx b k.val=k from Fin.ext (idx_eq k.isLt)] using v
    unfold WordRAM.get
    rw [digit]
    exact table.cell _ hi _ hd
  · intro i hi
    rw [data.silent _ _ _ _ (space.down (by decide)) (.inr (.inr (.inl ⟨rfl,rfl⟩)))]
    exact table.rank _ hi
  intro k g r
  exact ⟨fun d hd=>(data.silent _ _ _ _ (space.down (by decide))
    (.inr (.inr (.inr ⟨rfl,.inl rfl⟩)))).trans (r.active d hd),
    fun i hi=>(data.silent _ _ _ _ (space.down (by decide))
    (.inr (.inr (.inr ⟨rfl,.inr rfl⟩)))).trans (r.real i hi)⟩

#print axioms applyNow
#print axioms Intake.project
end Foreign.Weave
end WordAudit
