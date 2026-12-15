import WordAuditScanPrice
import WordAuditCarried
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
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





namespace WidthScan
open WordRAM.FieldCPU.Arena (pinned)

theorem unique (xs:List Nat) (nd:xs.Nodup)
    (inj:∀i∈xs,∀j∈xs,name i=name j→i=j) : (xs.map name).Nodup:=by
  induction xs with
  | nil=>exact List.nodup_nil
  | cons i xs ih=>
    obtain ⟨no,d⟩:=List.nodup_cons.mp nd
    apply List.nodup_cons.mpr
    constructor
    · intro mem
      obtain ⟨j,mj,h⟩:=List.mem_map.mp mem
      exact no ((inj _ (List.mem_cons_of_mem _ mj) _ List.mem_cons_self h) ▸ mj)
    exact ih d (fun j h k q=>inj _ (List.mem_cons_of_mem _ h) _ (List.mem_cons_of_mem _ q))

theorem directory (dir:Pane.Directory b B ptr N X x.line name)
    (on:OnHeader σ X ptr N) :
    Live (index σ) ptr N ((axes x).map name) := by
  intro z lt
  have a:index σ (ptr+11*N+3*z+2)=X.ix (address ptr N z+2):=on _ (by omega) (by omega)
  rw [a,List.mem_map]
  constructor
  · intro pay
    by_contra no
    rw [dir.absent z lt no] at pay
    omega
  rintro ⟨j,mj,rfl⟩
  rwa [(dir.hdr j mj).label]

theorem loaded (auth:Ready sc u x) (pin:Pinned z x name top) (bound:top≤N)
    (dir:Pane.Directory b B ptr N X x.line name)
    (on:OnHeader σ X ptr N) (state:Shown C ctrl tab N ptr X σ n)
    (buf:Buffer tab S N W ptr X) (narrow:27≤X.ix (header tab+1))
    (L:Lines b pc (emit (issue (header tab)) pc) prog) (start:σ.pc.val=pc)
    (sm:Small b (n+fee N)) (headerSmall:Small b (header tab+5)) :
    ∃τ cost,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) cost ∧ cost≤fee N ∧
      τ.pc.val=pc+width (issue (header tab)) ∧ index τ 24=(axes x).length ∧
      index τ 15=index σ 16 ∧ index τ 19=N ∧
      Shown C ctrl tab N ptr X τ (n+fee N) ∧ OnHeader τ X ptr N ∧
      (∀i,Small b i→quiet i→index τ i=index σ i) := by
  have low:=StencilQuiet.low tab
  have edge:=buf.live.rptr
  have shift:=buf.ptr
  have dim:=buf.live.dim
  have cap:Capped (index σ) n:=by
    intro i
    have e:=state.low _ (idx b i).isLt
    rw [index,show idx b (idx b i).val=idx b i from Fin.ext (idx_eq (idx b i).isLt)] at e
    exact e
  have size:index σ (header tab)=N:=(state.keep _ (headerSmall.down (by omega))
    (by unfold pinned;omega)).trans dim
  have right:index σ (header tab+5)+N=ptr:=by
    rw [state.keep _ headerSmall (by unfold pinned;omega),←shift]
  have nd:(axes x).Nodup:=auth.state.mounted.st.armed.ready.table.sparse.1
  have mapped:=unique _ nd pin.ok.inj
  have valid:∀i∈(axes x).map name,i<N:=by
    intro i m
    obtain ⟨j,mj,rfl⟩:=List.mem_map.mp m
    exact Nat.lt_of_lt_of_le (pin.ok.lt _ mj) bound
  obtain ⟨y,body,val,count,high,keep⟩:=price low right size (by have:=dir.lo;omega)
    mapped (directory dir on) valid
  rw [List.length_map] at val
  obtain ⟨τ,q,path,pay,after,eq,data,result⟩:=
    realize (C:=C) (I:=I) (H:=H) body L (headerSmall.down (peak_ok low)) start cap sm
  have same(i:Nat)(si:Small b i)(x:quiet i):index τ i=index σ i:=
    (eq i si).trans (keep i x)
  refine ⟨τ,q,path,pay,after,(eq 24 (headerSmall.down (by omega))).trans val,
    (eq 15 (headerSmall.down (by omega))).trans count,(eq 19 (headerSmall.down (by omega))).trans high,
    ⟨?_,data.trans state.data,result.trans state.out,?_⟩,?_,same⟩
  · intro i si pin
    exact (same _ si (by unfold pinned at pin;unfold quiet;omega)).trans (state.keep i si pin)
  · intro i si
    obtain ⟨k,run,le⟩:=body
    rw [eq i si]
    exact Nat.le_trans (run.boundary cap i) (Nat.add_le_add_left le n)
  intro i lo hi
  exact (same _ (dir.cap.down (by have:=dir.hi;omega))
    (by have:=dir.lo;unfold quiet;omega)).trans (on _ lo hi)

#print axioms loaded
end WidthScan
end Foreign.Weave
end WordAudit
