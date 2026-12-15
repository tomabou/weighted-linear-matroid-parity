import WordAuditFacade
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






variable {popAt:Nat}

theorem single {a0:Ready sc job.u x}
    (w:Wiring recipe b prog out pc start pos popAt done)
    (c:Setup recipe.tab job b X S B W sc z x buf name D top)
    (track:Tracked job.u x D) (paid:Debit a0 D y E bill)
    (issue:Issued job.u x bill D E t) (key:t.key=some (k,δ)) (mj:j∈t.children)
    (pre:Start prog job.u (pack ctrl X (pc+2)) n) (atPc:σ.pc.val=popAt)
    (e:Campus job C ctrl recipe.tab X z buf k n σ H) (s:Surface H.main job.N x name)
    (stack:Nest.Output H.main (j::xs).reverse) (room:Small b (n+gained job+1))
    (tail:∀ (υ:State b f) (Y:File b),υ.pc.val=popAt→
      Campus job C ctrl recipe.tab X z buf k (n+gained job) υ Y→
      Archive σ υ (arena recipe.tab job) job.N→
      Reply H.main Y.main job.u x k t name [j]→
      Nest.Output Y.main xs.reverse→
      Driver recipe C job.u weights prog post S es bills ⟨υ,Y⟩ reads host) :
    Driver recipe C job.u weights prog post S es bills ⟨σ,H⟩ reads (tariff job+host):=by
  have lim:=c.ids j (child_member issue key mj)
  obtain ⟨span,bound⟩:=c.space pre (room.down (by omega))
  obtain ⟨τ,A,pop,endAt,fixed,child,frame,aux,rest,last,same⟩:=
    Nest.popStep (C:=C) (I:=env C job.u weights) w.side atPc w.space stack
  have hi:arena recipe.tab job+64*job.N≤X.ix (header recipe.tab+1):=by
    have:=gap job c.metaEq
    have:=c.placed
    omega
  obtain ⟨m,archive⟩:=e.grab hi span fixed child (by omega) aux
  have v:=s.keep a0 c.lim frame w.space
  have cost:358+13*j+(stockedCost job.u job.N+(206+host))≤tariff job+host:=by
    unfold tariff
    omega
  have sm:Small b (n+WidthScan.rate job.N+perCost job.u):=
    room.down (by unfold gained;omega)
  have found:Small b out.found:=w.pass.cap.down (Nat.le_add_right _ _)
  have absent:Small b out.absent:=w.fail.cap.down (Nat.le_add_right _ _)
  refine Driver.pad (Nat.le_refl reads) cost (.host pop
    (runStocked c.metaEq c.placed track paid issue mj w.doors w.location w.first w.base w.close
      endAt found absent pre m.shown c.buffer c.bank c.pin c.orig c.topOK m.park c.dir m.live m.known
      m.dims sm child c.labels m.table v.ledger c.lim v.blocks v.gates ?_ ?_))
  · intro i d eq
    cases Option.some.inj (eq.symm.trans key)
    exact m.parent
  intro i d eq υ Z main table _ atDest answer keep park live shown
  cases Option.some.inj (eq.symm.trans key)
  have space:Small b (Nest.encode (response job.u x j k t name)):=by
    cases h:response job.u x j k t name with
    | none => exact small_zero
    | some i =>
      have le:=shown.low 20 (w.space.down (by decide))
      rw [answer i h] at le
      exact room.down (by change i+1≤n+gained job+1;unfold gained;omega)
  rw [←main] at rest last
  obtain ⟨Y,q,run,fee,built,keepAux,output⟩:=
    Nest.commit_ok (C:=C) (I:=env C job.u weights) (S:=Z) (w.lines _) atDest w.space
      rest last answer space
  have ark:=archive.trans (Archive.restore keep w.space)
  have e':Campus job C ctrl recipe.tab X z buf k (n+gained job) υ Z:=by
    rw [gained,←Nat.add_assoc]
    exact e.regain ark shown park live table span
  have loc:Small b popAt:=w.side.cap.down (Nat.le_add_right _ _)
  refine Driver.pad (Nat.le_refl reads) (Nat.add_le_add_right fee _) (.host run
    (tail _ _ (idx_eq loc) (e'.going _ keepAux) ?_ ?_ output))
  · exact ark
  refine ⟨frame.trans (main ▸ built.toKept),?_,?_⟩
  · intro g mg
    obtain rfl:=List.mem_singleton.mp mg
    exact built.now
  intro g sg ne
  rw [built.prior g sg (by simpa using ne),main,same]

#print axioms single
end Foreign.Weave
end WordAudit
