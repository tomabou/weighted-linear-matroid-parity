import WordClockInstall
namespace WordRAM.FieldCPU
open Lean.Grind Ordinary Native ParityCode ParityPrice ForestLine.Executable
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative WordRelative.Source
open PortController (grand)
open PortBill (physical)
open FiveBound (width)
open FiveStore (Op)
open WordOrbit.Address (advance fresh)
open RollKernel (Recipe)
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f k top allowance renew j reads : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {weights : Ix b→ Word b} {prog : List Code}
  {S T : FiveStore.Store F} {es : List (Op F)} {name : Nat→Nat}
  {a : Recipe .rect (2*k) (4*k+1)} {tab : TensorBlocks.Table}
  {x y : Sheet F P} {D E : PortLedger.Record} {v : Ready sc u x}
  {g : Bill} {r : WordAudit.Tick F P} {m : Slip} {δ : ParityPrice.Lex P}
  {s : Machine b f} {inv : Invoice F P} {ls : List (Invoice F P)} {c : Cursor sc u}


variable {L : Layout F P b f} {tax : Nat}





open FiveIndexCost (depth)

variable {R w : Nat}



namespace Repair
open WordClockMin (task pair)
open WordAudit.Clock.Heap (Route Sound Touched Isolated Replaced fromLeaf owner words headKey item)
open WordAudit.Clock.Cap (Engine)
open WordRAM.Native.Probe (index)
open WordClockTrace (Key path repair)
open FiveScanTree (Tree pop Good model)
open FiveScan (walk earlier lookup Listed)

variable {post ret:Machine b f→Prop} {pc q start stop base len N n h d : Nat}
  {σ τ : State b f} {H : File b} {V:Store} {M:Nat→Int} {K:Nat} {dec:Coord→Option Nat}

variable {t:Bank x} {inv:Bank x→Machine b f→Prop}
  {out:Option Key→Machine b f→Prop}



open Native.Consult (Header Display Saved first second orientedCell testCell exitPC reloaded reload)
open RollCode (Tape pack)
open Native.Probe (Lines oriented)
open StencilRelink (Buffer Frame)
variable {B:Ctrl F P} {X Y:Tape F} {D₀ retPc miss gate done p i :Nat}


namespace Reseat
open StencilCode ParityMachine
open RollCode (setI)
variable {Z:Tape F} {v₁ v₂ p₀ rPtr stopPtr color:Nat}


variable {t:TensorBlocks.Table} {u₀:Nat}

open WordAudit.Clock (Cycle.Array Cycle.loc Cuts.pop)
open WordAudit.Clock
variable {names colorAt J:Nat→Nat} {xs:List Nat} {slot cut endAt win fail line arg:Nat}


variable {old:State b f}

variable {I:InputROM b f}



open Native.Alarm (Quote Ground Label ReadyClock)
open WordClockMin (role hgt o both)
open WordClockJump (active)
variable {sender:Nat} {lane side:Bool}



open WordAudit.Clock.Heap (Pins)
variable {tree:Bank x}


variable {g₀:Key}

open FiveScanFast (eventTree)
open WordAudit.Clock.Heap.Seed (Wired firstNode)
variable {pre tail:List Code} {z:Nat}

open WordAudit.Clock.Heap (mutableRoot)
variable {i' j' p' n' :Nat}
variable {s₀ s₁:FiveScanFast.Lane (task x)}

variable {v₀ v₃:Datum x} {υ:State b f}

open StencilPort (header)
variable {fuel:Nat} {H₀ H₁:File b}

namespace SeedStage
open FiveScanFast (step series axis bank arranged)
abbrev Lane (x:Sheet F P) := FiveScanFast.Lane (task x)
def sourceLane (x:Sheet F P) (i:Nat) (r:Bool) : Lane x :=
  let a:=task x
  FiveScanFast.start a i r (FiveScanFast.bank a r (!a.g.pos i)) (arranged a r _)

variable {ls₀:List (Lane x)}


theorem built (e:AtLeaf (FiveScanTree.build (earlier (task x)) (step (task x)) n ls₀) base p
      (some ((i,j),s₀))) : ∃k∈ls₀,step (task x) k=some ((i,j),s₀):=by
  induction n generalizing ls₀ base with
  | zero=>
    cases ls₀ with
    | nil =>
      rw [FiveScanTree.build,AtLeaf] at e;have:=e.2;contradiction
    | cons z t=>
      rw [FiveScanTree.build,AtLeaf] at e;exact ⟨z,List.mem_cons_self,e.2.symm⟩
  | succ n ih=>
    simp only [FiveScanTree.build,FiveScanTree.join,AtLeaf] at e
    rcases e with f|f
    · obtain ⟨z,k,q⟩:=ih f;exact ⟨z,List.mem_of_mem_take k,q⟩
    · obtain ⟨z,k,q⟩:=ih f;exact ⟨z,List.mem_of_mem_drop k,q⟩

theorem sourceLanes (h:s₀∈FiveScanFast.starts (task x)):
    ∃k∈(task x).xs,∃r,s₀=sourceLane x k r:=by
  unfold FiveScanFast.starts at h
  obtain ⟨k,m,v⟩:=List.mem_flatMap.mp h
  refine ⟨k,m,?_⟩
  cases eq:(task x).g.pos k <;> simp [eq] at v <;> rcases v with v|v
  · exact ⟨true,by simp [sourceLane,eq,v]⟩
  · exact ⟨false,by simp [sourceLane,eq,v]⟩
  · exact ⟨true,by simp [sourceLane,eq,v]⟩
  · exact ⟨false,by simp [sourceLane,eq,v]⟩

theorem actual (h:AtLeaf (seedHeap x) base p (some ((i,j),s₀))) :
    i∈(task x).xs ∧ role x i=.plus ∧ ∃r,step (task x) (sourceLane x i r)=some ((i,j),s₀):=by
  obtain ⟨s,m,eq⟩:=built h
  obtain ⟨k,ma,r,rfl⟩:=sourceLanes m
  have known:=FiveScanFast.cursor (task x) (sourceLane x k r)
  rw [eq,FiveScanTree.rest] at known
  unfold sourceLane at known
  rw [FiveScanFast.seed] at known
  have mem:(i,j)∈FiveScan.stream (task x) (k,FiveScan.group (task x) r):=
    known ▸ List.mem_cons_self
  obtain ⟨m,h⟩:=List.mem_filter.mp mem
  obtain ⟨_,_,e⟩:=List.mem_map.mp m
  have eq':k=i:=(Prod.mk.inj e).1
  subst k
  simp only [FiveScan.eligible,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨ma,h.1.1,r,eq⟩

abbrev roster (x:Sheet F P) (i:Nat) (r:Bool):=Cuts.bank x r (!(task x).g.pos i)
abbrev cutAt (x:Sheet F P) (i:Nat) (r up:Bool):= Cuts.gap x i r (!(task x).g.pos i) up

theorem initial (h:role x i=.plus) (r:Bool):
    Follows x (sourceLane x i r) i (roster x i r) (task x).g.block ((task x).g.block i)
      (cutAt x i r true) (cutAt x i r false):=by
  unfold Follows sourceLane
  rw [FiveScanFast.seed]
  exact (Cuts.seed (lane:=r) h).symm

theorem loaded {r:Bool} (h:role x i=.plus)
    (e:step (task x) (sourceLane x i r)=some ((i,j),s₀))
    (g:WordClockJump.Good (roster x i r) (task x).g.block J):
    ∃slot,Cuts.pop (roster x i r) (task x).g.block J ((task x).g.block i)
      (cutAt x i r true) (cutAt x i r false)=some (j,slot) ∧ j∈roster x i r ∧
      Follows x s₀ i (roster x i r) (task x).g.block ((task x).g.block i)
        (cutAt x i r true) slot:=by
  have bound:cutAt x i r true≤(roster x i r).length:=List.length_filter_le _ _
  have st:=follows (initial h r) g bound
  cases pick:Cuts.pop (roster x i r) (task x).g.block J ((task x).g.block i)
      (cutAt x i r true) (cutAt x i r false) with
  | none =>rw [pick] at st;change FiveScanFast.step _ _=none at st;rw [e] at st;contradiction
  | some u =>
    obtain ⟨k,l⟩:=u
    rw [pick] at st
    obtain ⟨r₀,next,suf⟩:=st
    rw [e] at next
    cases next
    exact ⟨l,rfl,((boundPop pick).resolve_right (Nat.not_lt_of_ge bound)).2,suf⟩

#print axioms loaded
#print axioms actual
end SeedStage
end Reseat
end Repair
end WordRAM.FieldCPU

