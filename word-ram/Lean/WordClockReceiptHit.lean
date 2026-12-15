import WordClockLiftHit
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

variable {rows hitPc:Nat} {lhs rhs:Nat→Nat}

theorem Received.wire
    (r:Received a C u prog S B sc x dec N R w K (Virtual.vector V lhs rhs) (Virtual.prices M lhs rhs)
        base len D₀ pc fuel retPc done old H₀ (some g₀) s)
    (reg:Virtual.StateOf s.file V M rows R w K lhs rhs N) (hit:atReg s.file.env .hit rows)
    (lo:28≤base) (small:Small b (retPc+1)) (site:Lines b (retPc+1) [.ordinary (.jump hitPc)] prog)
    (loc:Lines b hitPc offerCode prog):
    ∃ τ J,Run C I prog s (.step ⟨τ,J⟩) 7 ∧ τ.pc.val=hitPc+3 ∧
      WiredHit sc u x s.cpu τ s.file J dec N rows R w K V M lhs rhs (pair sc x g₀):=by
  have atPc:s.cpu.pc.val=retPc+1:=by
    obtain ⟨X,_,_,_,_,_,_,eq,_,_,_⟩:=r.1
    exact (congrArg (fun w:Machine b f=>w.cpu.pc.val) eq).trans (idx_eq small)
  have step:Native.Tick C I prog s (.step ⟨go s.cpu hitPc,s.file⟩) 1:=
    site.issue (i:=0) (op:=.jump hitPc) (show 0<1 by decide) atPc rfl rfl
  obtain ⟨h,_,good⟩:=r.2.2.2 _ rfl
  have start:(go s.cpu hitPc).pc.val=hitPc:=idx_eq (loc.cap.down (Nat.le_add_right _ _))
  have pack:Cap.Offer sc u x (go s.cpu hitPc) dec N (Virtual.vector V lhs rhs)
      (Virtual.prices M lhs rhs) (index s.cpu base) (index s.cpu base+1) (pair sc x g₀):=
    ⟨good.leg₁,good.leg₂,good.fit₁,good.fit₂,good.content⟩
  obtain ⟨τ,J,w,pc',f⟩:=wireHit (C:=C) (I:=I) loc start reg hit r.2.2.1 lo h pack
  exact ⟨τ,J,.more step w,pc',f.got,f.price,f.row,f.blk,f.dig,f.clean,f.kept,f.data,f.out⟩

theorem Install.offer
    (h:Install a C u prog S B X sc x dec N R w K (Virtual.vector V lhs rhs)
      (Virtual.prices M lhs rhs) name top base len D₀ z n σ H)
    (beginAt:z=pre.length) (code:prog=bundle a pre done tail)
    (small:Small b (returnPc a z+1)) (exit:Small b done)
    (price:Virtual.StateOf H V M rows R w K lhs rhs N)
    (hit:atReg H.env .hit rows)
    (site:Lines b (returnPc a z+1) [.ordinary (.jump hitPc)] prog)
    (loc:Lines b hitPc offerCode prog)
    (won:(FiveScan.run (task x)).winner=some g₀):
    ∃ s τ J j,Run C (env C u weights) prog ⟨σ,H⟩ (.step ⟨τ,J⟩) j ∧
      Received a C u prog S B sc x dec N R w K (Virtual.vector V lhs rhs) (Virtual.prices M lhs rhs)
        base len D₀ (z+109+16) (reserve a u (seedHeap x) n)
        (returnPc a z) done σ H (some g₀) s ∧
      τ.pc.val=hitPc+3 ∧ WiredHit sc u x s.cpu τ s.file J dec N rows R w K V M lhs rhs (pair sc x g₀) ∧
      Scratch.Clean H J ∧
      j≤seedCost x R w+effort x R w+FiveScan.reads (task x)*inspect a u.n+7 := by
  obtain ⟨s,j,run,r,clean,good,h₀,cost⟩:=
    h.readoutStable (weights:=weights) beginAt code small exit price hit
  rw [won] at r
  obtain ⟨τ,J,u',pos,f⟩:=r.wire (I:=env C u weights) good h₀ h.span.lo small site loc
  exact ⟨s,τ,J,j+7,run.append u',r,pos,f,clean.trans f.clean,Nat.add_le_add_right cost _⟩

#print axioms Install.offer
end Reseat
end Repair
end WordRAM.FieldCPU

