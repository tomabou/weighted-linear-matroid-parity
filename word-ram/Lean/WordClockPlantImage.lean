import WordClockColdDock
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
variable {r:Bool} {parent dest fromPc nextPc:Nat}
open FiveScanFast (step starts)

def plantImage (pc stop:Nat) :=
  Cycle.code pc (pc+13) (pc+39) ++ (Burst.front (pc+17) ++
  (Burst.code 20 (pc+28) Burst.leaf ++ (Burst.code 21 stop Burst.payload ++
  Burst.code 20 stop Burst.emptyLeaf)))

theorem plantCode (atP:At pc (plantImage pc stop) prog)
    (hi:Small b (pc+50)) (exit:Small b stop) :
    Program b pc (pc+13) (pc+39) (pc+17) (pc+28) stop prog:=by
  unfold plantImage at atP
  obtain ⟨g,e⟩:=atP.split (n:=13) rfl
  obtain ⟨a,e⟩:=e.split (n:=4) rfl
  obtain ⟨c,e⟩:=e.split (n:=11) rfl
  obtain ⟨d,f⟩:=e.split (n:=11) rfl
  exact ⟨g.lines (n:=13) rfl (hi.down (by omega)),a.lines (n:=4) rfl (hi.down (by omega)),
    c.lines (n:=11) rfl (hi.down (by omega)),d.lines (n:=11) rfl (hi.down (by omega)),
    f.lines (n:=11) rfl hi,exit⟩

variable {A B':Bank x} {l r':Nat}

theorem branch (L:Lines b pc (Burst.code 20 stop Burst.branch) prog) (pos:σ.pc.val=pc)
    (ptr:index σ 20=p) (back:index σ 12=parent) (dst:index σ 16=q)
    (left:index σ 17=p+4) (right:index σ 18=p+4+words A)
    (lp:27≤p) (cap:Small b (p+4+words A+words B')) (exit:Small b stop):
    ∃τ,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 9 ∧ τ.pc.val=stop ∧
      (∀i,Small b i→i≠20→(i<p ∨ p+4≤i)→index τ i=index σ i) ∧ τ.data=σ.data ∧ τ.out=σ.out ∧
      Heap.Node τ p (p+4) (p+4+words A) parent ∧ index τ p=q ∧ index τ 20=p+4:=by
  have good:∀r∈Burst.branch,Burst.free σ 20 (p+Burst.branch.length) r:=by
    simp [Burst.branch,Burst.free]
  obtain ⟨τ,z,code,w⟩:=Burst.script (C:=C) (I:=I) (H:=H) L pos exit ptr (by omega)
    (show Small b (p+4) from cap.down (by omega)) good
  have eq:Burst.branch.map (Burst.val σ)=[q,p+4,p+4+words A,parent]:=by
    simp only [Burst.branch,List.map_cons,List.map_nil,Burst.val,dst,left,right,back]
  rw [eq] at w
  exact ⟨τ,z,code,w.keep,w.data,w.out,
    ⟨by omega,by omega,by omega,cap.down (by omega),w.words 1 _ rfl,w.words 2 _ rfl,w.words 3 _ rfl⟩,
    w.words 0 _ rfl,w.ptr⟩

theorem join (head:Heap.Node σ p (p+4) (p+4+words A) parent)
    (cap:Small b (p+4+words A+words B')) (dst:index σ p=q)
    (lhs:Heap.Seed.Wired sc u x dec N V M (pair sc x) σ A (p+4) p (firstNode B' (p+4+words A) p))
    (rhs:Heap.Seed.Wired sc u x dec N V M (pair sc x) σ B' (p+4+words A) p p):
    Heap.Seed.Wired sc u x dec N V M (pair sc x) σ
      (FiveScanTree.join (earlier (task x)) A B') p parent q:=by
  rw [FiveScanTree.join,Heap.Seed.Wired]
  refine ⟨head,cap,lhs,rhs,?_,dst⟩
  rw [Heap.tie,senderOrder]

#print axioms plantCode
#print axioms branch
#print axioms join
end SeedStage
end Reseat
end Repair
end WordRAM.FieldCPU

