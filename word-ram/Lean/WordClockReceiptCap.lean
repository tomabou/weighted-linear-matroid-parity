import WordClockCapWire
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


open WordClockMin (bid scan chosen)

theorem capReceipt (ok:Ready sc u x) (first:WordClockMin.first x=some j)
    (lost:(FiveScan.run (task x)).winner=none):
    x.time sc=some (o x+bid x j) ∧ x.cap=some ((o x+bid x j)+(o x+bid x j)) ∧
      x.book.winner x.line.desk x.line.mark=some j:=by
  have selected:=first
  rw [WordClockMin.stable] at selected
  obtain ⟨m,f,_⟩:=Books.won selected
  have paid:=(WordClockMin.paid ok m f).2
  have pred:scan x=FiveScan.run (task x):=(FiveScanFast.agree _).1
  obtain ⟨clock,eq⟩:=WordClockMin.dispatch ok
  rw [WordClockMin.chosen,pred,lost,first] at clock
  simp only [Option.map_some,paid] at clock
  exact ⟨clock,(eq _ clock).mpr (by rw [pred];exact lost),selected⟩

theorem hitReceipt (ok:Ready sc u x)
    (won:(FiveScan.run (task x)).winner=some g₀):
    x.time sc=some (o x+pair sc x g₀) ∧
      (∀t,x.cap=some t→ (o x+pair sc x g₀)+(o x+pair sc x g₀)<t):=by
  have pred:scan x=FiveScan.run (task x):=(FiveScanFast.agree _).1
  have clock:=(WordClockMin.dispatch ok).1
  rw [WordClockMin.chosen,pred,won] at clock
  refine ⟨clock,?_⟩
  rcases (WordClockMin.strict x).2 with ⟨_,e,_⟩|⟨p,_,_,_,h,_,l⟩
  · rw [pred,won] at e;contradiction
  rw [pred,won] at h
  obtain rfl:=Option.some.inj h
  rw [←WordClockMin.scaled sc]
  exact l.early

theorem Install.capOffer
    (h:Install a C u prog S B X sc x dec N R w K (Virtual.vector V lhs rhs)
      (Virtual.prices M lhs rhs) name top base len D₀ z n σ H)
    (beginAt:z=pre.length) (code:prog=bundle a pre done tail)
    (small:Small b (returnPc a z+1)) (loc:Lines b done cappedCode prog)
    (price:Virtual.StateOf H V M rows R w K lhs rhs N)
    (hit:atReg H.env .hit rows)
    (lo:30<base)
    (saved:SavedCap sc u x σ dec N (Virtual.vector V lhs rhs) (Virtual.prices M lhs rhs) j)
    (first:WordClockMin.first x=some j)
    (lost:(FiveScan.run (task x)).winner=none):
    ∃ s τ J k,Run C (env C u weights) prog ⟨σ,H⟩ (.step ⟨τ,J⟩) k ∧
      Received a C u prog S B sc x dec N R w K (Virtual.vector V lhs rhs) (Virtual.prices M lhs rhs)
        base len D₀ (z+109+16) (reserve a u (seedHeap x) n) (returnPc a z) done σ H none s ∧
      τ.pc.val=done+3 ∧ index τ 30=j ∧
      WiredHit sc u x s.cpu τ s.file J dec N rows R w K V M lhs rhs (bid x j) ∧
      Scratch.Clean H J ∧
      k≤seedCost x R w+effort x R w+FiveScan.reads (task x)*inspect a u.n+6 := by
  obtain ⟨s,m,run,r,clean,good,h₀,cost⟩:=
    h.readoutStable (weights:=weights) beginAt code small (loc.cap.down (Nat.le_add_right _ _)) price hit
  rw [lost] at r
  obtain ⟨_,_,_,_,_,_,_,pos,_,_,keep⟩:=r.1
  have cap:Small b 30:=h.span.cap.down (by omega)
  have live:=saved.through (τ:=s.cpu)
    (fun i l h=>keep _ (by omega) (cap.down h) (.inl (by omega)))
  obtain ⟨τ,J,q,ready,key,e⟩:=wireCap (C:=C) (I:=env C u weights) loc pos good h₀ cap first live
  exact ⟨s,τ,J,m+6,run.append q,r,ready,key,e,clean.trans e.clean,Nat.add_le_add_right cost _⟩

#print axioms capReceipt
#print axioms hitReceipt
#print axioms Install.capOffer
end Reseat
end Repair
end WordRAM.FieldCPU

