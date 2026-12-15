import WordClockFound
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


open Native.Low32.Salary.Roster.Journal.Meter
open WordClockMin (bid)
variable {dest alt:Nat}


def Returned (a:Recipe .rect (2*k) (4*k+1)) (C:Codec F f) (u:Input F P) (prog:List Code)
    (S:FiveStore.Store F) (B:Ctrl F P) (base len D₀ pc fuel:Nat) (old τ:State b f):Prop:=
  ∃ X n, Buffer a.tab S (physical u.n) (width u.n) D₀ X ∧ Start prog u (pack B X pc) n ∧ n≤fuel ∧
    base+2*len≤X.ix (header a.tab+1) ∧ Facing C B a.tab (physical u.n) D₀ X τ ∧
    ∀i,31<i→Small b i→(i<base ∨ base+2*len≤i)→index τ i=index old i

theorem Received.close
    (r:Received a C u prog S B sc x dec N R w K (Virtual.vector V lhs rhs) (Virtual.prices M lhs rhs)
        base len D₀ pc fuel retPc done old H₀ (FiveScan.run (task x)).winner s)
    (reg:Virtual.StateOf s.file V M rows R w K lhs rhs N) (hit:atReg s.file.env .hit rows)
    (safe:Small b fuel) (lo:31<base) (space:Small b 31)
    (small:Small b (retPc+1)) (site:Lines b (retPc+1) [.ordinary (.jump (done+12))] prog)
    (L:RouteTo b done alt prog) (ok:Ready sc u x)
    (stamp:Large.receipt sc u x old dec N (Virtual.vector V lhs rhs) (Virtual.prices M lhs rhs)):
    ∃ τ J m,Run C I prog s (.step ⟨τ,J⟩) m ∧ m≤15 ∧
      Dispatch sc u x s.file ⟨τ,J⟩ dec N rows R w K V M lhs rhs done alt ∧
      Returned a C u prog S B base len D₀ pc fuel old τ:=by
  obtain ⟨X,n,buf,start,size,top,_,out⟩:=r.1
  have high:31<X.ix (header a.tab+1):=by omega
  cases result:(FiveScan.run (task x)).winner with
  | none=>
    rw [result] at out
    obtain ⟨pos,_,park,keep⟩:=out
    have tag:=receipt_through (τ:=s.cpu) stamp (fun i l h=>
      keep _ (by omega) (space.down h) (.inl (by omega)))
    obtain ⟨τ,J,m,run,fee,d,f,p⟩:=L.exhausted (C:=C) (I:=I) pos park ok result reg hit space high tag
    exact ⟨τ,J,m,run,fee,d,X,n,buf,start,size,top,f,
      fun i l sm q=>(p _ l sm).trans (keep _ (by omega) sm q)⟩
  | some g=>
    rw [result] at out
    obtain ⟨eq,_,_,keep⟩:=out
    have atPc:s.cpu.pc.val=retPc+1:=
      (congrArg (fun w:Machine b f=>w.cpu.pc.val) eq).trans (idx_eq small)
    have v:Facing C B a.tab (physical u.n) D₀ X s.cpu:=by
      rw [eq]
      exact ⟨fun i sm _=>keyAt B C X (retPc+1) (safe.down size) start.moves.2 i sm,rfl,rfl⟩
    obtain ⟨head,_,ad⟩:=r.2.2.2 _ result
    obtain ⟨τ,J,run,d,f,p⟩:=L.found (C:=C) (I:=I) site atPc v ok result reg hit space high
      r.2.2.1 lo head ad
    refine ⟨τ,J,8,run,by decide,d,X,n,buf,start,size,top,f,?_⟩
    intro i l sm q
    have access:index s.cpu i=X.ix i:=by
      rw [eq]
      exact keyAt B C X (retPc+1) (safe.down size) start.moves.2 i sm
    exact (p _ l sm).trans (access.trans (keep i (by omega) sm q))

theorem Dispatch.clean (d:Dispatch sc u x H s dec N rows R w K V M lhs rhs done alt):
    Scratch.Clean H s.file:=by
  rcases d with ⟨_,_,_,_,_,e⟩|⟨_,_,_,_,p⟩
  · rw [e];exact Scratch.Clean.same _
  exact p.clean

#print axioms Received.close
end Reseat
end Repair
end WordRAM.FieldCPU

