import WordClockClose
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


def jobFee (a:Recipe .rect (2*k) (4*k+1)) (u:Input F P) (x:Sheet F P) (R w:Nat):=
   seedCost x R w+effort x R w+FiveScan.reads (task x)*inspect a u.n+24

def ClockHome (a:Recipe .rect (2*k) (4*k+1)) (C:Codec F f) (u:Input F P) (prog:List Code)
    (S:FiveStore.Store F) (B:Ctrl F P) (base len D₀ n:Nat) (old τ:State b f):Prop:=
  ∃ X,Buffer a.tab S (physical u.n) (width u.n) D₀ X ∧ Start prog u (pack B X τ.pc.val) n ∧
    base+2*len≤X.ix (header a.tab+1) ∧ Arena.Shown C B a.tab (physical u.n) D₀ X τ n ∧
    ∀i,31<i→Small b i→(i<base ∨ base+2*len≤i)→index τ i=index old i

theorem Dock.dispatch
    (h:Dock a C u prog S B X sc x dec N R w K (Virtual.vector V lhs rhs)
      (Virtual.prices M lhs rhs) name top base len D₀ pc z n σ H)
    (site:Site prog shelter pc z) (start:z=pre.length)
    (code:prog=bundle a pre done tail)
    (small:Small b (returnPc a z+1))
    (jump:Lines b (returnPc a z+1) [.ordinary (.jump (done+12))] prog)
    (L:RouteTo b done alt prog) (finish:done+16≤n) (final:alt≤n)
    (reg:Virtual.StateOf H V M rows R w K lhs rhs N) (hit:atReg H.env .hit rows)
    (lo:31<base) (ok:Ready sc u x)
    (stamp:Large.receipt sc u x σ dec N (Virtual.vector V lhs rhs) (Virtual.prices M lhs rhs)):
    ∃ s k,Run C (env C u weights) prog ⟨σ,H⟩ (.step s) k ∧ k≤jobFee a u x R w ∧
      (∃ G,Scratch.Clean H G ∧ Dispatch sc u x G s dec N rows R w K V M lhs rhs done alt) ∧
      Scratch.Clean H s.file ∧ Virtual.StateOf s.file V M rows R w K lhs rhs N ∧
      atReg s.file.env .hit rows ∧
      ClockHome a C u prog S B base len D₀ (reserve a u (seedHeap x) (n+8)+k) σ s.cpu:=by
  have space:Small b 31:=h.span.cap.down (by omega)
  obtain ⟨υ,k,p,cost,ready,safe⟩:=h.install (weights:=weights) site
  obtain ⟨s,j,r,res,clean,pv,oldHit,fee⟩:=
    ready.readoutStable (weights:=weights) start code small (L.bound.down (by omega)) reg hit
  have tag:=receipt_through (τ:=υ) stamp (fun _ l u=>safe _ (by omega) (space.down u))
  obtain ⟨τ,J,m,close,lim,d,ret⟩:=
    res.close (I:=env C u weights) pv oldHit h.room lo space small jump L ok tag
  have full:=p.append (r.append close)
  have same:Scratch.Clean H J:=clean.trans d.clean
  refine ⟨⟨τ,J⟩,k+(j+m),full,by unfold jobFee;omega,⟨_,clean,d⟩,same,same.stateOf reg (space.down (by decide)),
    same.reg _ _ hit (by decide) (by decide) (by decide),?_⟩
  have low:Arena.Low σ n:=by
    intro i
    have sm:Small b i.val:=i.isLt
    have a:=h.shown.low _ sm
    unfold index at a
    rw [show idx b i.val=i from Fin.ext (idx_eq sm)] at a
    exact a
  have bounded:Arena.Low τ (n+(k+(j+m))):=Arena.bound low h.start.prog full
  have position:τ.pc.val≤n:=by
    rcases d with ⟨eq,_⟩|⟨eq,_⟩
    · exact Nat.le_trans (Nat.le_of_eq eq) final
    exact Nat.le_trans (Nat.le_of_eq eq) finish
  obtain ⟨Y,q,store,init,atMost,top,f,keep⟩:=ret
  let fuel:=reserve a u (seedHeap x) (n+8)
  have up:n≤fuel:=by unfold fuel reserve;omega
  have big:=increase init (Nat.le_trans atMost (Nat.le_add_right fuel (k+(j+m))))
  refine ⟨Y,store,⟨⟨Nat.le_trans position (Nat.le_trans up (Nat.le_add_right _ _)),big.moves.2⟩,
    big.prog,big.rows,big.pairs,big.columns⟩,top,f.finish ?_,?_⟩
  · exact fun i=>Nat.le_trans (bounded i) (Nat.add_le_add_right up _)
  intro i l sm far
  exact (keep _ l sm far).trans (safe _ (by omega) sm)

#print axioms Dock.dispatch
end Reseat
end Repair
end WordRAM.FieldCPU

