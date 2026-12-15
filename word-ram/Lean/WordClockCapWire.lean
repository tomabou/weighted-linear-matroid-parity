import WordClockLiftHit
import WordClockDispatch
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

variable {rows:Nat} {lhs rhs:Nat→Nat}


open WordClockMin (bid)
structure SavedCap (sc:Scalars P) (u:Input F P) (x:Sheet F P) (σ:State b f)
    (dec:Coord→Option Nat) (N:Nat) (V:Store) (M:Nat→Int) (k:Nat):Prop where
  key:index σ 30=k
  pivot:Cuts.Pivot sc u x true dec N (index σ 28) (index σ 29) V M

theorem SavedCap.through
    (p:SavedCap sc u x σ dec N V M j)
    (h:∀i,28≤i→i≤30→index τ i=index σ i):
    SavedCap sc u x τ dec N V M j:=by
  refine ⟨(h _ (by decide) (by decide)).trans p.key,?_⟩
  rw [h 28 (by decide) (by decide),h 29 (by decide) (by decide)]
  exact p.pivot

def cappedCode:List Code :=
  [.ordinary (.lit (.reg 10) 28),.ordinary (.lit (.reg 11) 29),.prepare []]

theorem wireCap (loc:Lines b pc cappedCode prog) (atPc:σ.pc.val=pc)
    (price:Virtual.StateOf H V M rows R w K lhs rhs N) (hit:atReg H.env .hit rows)
    (cap:Small b 30) (key:WordClockMin.first x=some j)
    (paid:SavedCap sc u x σ dec N (Virtual.vector V lhs rhs) (Virtual.prices M lhs rhs) j):
    ∃ τ J,Run C I prog ⟨σ,H⟩ (.step ⟨τ,J⟩) 6 ∧ τ.pc.val=pc+3 ∧ index τ 30=j ∧
    WiredHit sc u x σ τ H J dec N rows R w K V M lhs rhs (bid x j):=by
  have p:Small b (pc+3):=loc.cap
  let t:=Probe.set σ 10 28
  let v:=Probe.set t 11 29
  have p1:t.pc.val=pc+1:=Probe.setpc atPc (p.down (by omega))
  have p2:v.pc.val=pc+2:=Probe.setpc p1 (p.down (by omega))
  have p3:(Ordinary.next v).pc.val=pc+3:=Probe.nextpc p2 p
  have g:index v 11=29:=Probe.set_ok (cap.down (by decide))
  have f:index v 10=28:=
    (Probe.set_index (cap.down (by omega)) (cap.down (by omega)) (by decide)).trans
      (Probe.set_ok (cap.down (by decide)))
  have clean:=Scratch.prepared v H [] (by decide)
  have last:Native.Tick C I prog ⟨v,H⟩ (.step ⟨Ordinary.next v,setup v H []⟩) 4:=by
    unfold Native.Tick Native.fetch
    rw [p2,loc.line _ (show 2<3 by decide)]
    exact .prepare (xs:=[]) small_zero (by simp)
  have kept (i:Nat) (sm:Small b i) (ix:i≠10) (iy:i≠11):index v i=index σ i:=by
    unfold v t
    rw [Probe.set_index sm (cap.down (by omega)) iy,Probe.set_index sm (cap.down (by omega)) ix]
  refine ⟨Ordinary.next v,setup v H [],.more
    (loc.issue (i:=0) (op:=.lit (.reg 10) 28) (τ:=t)
      (show 0<3 by decide) atPc rfl rfl)
    (.more (loc.issue (i:=1) (op:=.lit (.reg 11) 29) (τ:=v)
      (show 1<3 by decide) p1 rfl rfl) (.one last)),p3,
      (kept 30 cap (by decide) (by decide)).trans paid.key,?_⟩
  refine ⟨?_,clean.stateOf price (cap.down (by omega)),clean.reg _ _ hit (by decide) (by decide)
      (by decide),?_,?_,clean,kept,rfl,rfl⟩
  · change Cap.Offer _ _ _ _ _ _ _ _ (index v 10) (index v 11) _
    rw [f,g]
    have now:=paid.through (τ:=v) (fun i lo hi=>kept _ (cap.down hi) (by omega) (by omega))
    obtain ⟨X,Y,Z,e,d,r,m⟩:=now.pivot.token
    rw [ite_eq_left (by rfl)] at m
    obtain ⟨j',e',rfl⟩:=m
    obtain rfl:=Option.some.inj (e'.symm.trans key)
    exact ⟨by decide,by decide,cap.down (by decide),cap.down (by decide),Y,Z,e,d,r⟩
  · simpa [atReg,setup,bind] using (decode (b:=b) fits_zero)
  simpa [atReg,setup,bind] using (decode (b:=b) fits_zero)

#print axioms wireCap
end Reseat
end Repair
end WordRAM.FieldCPU

