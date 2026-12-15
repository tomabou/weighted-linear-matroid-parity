
import WordClockPage
import WordClockCursor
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
def ceiling (a:Recipe .rect (2*k) (4*k+1)) (u:Input F P) (n:Nat):=
  n+StencilRawRead.cost a.tab (width u.n)

def Stocked (pk:Packet a C u S prog sc x σ base gate tree g₀)
    (H:File b) (dec:Coord→Option Nat) (N R w K stop:Nat)
    (V:Store) (M:Nat→Int) (inv:Bank x→Machine b f→Prop) :=
  Small b (ceiling a u pk.n+24) ∧
  ∀ Y:Tape F,
    Buffer a.tab S (physical u.n) (width u.n) pk.D₀ Y →
    Frame a.tab (physical u.n) pk.D₀ (visible pk.X σ) Y →
    Y.mem 1=0 → (∀i,27≤i→Y.ix i=(visible pk.X σ).ix i) →
    Start prog u (pack pk.B Y (gate+16)) (ceiling a u pk.n) →
    ∃ pg:Page sc u x dec N V M base tree σ Y a.tab (physical u.n) pk.D₀ (ceiling a u pk.n),
      Reloads pg C pk.B H R w K stop inv

theorem jumpAvailable (L:PointAt a b stop gate done retPc miss prog)
    (s:Start prog u (pack B X (gate+16)) n) :
    Start prog u (pack B X miss) n := by
  refine ⟨⟨?_,s.moves.2⟩,s.prog,s.rows,s.pairs,s.columns⟩
  have lim:=Nat.le_trans (Address.static_ok (erase prog) (retPc+0)) s.prog
  rw [erased,L.test.line 0 (by simp)] at lim
  change Address.base (.reg 1)+miss≤n at lim
  exact Nat.le_trans (Nat.le_add_left _ _) lim

theorem stocked (pk:Packet a C u S prog sc x σ base gate tree g₀)
    (on:Live sc u x dec N R w K V M base stop inv tree σ H)
    (drive:PointAt a b stop gate done retPc miss prog)
    (L:CodeAt b miss pc win fail start prog)
    (memory:Stocked pk H dec N R w K stop V M inv)
    {s:Machine b f} (v:pk.returned H retPc miss s)
    (zero:FiveScan.lookup (task x) g₀=0) :
    ∃τ d,Run C (env C u weights) prog s (.step τ) d ∧ d≤103 ∧
      Served sc u x dec N R w K V M base start stop inv tree σ τ := by
  obtain ⟨Y,buf,fm,read,stable,pre,rfl⟩:=v
  obtain ⟨page,reload⟩:=memory.2 Y buf fm (read.trans zero) stable pre
  rw [ite_eq_left zero]
  obtain ⟨τ,d,run,cost,ready⟩:=page.served (weights:=weights)
    L on (jumpAvailable drive pre) memory.1 reload
  exact ⟨τ,d,run,by omega,ready⟩

structure Depot (a:Recipe .rect (2*k) (4*k+1)) (C:Codec F f) (u:Input F P)
    (prog:List Code) (S:FiveStore.Store F)
    (sc:Scalars P) (x:Sheet F P) (dec:Coord→Option Nat) (N R w K:Nat)
    (V:Store) (M:Nat→Int) (base start stop gate done retPc miss pc win fail:Nat)
    (inv:Bank x→Machine b f→Prop) (out:Option Key→Machine b f→Prop) : Prop where
  check:PointAt a b stop gate done retPc miss prog
  carry:CodeAt b miss pc win fail start prog
  atRoot:∀{tree σ H},Live sc u x dec N R w K V M base stop inv tree σ H→index σ 15=base
  silent:∀{tree σ τ H},Live sc u x dec N R w K V M base stop inv tree σ H→headKey tree=none→
    Nudge σ τ→ τ.pc.val=done→index τ 4=0→ out none ⟨τ,H⟩
  deck:∀{tree σ H g},Live sc u x dec N R w K V M base stop inv tree σ H→headKey tree=some g→
    Listed (task x) g→∃ pk:Packet a C u S prog sc x σ base gate tree g,
      (∀s,pk.returned H retPc miss s→FiveScan.lookup (task x) g≠0→ out (some g) s) ∧
      Stocked pk H dec N R w K stop V M inv

theorem Depot.service (h:Depot a C u prog S sc x dec N R w K V M
    base start stop gate done retPc miss pc win fail inv out) :
    Service a C u weights prog S sc x dec N R w K V M base start stop inv out := by
  apply Station.service (gate:=gate) (done:=done) (retPc:=retPc) (miss:=miss)
  refine ⟨h.check,h.atRoot,h.silent,?_⟩
  intro tree σ H g on key listed
  obtain ⟨pk,hit,turn⟩:=h.deck on key listed
  exact ⟨pk,hit,fun _ v zero=>stocked pk on h.check h.carry turn v zero⟩

#print axioms Depot.service
end Reseat
end Repair
end WordRAM.FieldCPU
