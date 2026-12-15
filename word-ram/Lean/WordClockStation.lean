import WordClockReadPoint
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


structure Packet (a:Recipe .rect (2*k) (4*k+1)) (C:Codec F f) (u:Input F P)
    (S:FiveStore.Store F) (prog:List Code) (sc:Scalars P) (x:Sheet F P)
    (σ:State b f) (base gate:Nat) (t:Bank x) (g:Key) where
  B:Ctrl F P
  X:Tape F
  name:Nat→Nat
  mark:Nat
  D₀:Nat
  n:Nat
  parked:Parked C B X a.tab (physical u.n) D₀ n σ
  slot:Cell σ n (owner (pair sc x) t base) x.line name g.1 g.2 X
  start:Start prog u (pack B X (gate+16)) n
  room:Small b (n+StencilRawRead.cost a.tab (width u.n))
  buf:Buffer a.tab S (physical u.n) (width u.n) D₀ X
  data:WordField.Model x.line name mark S
  fit:mark≤physical u.n

variable {g₀:Key}

def Packet.returned (pk:Packet a C u S prog sc x σ base gate t g₀)
    (H:File b) (retPc miss:Nat) :=
  Answer C a u S pk.B (visible pk.X σ) x g₀ H pk.D₀ retPc miss prog (gate+16) pk.n

theorem Packet.visit (pk:Packet a C u S prog sc x σ base gate t g₀)
    (L:PointAt a b stop gate done retPc miss prog)
    (on:Live sc u x dec N R w K V M base stop inv t σ H)
    (pos:index σ 15=base) (eq:headKey t=some g₀) (listed:Listed (task x) g₀) :
    Part a C u weights prog S ⟨σ,H⟩ (pk.returned H retPc miss) 1 25 := by
  have key:=on.state.invariant.2.2 (by rw [eq];rfl)
  exact readPoint sc L on.regs.1 pos key on.regs.2.2 on.regs.2.1
    pk.parked pk.slot pk.start pk.room pk.buf pk.data pk.fit listed

structure Station (a:Recipe .rect (2*k) (4*k+1)) (C:Codec F f) (u:Input F P)
    (weights:Ix b→Word b) (prog:List Code) (S:FiveStore.Store F)
    (sc:Scalars P) (x:Sheet F P) (dec:Coord→Option Nat) (N R w K:Nat)
    (V:Store) (M:Nat→Int) (base start stop gate done retPc miss:Nat)
    (inv:Bank x→Machine b f→Prop) (out:Option Key→Machine b f→Prop) : Prop where
  code:PointAt a b stop gate done retPc miss prog
  atRoot:∀{t σ H},Live sc u x dec N R w K V M base stop inv t σ H→index σ 15=base
  silent:∀{t σ τ H},Live sc u x dec N R w K V M base stop inv t σ H→headKey t=none→
    Nudge σ τ→ τ.pc.val=done→index τ 4=0→ out none ⟨τ,H⟩
  deck:∀{t σ H g},Live sc u x dec N R w K V M base stop inv t σ H→headKey t=some g→
    Listed (task x) g→∃ pk:Packet a C u S prog sc x σ base gate t g,
      (∀s,pk.returned H retPc miss s→FiveScan.lookup (task x) g≠0→ out (some g) s) ∧
      (∀s,pk.returned H retPc miss s→FiveScan.lookup (task x) g=0→
        ∃τ d,Run C (env C u weights) prog s (.step τ) d ∧ d≤103 ∧
          Served sc u x dec N R w K V M base start stop inv t σ τ)

theorem Station.service (h:Station a C u weights prog S sc x dec N R w K V M
    base start stop gate done retPc miss inv out) :
    Service a C u weights prog S sc x dec N R w K V M base start stop inv out := by
  constructor
  · intro t σ H on key
    have empty:index σ base=0:=by
      have z:=on.state.packed.typed
      rw [key] at z;exact z
    obtain ⟨τ,run,atT,zero,fr⟩:=startProbe (C:=C) (I:=env C u weights) (H:=H)
      h.code.route.seek on.regs.1 (h.atRoot on) on.regs.2.2 h.code.route.none h.code.route.small
    rw [empty,ite_eq_left rfl] at atT
    exact ⟨_,_,run,h.silent on key fr atT (zero.trans empty),by omega⟩
  · intro t σ H g on key listed nz
    obtain ⟨pk,hit,_⟩:=h.deck on key listed
    obtain ⟨s,i,run,v,cost⟩:=pk.visit (weights:=weights) h.code on (h.atRoot on) key listed
    exact ⟨s,i,run,hit s v nz,by omega⟩
  intro t σ H g on key listed zero
  obtain ⟨pk,_,reload⟩:=h.deck on key listed
  obtain ⟨s,i,run,v,cost⟩:=pk.visit (weights:=weights) h.code on (h.atRoot on) key listed
  obtain ⟨τ,d,rest,fee,ready⟩:=reload s v zero
  exact ⟨τ,_,run.append rest,ready,by omega⟩

#print axioms Station.service
end Repair
end WordRAM.FieldCPU
