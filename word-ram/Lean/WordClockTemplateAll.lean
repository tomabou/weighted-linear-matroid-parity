import WordClockTemplateFilled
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
open FiveScanFast (step)

namespace Full
variable {source:Nat→Nat}

open WordAudit.Clock.Agenda (Card pointer aliasOf)
open WordAudit.Clock.Agenda.Gap (cache offset label)
open WordAudit.Clock.Agenda.Gap.Pull (ReadyAt intact)
open Native.Low32.Deck (flag)
open Pane (address)
variable {shift:Nat}

open Native.Virtual (vector prices)
open Native.Virtual.Feed (Quoted rows)
variable {A:Native.Virtual.Feed.Map} {L₀ R₀:Nat→Nat} {m r₀ w₀:Nat}

open FiveScanTree (build join)
variable {jobs₀:List (Lane x)}
namespace Preorder


open Template (Stage Pointers shielded)
open WordAudit.Foreign.Weave (Capped)
variable {u₀ v₄ donePC root nilPC lowPC highPC prevPC backPC rPC leafPC:Nat}

def imageAt (T:TensorBlocks.Table) (pc:Nat):List Code:=
  setup T pc ++ (roll (entryAt T pc) (entryAt T pc+278) ++ footer (entryAt T pc+278))

theorem argWidth (T:TensorBlocks.Table):WordAudit.Foreign.Weave.width (argCode T)=81:=by rfl
theorem blankWidth:WordAudit.Foreign.Weave.width Template.blank=733:=by decide
theorem fixed (T:TensorBlocks.Table) (pc:Nat):entryAt T pc=pc+814:=by
  rw [entryAt,argWidth,blankWidth]
theorem initBytes (T:TensorBlocks.Table) (pc:Nat):(setup T pc).length=814:=by
  rw [setup,List.length_append,WordAudit.Foreign.Weave.span,WordAudit.Foreign.Weave.span,argWidth,blankWidth]
theorem length (T:TensorBlocks.Table) (pc:Nat):(imageAt T pc).length=1093:=by
  rw [imageAt,List.length_append,List.length_append,initBytes,bytes,footer,WordAudit.Foreign.Weave.span];rfl

def tariff (N:Nat):=opening N+720*N*(N.log2+3)+2
theorem charge (x:Sheet F P) (pos:0<(task x).xs.length) (bound:(task x).xs.length≤N):
    opening N+closeBill x≤tariff N:=by
  have shape:=Template.height pos
  have depth₀:FiveScan.levels (task x)≤N.log2+2:=by
    unfold FiveScan.levels
    have t:2*(task x).xs.length<2^(N.log2+2):=by
      have hi:N<2^(N.log2+1):=Nat.lt_log2_self
      rw [Nat.pow_succ]
      omega
    by_contra! a
    have s:=Nat.pow_le_pow_right (show 0<2 by decide)
      (show N.log2+2≤(2*(task x).xs.length).log2 by omega)
    have:=Nat.log2_self_le (show 2*(task x).xs.length≠0 by omega)
    omega
  have w:9*2^(FiveScan.levels (task x))≤36*N:=by
    change 9*2^(Template.level (task x).xs.length)≤36*N
    omega
  have fee:=Nat.le_trans (price 20 (FiveScan.levels (task x)))
    (Nat.mul_le_mul_right 20 (Nat.mul_le_mul w
      (show FiveScan.levels (task x)+1≤N.log2+3 by omega)))
  rw [show 36*N*(N.log2+3)*20=720*N*(N.log2+3) by ring] at fee
  unfold tariff closeBill;omega

theorem native
    (legal:u.Legal) (ok:ReadyClock sc u x) (cuts:x.book.cs.length≤2*grand u)
    (book:Quoted sc u x A H₀ dec m r₀ w₀ K shift (physical u.n) V M L₀ R₀)
    (grid:Grid σ x A.name D₀ (physical u.n) shift)
    (given:Vacant σ x A.name D₀ (physical u.n))
    (zero:index σ 2=0) (headerLo:header t≤D₀)
    (loc:index σ (header t+5)+physical u.n=D₀) (count:index σ 1=physical u.n)
    (text:At pc (imageAt t pc) prog) (pcCap:Small b (pc+1093)) (here:σ.pc.val=pc)
    (lo:Arena.Low σ n) (lit:Address.static (erase prog)≤n)
    (room:Small b (n+tariff (physical u.n))):
    ∃τ j,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) j ∧ j≤tariff (physical u.n) ∧ τ.pc.val=pc+1093 ∧
       BuiltAt sc u x dec (rows shift (physical u.n)) (vector V L₀ R₀) (prices M L₀ R₀)
          A.name D₀ σ τ ∧ Arena.Low τ (n+j):=by
  have weight:=grid.room
  have size:=grid.card.size
  obtain ⟨fit,hi⟩:=roomAt legal ok.1 cuts (D₀:=D₀) (b:=b) (weight.down (by omega))
  have big:34<header t:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have large:34<D₀+11*physical u.n:=by omega
  have axis:=RoundState.countAxes ok.1.state.mounted.st ok.1.state.even
  change (task x).xs.length=2*(grand u+x.book.cs.length) at axis
  have pos:0<(task x).xs.length:=by have:=(WordAudit.sizes legal).1;omega
  have fee:=charge x pos size
  unfold imageAt at text
  obtain ⟨first,jobs⟩:=text.split (initBytes _ _)
  rw [←fixed t pc] at jobs
  obtain ⟨tree,foot⟩:=jobs.split (bytes _ _)
  have locEq:=fixed t pc
  obtain ⟨v,j,e,k,d,a⟩:=bootstrap (C:=C) (I:=I) (H:=H) ok grid given large zero hi pos
    headerLo loc count first (pcCap.down (by omega)) here lo lit (room.down (by omega))
  have high:Small b (entryAt t pc+278):=pcCap.down (by omega)
  have restore:=foot.lines (n:=1) rfl (pcCap.down (by omega))
  obtain ⟨τ,q,m,p,g,w⟩:=popAll (C:=C) (I:=I) (H:=H) (link tree high high) restore
    ok book fit large hi a d (LowNext lit lo e) (by omega) (room.down (by omega))
  exact ⟨τ,_,e.append m,by omega,by omega,w,LowNext lit lo (e.append m)⟩

#print axioms native
#print axioms length
end Preorder
end Full
end SeedStage
end Reseat
end Repair
end WordRAM.FieldCPU
