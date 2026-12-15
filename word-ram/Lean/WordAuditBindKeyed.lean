import WordAuditBindWired
import WordFieldCapDock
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


open WordAudit.Clock.Bind (Pre Closed closeBill)
open Native.Low32 (Deck.Given Deck.Result)
variable {α β γ δ₀:State b f}


local notation "nd₁" => physical (Input.n u)
local notation "head₀" => header t
local notation "charge₁" => tariff nd₁+WordAudit.Clock.Bind.closeBill nd₁

open Native.Low32.Salary.Roster.Journal.Meter

theorem wiredKey
    (legal:u.Legal) (ok:ReadyClock sc u x) (cuts:x.book.cs.length≤2*grand u)
    (book:Quoted sc u x A H₀ dec m r₀ w₀ K shift nd₁ V M L₀ R₀)
    (grid:Grid σ x A.name D₀ nd₁ shift)
    (given:Vacant σ x A.name D₀ nd₁)
    (zero:index σ 2=0) (headerLo:head₀+5≤D₀)
    (loc:index σ (head₀+5)+nd₁=D₀) (count:index σ 1=nd₁)
    (text:At pc (imageAt t pc) prog) (pcCap:Small b (pc+1093)) (here:σ.pc.val=pc)
    (lo:Arena.Low σ n) (lit:Address.static (erase prog)≤n)
    (room:Small b (n+(charge₁)))
    (L:Lines b (pc+1093) (WordAudit.Foreign.Weave.emit (WordAudit.Clock.Bind.finish head₀) (pc+1093)) prog)
    (L₂:Lines b (backPc t pc) (Low32.Deck.Back.code (backPc t pc)) prog)
    (g:Native.Low32.Deck.Given α H₁ D₀ nd₁ x.line A.name) (original:Native.Low32.Deck.Result α β D₀ nd₁ shift x.line A.name)
    (key:Large.receipt sc u x σ dec (rows shift nd₁) (vector V L₀ R₀) (prices M L₀ R₀))
    (fr:Pre head₀ D₀ nd₁ α β δ₀ σ):
    ∃τ υ j, Run C I prog ⟨σ,H⟩ (.step ⟨υ,H⟩) j ∧ j≤charge₁ ∧
      υ.pc.val=backPc t pc+12 ∧
      Continued sc u x dec (rows shift nd₁) (vector V L₀ R₀) (prices M L₀ R₀) A.name D₀ υ ∧
      Large.receipt sc u x υ dec (rows shift nd₁) (vector V L₀ R₀) (prices M L₀ R₀) ∧
      Pre head₀ D₀ nd₁ α β δ₀ τ ∧ Closed τ υ δ₀ α D₀ nd₁ ∧ Arena.Low υ (n+j):=by
  have front:40<head₀:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have cap:=g.extent
  obtain ⟨τ,j,path,fee,finish,built,after⟩:=native (C:=C) (I:=I) (H:=H) legal ok cuts book
    grid given zero (by omega) loc count text pcCap here lo lit (room.down (by omega))
  have past:=fr.move built.keep built.data built.out front headerLo cap
  have here₁:index τ (head₀+5)+nd₁=D₀:=by
    rw [built.keep _ (cap.down (by omega)) (by unfold preserveAt stays startAt;omega)]
    exact loc
  have here₂:index τ 1=nd₁:=by
    rw [built.keep _ (cap.down (by omega)) (by unfold preserveAt stays startAt;omega)]
    exact count
  obtain ⟨υ,k,back,cost,done,closed⟩:=WordAudit.Clock.Bind.endAt (C:=C) (I:=I) (H:=H) L L₂ finish (capped after)
    (room.down (by unfold WordAudit.Clock.Bind.closeBill;omega)) (cap.down (by omega)) past.held front here₁ here₂ g original past.last
  obtain ⟨fit,_⟩:=roomAt legal ok.1 cuts (D₀:=D₀) (b:=b) (grid.room.down (by omega))
  refine ⟨τ,υ,_,path.append back,Nat.add_le_add fee cost,done,continueAt ok built closed
    (by omega) fit.cap,key.keep (cap.down (by omega)) ?_,past,closed,LowNext lit lo (path.append back)⟩
  intro i si l u
  exact (closed.keep _ si (by unfold Low32.Deck.away;omega)
    (by unfold WordAudit.Clock.Bind.low;omega) (by omega)).trans
      (built.keep _ si (by unfold preserveAt stays startAt;omega))

#print axioms wiredKey
end Preorder
end Full
end SeedStage
end Reseat
end Repair
end WordRAM.FieldCPU
