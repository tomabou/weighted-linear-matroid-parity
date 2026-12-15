import WordClockCrew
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

def patrol (a:Recipe .rect (2*k) (4*k+1)) (C:Codec F f) (u:Input F P) (prog:List Code)
    (S:FiveStore.Store F) (B:Ctrl F P) (sc:Scalars P) (x:Sheet F P)
    (dec:Coord→Option Nat) (N:Nat) (V:Store) (M:Nat→Int)
    (name:Nat→Nat) (base len D₀ pc fuel:Nat) (old:State b f) (H₀:File b)
    (tree:Bank x) (s:Machine b f) :=
  ∃X n,Crew a C u prog S B sc x dec N V M name base len D₀ pc fuel old H₀ tree s.cpu s.file X n

theorem increase (a:Start prog u (pack B X pc) n) (up:n≤n'):Start prog u (pack B X pc) n' :=
  ⟨⟨Nat.le_trans a.moves.1 up,fun j=>Nat.le_trans (a.moves.2 j) up⟩,Nat.le_trans a.prog up,
    Nat.le_trans a.rows up,Nat.le_trans a.pairs up,Nat.le_trans a.columns up⟩

theorem Crew.refresh (r:Crew a C u prog S B sc x dec N V M name base len D₀ pc fuel old H₀ tree σ H X n)
    (good:Good (earlier (task x)) (FiveScanFast.series (task x)) tree)
    (hit:headKey tree=some (i,j))
    (pick:item (pair sc x) tree=some ((i,j),s₀))
    (h:Folder sc u x dec N V M name base len n σ (owner (pair sc x) tree base) i j s₀)
    (buf:Buffer a.tab S (physical u.n) (width u.n) D₀ Y)
    (high:base+2*len≤Y.ix (header a.tab+1))
    (original:∀i,27≤i→Small b i→Y.ix i=index σ i)
    (init:Start prog u (pack B Y pc) (ceiling a u n))
    (turn:Moved C B Y a.tab (physical u.n) D₀ (ceiling a u n+24) base
      (owner (pair sc x) tree base) (owner (pair sc x) tree base+len) τ)
    (land:Landed Y τ (owner (pair sc x) tree base) (owner (pair sc x) tree base+len)
      h.line h.names (Cuts.pop h.xs h.colorAt h.J h.arg h.cut h.slot))
    (touched:Touched τ υ base (words tree)) (clean:Scratch.Clean H H₁) (pin:Pins τ υ tree base):
    Crew a C u prog S B sc x dec N V M name base len D₀ pc fuel old H₀ (advanceTree tree) υ H₁ Y
      (ceiling a u n+24):=by
  have shift:=turn.shift original
  have:=r.span.size;have:=r.span.lo
  have up:n≤ceiling a u n+24:=by unfold ceiling;omega
  have valid:=increase init (Nat.le_add_right _ 24)
  refine ⟨r.span.later sc,r.low,high,r.front,
    turn.parked.touched (r.span.cap.down (by omega)) touched r.low (by omega) buf (valid.moves.2 _),
    valid,buf,r.clean.trans clean,(r.kept.move r.span (picked sc tree base) shift).pin r.span pin,r.latch,
    (touched.keep 15 (r.span.cap.down (by omega)) (by omega) (by omega)).trans turn.root,
    ?_,r.room,?_⟩
  · rw [reserveNext a u n good hit];exact r.funds
  intro p l d z leaf
  exact Archive.roll (fun {_ _ _ _} w=>r.stock w) r.span rfl pick h up shift original land pin leaf

theorem Crew.paid (r:Crew a C u prog S B sc x dec N V M name base len D₀ pc fuel old H₀ tree σ H X n)
    (good:Good (earlier (task x)) (FiveScanFast.series (task x)) tree)
    (hit:headKey tree=some (i,j))
    (pick:item (pair sc x) tree=some ((i,j),s₀))
    (h:Folder sc u x dec N V M name base len n σ (owner (pair sc x) tree base) i j s₀)
    (buf:Buffer a.tab S (physical u.n) (width u.n) D₀ Y)
    (fm:Frame a.tab (physical u.n) D₀ (visible X σ) Y)
    (original:∀i,27≤i→Y.ix i=(visible X σ).ix i)
    (init:Start prog u (pack B Y pc) (ceiling a u n)) :
    ∃ pg:Page sc u x dec N V M base tree σ Y a.tab (physical u.n) D₀ (ceiling a u n),
      Reloads pg C B H R w K stop (patrol a C u prog S B sc x dec N V M name base len D₀ pc fuel old H₀) := by
  have orig (i:Nat) (l:27≤i) (cap:Small b i) : Y.ix i=index σ i:=
    (original i l).trans (viewIx _ _ _ l cap)
  have:=r.span.lo
  have reg: index σ 27=base:=(r.kept _ (by decide) (r.span.cap.down (by omega)) (.inl this)).trans r.latch
  refine ⟨h.page r.span pick orig reg r.low (r.upper fm) r.front init.moves.2,?_⟩
  intro τ move land υ L edited _ _ _ clean kept
  exact ⟨Y,_,r.refresh good hit pick h buf (r.upper fm) orig init move land edited clean kept⟩

#print axioms Crew.paid
end Reseat
end Repair
end WordRAM.FieldCPU

