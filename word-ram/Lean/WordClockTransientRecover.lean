import WordClockTransientInstall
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



open WordAudit.Foreign.Weave (OnHeader Capped emit)
open WordAudit.Clock.Agenda.Shelf (Atlas)
open WordAudit.Clock.Agenda.Shelf.Transient (Vault safe vault Keep)
open Native.Low32.Deck (Given)
open FieldCPU.Trie (rootAt startAt)
variable {G:Nat}


local notation "NN" => physical u.n
local notation "hh₀" => header a.tab
local notation "baseIx" => Agenda.Shelf.cells D₀ NN
local notation "stash₀" => Agenda.Shelf.Transient.put hh₀
local notation "due₀" => Agenda.Shelf.Transient.cost NN

theorem restoreAt (L:Lines b pc (emit stash₀ pc) prog)
    (pos:σ.pc.val=pc) (hi:40<hh₀) (layout:D₀=hh₀+8+3*NN)
    (src:index old (hh₀+5)+NN=D₀) (high:D₀+105*NN≤index old (hh₀+1))
    (head:hh₀+5<base) (tailBound:base+2*len≤D₀+103*NN)
    (room:Small b (n+due₀)) (large:Small b (D₀+105*NN))
    (endPC:pc+WordAudit.Foreign.Weave.width stash₀≤n)
    (vaulted:Vault old D₀ NN G)
    (run:ClockHome a C u prog S B base len D₀ n old σ)
    (chosen:Selected sc x σ δ):
    ∃τ q Y,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) q ∧ q≤due₀ ∧
      τ.pc.val=pc+WordAudit.Foreign.Weave.width stash₀ ∧
      Buffer a.tab S NN (width u.n) D₀ Y ∧ Start prog u (pack B Y τ.pc.val) (n+q) ∧
      lower b C (pack B Y τ.pc.val)=τ ∧ Atlas τ D₀ NN G ∧ Selected sc x τ δ ∧
      Keep σ τ baseIx NN ∧
      (∀i,31<i→Small b i→(i<base ∨ base+2*len≤i)→(i<D₀+42*NN ∨ D₀+44*NN≤i)→index τ i=index old i):=by
  obtain ⟨X,buf,init,_,shown,direct⟩:=run
  have posN:0<NN:=by obtain ⟨_,a,_⟩:=vaulted.saved;have:=a.okay;have:=a.small;omega
  have st:index σ (hh₀+5)+NN=D₀:=by rw [direct _ (by omega) (large.down (by omega)) (.inl head),src]
  have sz:index σ 1=NN:=(shown.keep _ (large.down (by omega)) (.inl (by decide))).trans buf.live.factors.dim
  have h:D₀+105*NN≤X.ix (hh₀+1):=by
    have k:=direct (hh₀+1) (by omega) (large.down (by omega)) (.inl (by omega))
    rw [shown.keep _ (large.down (by omega)) (by unfold Arena.pinned;omega)] at k
    rw [k];exact high
  have saved:Vault σ D₀ NN G:=vaulted.keep (fun i l r=>direct i (by omega) (large.down (by omega)) (by omega))
  obtain ⟨τ,q,track,pay,here,k,atlas⟩:=Agenda.Shelf.Transient.recover (C:=C) (I:=I) (H:=H) L pos
    (by omega) st sz (large.down (by omega)) large (ClockLow shown).2 room saved
  have view:=shown_stable shown track init.prog k (by omega) posN (by omega)
    (by unfold Agenda.Shelf.cells;omega) (by unfold Agenda.Shelf.cells;omega)
  have more:=increase init (Nat.le_add_right n q)
  have ready:Start prog u (pack B X τ.pc.val) (n+q):=
    ⟨⟨by change τ.pc.val≤n+q;omega,more.moves.2⟩,more.prog,more.rows,more.pairs,more.columns⟩
  obtain ⟨same,startAt,buf'⟩:=Arena.unpack view rfl ready buf
  refine ⟨τ,q,_,track,pay,here,buf',startAt,same,atlas,?_,k,?_⟩
  · unfold Selected
    rw [k.kept 31 (large.down (by omega)) (by unfold safe;decide) (by unfold Agenda.Shelf.cells;omega),
        k.kept 30 (large.down (by omega)) (by unfold safe;decide) (by unfold Agenda.Shelf.cells;omega)]
    exact chosen
  intro i a' sm b' z
  exact (k.kept _ sm (.inr (by omega)) (by unfold Agenda.Shelf.cells;omega)).trans (direct _ a' sm b')

#print axioms restoreAt
end Reseat
end Repair
end WordRAM.FieldCPU
