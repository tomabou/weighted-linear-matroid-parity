import WordClockMounted
import WordClockTransientNative
import WordFieldDeckShape
import WordFieldCapHold
import WordAuditLive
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

theorem ClockLow (shown:Arena.Shown C B t N D₀ X σ n):
    Arena.Low σ n ∧ Capped (index σ) n:=by
  have low:Arena.Low σ n:=by
    intro i
    have sm:Small b i.val:=i.isLt
    have a:=shown.low _ sm
    unfold index at a
    rw [show idx b i.val=i from Fin.ext (idx_eq sm)] at a
    exact a
  exact ⟨low,fun i=>low (idx _ i)⟩

theorem shown_stable {src:Nat}
    (shown:Arena.Shown C B t N D₀ X σ n) (path:Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) q)
    (lit:Address.static (erase prog)≤n) (k:Keep σ τ src N)
    (hi:31<header t) (pos:0<N) (lo:header t≤D₀)
    (sep:D₀+N*9≤src) (endAt:src+2*N≤X.ix (header t+1)):
    Arena.Shown C B t N D₀ X τ (n+q):=by
  have low:Arena.Low τ (n+q):=Arena.bound (ClockLow shown).1 lit path
  refine ⟨?_,k.data.trans shown.data,k.out.trans shown.out,fun i _=>low (idx _ i)⟩
  intro i bound fix
  have f:=shown.keep _ bound fix
  unfold Arena.pinned at fix
  exact (k.kept _ bound (by unfold safe;omega) (by omega)).trans f

theorem storeAt (L:Lines b pc
      (emit (Agenda.Shelf.Transient.take (header t)) pc) prog)
    (pos:σ.pc.val=pc) (h:40<header t) (e:D₀=header t+8+3*N)
    (endAt:D₀+105*N≤X.ix (header t+1))
    (base:X.ix (header t+5)+N=D₀) (num:X.ix 1=N)
    (lit:Address.static (erase prog)≤n)
    (room:Small b (n+Agenda.Shelf.Transient.cost N)) (large:Small b (D₀+105*N))
    (tag:Large.receipt sc u x σ dec rows V M)
    (held:Large.Held t N X σ B C) (shown:Arena.Shown C B t N D₀ X σ n)
    (head:OnHeader σ X D₀ N) (atlas:Atlas σ D₀ N G)
    (deck:Given σ H D₀ N x.line name):
    ∃τ q,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) q ∧ q≤Agenda.Shelf.Transient.cost N ∧
      τ.pc.val=pc+WordAudit.Foreign.Weave.width (Agenda.Shelf.Transient.take (header t)) ∧
      Large.receipt sc u x τ dec rows V M ∧ Large.Held t N X τ B C ∧
      Arena.Shown C B t N D₀ X τ (n+q) ∧ OnHeader τ X D₀ N ∧ Atlas τ D₀ N G ∧
      Given τ H D₀ N x.line name ∧ Vault τ D₀ N G ∧ Keep σ τ (vault D₀ N) N:=by
  have yes:=atlas.okay
  have narrow:=atlas.small
  have pe:0<N:=by omega
  have st:index σ (header t+5)+N=D₀:=by
    rw [shown.keep _ (large.down (by omega)) (by unfold Arena.pinned;omega),base]
  have sz:index σ 1=N:=(shown.keep _ (large.down (by omega)) (.inl (by decide))).trans num
  obtain ⟨τ,q,path,pay,atq,k,v,a⟩:=Agenda.Shelf.Transient.capture (C:=C) (I:=I) (H:=H) L pos
    (by omega) st sz (large.down (by omega)) large (ClockLow shown).2 room atlas
  have preserve (i:Nat) (l:D₀+11*N≤i) (r:i<D₀+16*N):index τ i=index σ i:=
    k.kept _ (large.down (by omega)) (by unfold safe;omega) (by unfold vault;omega)
  refine ⟨τ,q,path,pay,atq,tag.keep (large.down (by omega)) ?_,⟨?_,k.data.trans held.data,k.out.trans held.out⟩,
    shown_stable shown path lit k (by omega) pe (by omega) (by unfold vault;omega) (by unfold vault;omega),
    fun i l r=>(preserve _ l r).trans (head _ l r),a,⟨deck.low,deck.extent,deck.bound,?_,?_⟩,v,k⟩
  · intro i si l r
    exact k.kept _ si (by unfold safe;omega) (by unfold vault;omega)
  · intro i si f
    have v:=held.keep _ si f
    unfold startAt rootAt at f
    exact (k.kept _ si (by unfold safe;omega) (by unfold vault;omega)).trans v
  · intro i m
    have:=deck.bound _ m
    rw [preserve (Pane.address D₀ N (name i)+1) (by unfold Pane.address;omega) (by unfold Pane.address;omega),
      preserve (Pane.address D₀ N (name i)+2) (by unfold Pane.address;omega) (by unfold Pane.address;omega)]
    exact deck.ready _ m
  intro i m f
  rw [preserve (Pane.address D₀ N i+2) (by unfold Pane.address;omega) (by unfold Pane.address;omega)]
  exact deck.absent i m f

#print axioms storeAt
end Reseat
end Repair
end WordRAM.FieldCPU
