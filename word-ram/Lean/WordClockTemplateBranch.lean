import WordClockTemplateLeaf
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

variable {dst:Nat} {ω:State b f}
theorem minimum (d:Nat):5≤span d:=by have:=Nat.two_pow_pos d;unfold span;omega

theorem afterNode
    (h:Front σ x source D₀ N shift base len p z)
    (lo:D₀+39*N≤base) (cap:base+2*len≤D₀+53*N)
    (hp:base≤p ∧ p+span (d+1)≤base+len)
    (e:Template.Written σ τ p (p+len) parent dst d j):
    Front τ x source D₀ N shift base len (p+4) z ∧
    Template.Block (index τ) (p+4+len) p (first d (p+4+span d) p) d (j/2):=by
  have et:=e.left
  rw [show p+len+4=p+4+len by omega,linkEq] at et
  refine ⟨h.move e.cell (e.row.trans (by omega)) ?_,et⟩
  intro i sm k high
  have:=h.board.low
  have:=minimum d
  rw [span_add] at hp
  apply e.keep _ sm k
  unfold Template.away;rw [rightEq]
  unfold boundary at high;omega

theorem afterLeft (cap:Small b (base+2*len))
    (lo:33≤base) (hp:base≤p ∧ p+span (d+1)≤base+len)
    (e:Template.Written σ τ p (p+len) parent dst d j)
    (a:Saved τ υ (p+4) len (span d)):
    Template.Block (index υ) (p+4+span d+len) p p d (j-j/2):=by
  have y:=e.right
  rw [rightEq,show p+len+4+span d=p+4+span d+len by omega] at y
  rw [span_add] at hp
  have:=minimum d
  obtain ⟨a₁,a₂,a₃,a₄⟩:=y
  constructor <;>rw [a.keep _ (cap.down (by omega)) (by unfold leftOut;omega) (by omega) (by omega)] <;>
    assumption

theorem closed (cap:Small b (base+2*len)) (lo:33<base)
    (hp:base≤p ∧ p+span (d+1)≤base+len)
    (e:Template.Written σ τ p (p+len) parent dst d j)
    (a:Saved τ υ (p+4) len (span d))
    (b':Saved υ ω (p+4+span d) len (span d)):
    Saved σ ω p len (span (d+1)) ∧
      Heap.Node ω p (p+4) (p+4+span d) parent ∧ index ω p=dst:=by
  have u:=a.compose b'
  have left:=minimum d
  have y:=e.node;rw [rightEq] at y
  rw [span_add] at hp ⊢
  have keep (i:Nat) (l:p≤i) (m:i≤p+3):index ω i=index τ i:=
    u.keep _ (cap.down (by omega)) (by unfold leftOut;omega) (by omega) (by omega)
  refine ⟨⟨?_,u.data.trans e.data,u.out.trans e.out⟩,
    ⟨by omega,by omega,by omega,cap.down (by omega),(keep _ (by omega) (by omega)).trans y.two,
      (keep _ (by omega) (by omega)).trans y.three,(keep _ (by omega) (by omega)).trans y.four⟩,
    (keep _ (by omega) (by omega)).trans y.one⟩
  intro i si off L R
  rw [u.keep _ si off (by omega) (by omega)]
  unfold leftOut at off
  apply e.keep _ si (by unfold shielded;omega)
  unfold Template.away;rw [rightEq];omega

theorem childKeep (cap:Small b (base+2*len)) (lo:33<base)
    (hp:base≤p ∧ p+span (d+1)≤base+len)
    (b':Saved υ ω (p+4+span d) len (span d)):
    Heap.Agrees υ ω (p+4) (span d) ∧
    (∀i,Small b i → (p+4≤i ∧ i<p+4+span d ∨ p+4+len≤i ∧ i<p+4+len+span d ∨
      base+2*len≤i) → index ω i=index υ i):=by
  rw [span_add] at hp
  constructor
  · intro i a c
    exact b'.keep _ (cap.down (by omega)) (by unfold leftOut;omega) (by omega) (by omega)
  intro i sm t
  exact b'.keep _ sm (by unfold leftOut;omega) (by omega) (by omega)

#print axioms closed
#print axioms afterNode
end Preorder
end Full
end SeedStage
end Reseat
end Repair
end WordRAM.FieldCPU
