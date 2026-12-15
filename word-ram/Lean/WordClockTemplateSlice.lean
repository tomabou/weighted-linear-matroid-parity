import WordClockPreorder
import WordClockTemplateBack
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

def parity (a:Nat):=decide (a%2=0)

def shape (x:Sheet F P) (xs:List Nat):List (Lane x):=
    xs.flatMap fun i=>[sourceLane x i true,sourceLane x i false]

theorem shape_eq (x:Sheet F P):FiveScanFast.starts (task x)=shape x (task x).xs:=by
  unfold FiveScanFast.starts shape
  dsimp only
  congr 1
  funext i
  unfold sourceLane
  cases h:(task x).g.pos i <;> simp [h]

theorem shape_at (y:List Nat) (j:Nat) (s:Lane x) (h:(shape x y)[j]?=some s):
    ∃i,y[j/2]?=some i ∧ s=sourceLane x i (parity j):=by
  induction y generalizing j with
  | nil=>simp [shape] at h
  | cons a y ih=>
    change (sourceLane x a true :: sourceLane x a false :: shape x y)[j]?=some s at h
    cases j with
    | zero=>exact ⟨a,rfl,(Option.some.inj h).symm⟩
    | succ j=>
      cases j with
      | zero=>exact ⟨a,rfl,(Option.some.inj h).symm⟩
      | succ j=>
        obtain ⟨i,m,w⟩:=ih j h
        rw [show (j+1+1)/2=j/2+1 by omega,List.getElem?_cons_succ,
          show parity (j+1+1)=parity j by unfold parity;rw [show (j+1+1)%2=j%2 by omega]]
        exact ⟨i,m,w⟩

def Slice (x:Sheet F P) (ys:List (Lane x)) (z:Nat):Prop:=
    ∀j s,ys[j]?=some s → ∃i,(task x).xs[(z+j)/2]?=some i ∧ s=sourceLane x i (parity (z+j))

theorem origin (x:Sheet F P):Slice x (FiveScanFast.starts (task x)) 0:=by
  rw [shape_eq];intro j s h;rw [Nat.zero_add];exact shape_at _ _ _ h

theorem Slice.take (h:Slice x jobs₀ z) (i:Nat):Slice x (jobs₀.take i) z:=by
  intro j s v
  rw [List.getElem?_take] at v
  split at v
  · exact h _ _ v
  contradiction

theorem Slice.drop (h:Slice x jobs₀ z) (i:Nat):Slice x (jobs₀.drop i) (z+i):=by
  intro j s v
  rw [List.getElem?_drop] at v
  rw [Nat.add_assoc]
  exact h _ _ v

theorem rightEq (p d:Nat):Template.rightAt p d=p+4+span d:=by
  have:=Nat.two_pow_pos d
  unfold Template.rightAt span;omega

theorem linkEq (p d:Nat):Template.firstAt p d=first d (p+4+span d) p:=by
  unfold Template.firstAt Template.link
  rw [rightEq]
  cases d<;>simp [first]

theorem middle (k d:Nat) (h:k≤2^(d+1)):
    k/2≤2^d ∧ k-k/2≤2^d ∧ Template.debit d k ≤ (span (d+1)+1)*20:=by
  have pos:=Nat.two_pow_pos d
  have le:d<2^d:=Nat.lt_two_pow_self
  rw [Nat.pow_succ] at h
  unfold Template.debit span
  rw [Nat.pow_succ]
  omega

#print axioms shape_eq
#print axioms origin
#print axioms middle
end Preorder
end Full
end SeedStage
end Reseat
end Repair
end WordRAM.FieldCPU
