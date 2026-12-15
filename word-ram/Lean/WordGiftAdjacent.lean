import WordGiftTrackEnter
import WordGaugeMarkerPass
import WordGaugeDecode
namespace WordRAM.Native.Consult.Track
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k D ret top i j hit miss emptyPc m d u A R w addr base : Nat}
  {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Sheet F P} {name : Nat → Nat} {sc : Scalars P} {T : TensorBlocks.Table}
  {h : Enabled T sc inp s} {role : Role} {o vv : Nat → Int}
  {xs : List Cell} {owner : Cell → Nat} {dec : Coord → Option Nat}
  {M : Nat → Int} {V : Store}





open Low32 Low32.Chrono Low32.Chrono.Tint
open WordWide (lit)
open ParityUnits ParitySenderTrack ParityGrowthFork
variable {A₀ : Desk F P} {N t : Nat} {Y : Mem b} {ρ : Env b} {B₀ : Reg}

open WordBootGate (ownEnv captureAt)
open WordBootAuxCPU (atPC)
open WordBootWeightInit (litAt)
open FieldCPU.Gift.Restore (Keeps)
open StencilPort (header)
variable {I : InputROM b f} {p q : Nat}

open FieldCPU.Gift.Restore (Open Pads raiseDir highRows highWidth visit)
open FieldCPU.Seal (slot kept)
open StencilStartup (directory)
open Pane (Directory)
open Roster (Slots)
open WordOrbit (Contact)
open WordBootAuxCPU (jumpAt)
open WordAudit.Foreign.Weave (OnHeader)
open Arena (Shown)
variable {Q : Slots} {D₀ : Nat→Nat} {K z p₁ : Nat} {G J : File b} {Z : Tape F}

variable {gatePc l exit : Nat}

open WordRAM.Native.Consult.Alias (AliasHeader)

open WordBootWiredImage (Tail)
open FieldCPU.Joined (Exits)
open RollKernel (Recipe)
open FieldCPU.Gift.Restore (visitEq prefixVisit)
variable {front rest back : List Code} {ex : Exits}


open Cross (FrameIn)
open Ingest (dir bit)
open WordBootWeightAbs (compAt)
open WordBootGate (ownEnv)
variable {I₀ J₀ : Nat} {v : A₀.LiveState sc} {r₀ : List Nat}
set_option maxHeartbeats 600000

theorem trace (v : A₀.LiveState sc) (r : Way v.family i r₀ j)
    (base : v.family.prev (A₀.s.g.block i)=none) : A₀.trackAt j=(i,r₀):=by
  have sub : (i::r₀) ⊆ A₀.domain .plus:=by
    intro k hk
    have on : A₀.s.g.role k=.plus:=by
      rcases List.mem_cons.mp hk with rfl|u
      · exact ParitySenderTrack.start r
      exact pointOn r u
    exact List.mem_filter.mpr ⟨v.live on,decide_eq_true on⟩
  have lim:=ParityDefect.subset_bound (steps r) sub
  rw [List.length_cons] at lim
  let k:=(A₀.domain .plus).length+1
  change climbArray A₀.s.g.block v.family.prev k j []=_
  rw [climbed r _ (by unfold k;omega),show k-r₀.length=(k-r₀.length-1)+1 by unfold k;omega,
      climbArray,base,List.append_nil]

theorem peel (r : Way v.family i r₀ j) (t : Nat) :
    trim A₀.s.g.block i i (r₀++[t]) r₀=⟨j,j,[t],[]⟩ ∧
    trim A₀.s.g.block i i r₀ (r₀++[t])=⟨j,j,[],[t]⟩:=by
  induction r with
  | last=>exact ⟨rfl,rfl⟩
  | next _ _ _ ih=>simpa only [List.cons_append,trim,ite_true] using ih

theorem adjacent (v : A₀.LiveState sc)
    (hi : A₀.s.g.role i=.plus) (hj : A₀.s.g.role j=.plus)
    (p : A₀.s.prev (A₀.s.g.block i)=some j) :
    A₀.indexedFork i j=⟨j,j,[i],[]⟩ ∧ A₀.indexedFork j i=⟨j,j,[],[i]⟩:=by
  obtain ⟨a,r⟩:=generated v.family hj
  have o:=trace v r a
  have u:=trace v (ParitySenderTrack.append r hi p) a
  let e (i j : Nat) := trim A₀.s.g.block (A₀.trackAt i).1 (A₀.trackAt j).1
    (A₀.trackAt i).2 (A₀.trackAt j).2
  change e i j=_ ∧ e j i=_
  unfold e;rw [o,u];exact peel r i

def action (s : Frontline F P) (i j : Nat) : Desk.Response :=
  match s.mark (s.desk.s.g.block i) with
  | none => .fuse
  | some t => if t=i then .swing i j else .scrub i j

def decision (s : Frontline F P) (i j : Nat) :=
  if s.desk.s.prev (s.desk.s.g.block i)=some j then action s i j else
  if s.desk.s.prev (s.desk.s.g.block j)=some i then action s j i else .fuse

theorem responds (v : s.line.desk.LiveState sc)
    (meet : s.line.desk.meet=some (i,j))
    (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j) :
    s.line.desk.route s.line.mark (s.line.desk.indexedFork i j)=decision s.line i j:=by
  obtain ⟨_,hi,hj⟩:=(v.found meet).1
  unfold decision
  split
  next h=>
    rw [(adjacent v hi hj h).1]
    simp [Desk.route,Desk.sendBack,Cutout.neck,Cutout.keys,h,action];rfl
  next no=>
    split
    next h=>
      rw [(adjacent v hj hi h).2]
      simp [Desk.route,Desk.sendBack,Cutout.neck,Cutout.keys,h,action];rfl
    next no' =>
      apply ite_eq_right
      intro one
      rcases (v.forkRead meet same).unaryEnds one with ⟨a,e⟩|⟨a,e⟩
      · rw [a] at e;exact no e
      rw [a] at e;exact no' e

#print axioms responds
end WordRAM.Native.Consult.Track
