
import WordClockStation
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

/-- Reserve R27 as the constant root pointer for this clock. -/
def park := [Atom.mov 10 2,.mov 11 3,.mov 12 4,.mov 13 5,.mov 14 6,.mov 16 9,.mov 15 27,.set 2 0]

def pick := [Atom.get 3 15,.mov 9 3,.inc 9,.inc 9,.get 8 9,.inc 9,.get 9 9]

def seek := [Atom.inc 9,.mov 17 9,.inc 9,.mov 18 9,.get 6 9,.inc 9,.get 4 9,.inc 9,.get 5 9]

def code:=block park ;;ₜ block pick ;;ₜ block seek
def enter (X:Tape F):=after (after (after X park) pick) seek

theorem runs (X:Tape F) : Runs code X (enter X) 24 :=
  ((straight X park).seq ((straight _ pick).seq (straight _ seek)))

def high (i:Nat):=i<2 ∨ 27≤i

theorem freeze (X:Tape F) (i:Nat) (h:high i) : (enter X).ix i=X.ix i:=by
  have low := h
  unfold high at low
  simp [enter,park,pick,seek,StencilCode.after,act,setI,ParityMachine.put,
    show i≠2 by omega,show i≠3 by omega,show i≠4 by omega,show i≠5 by omega,
    show i≠6 by omega,show i≠8 by omega,show i≠9 by omega,show i≠10 by omega,
    show i≠11 by omega,show i≠12 by omega,show i≠13 by omega,show i≠14 by omega,
    show i≠15 by omega,show i≠16 by omega,show i≠17 by omega,show i≠18 by omega]

theorem stash (X:Tape F) :
    (enter X).ix 2=0 ∧
    (∀i,2≤i→i<7→(enter X).ix (i+8)=X.ix i) ∧
    (enter X).ix 15=X.ix 27 ∧ (enter X).ix 16=X.ix 9 := by
  refine ⟨rfl,?_,rfl,rfl⟩
  intro i a d
  have:i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6:=by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem peek (Y:Tape F) (atRoot:Y.ix (Y.ix 15)=p+1) (big:27≤p)
    (q₀:Y.ix (p+4)=q) :
    let Z:=StencilCode.after Y pick
    Z.ix 3=p+1 ∧ Z.ix 8=Y.ix (p+3) ∧ Z.ix 9=q := by
  simp [pick,StencilCode.after,act,setI,ParityMachine.put,atRoot,q₀,
    show p+3≠9 by omega,show p+3≠3 by omega,show p+4≠9 by omega,
    show p+4≠8 by omega,show p+4≠3 by omega]

theorem ports (Y:Tape F) (hit:Y.ix 9=q) (lo:27≤q) :
    let Z:=StencilCode.after Y seek
    Z.ix 17=q+1 ∧ Z.ix 18=q+2 ∧ Z.ix 6=Y.ix (q+2) ∧
    Z.ix 4=Y.ix (q+3) ∧ Z.ix 5=Y.ix (q+4) := by
  simp [seek,StencilCode.after,act,setI,ParityMachine.put,hit,Nat.add_assoc,
    show q+2≠9 by omega,show q+2≠17 by omega,show q+2≠18 by omega,
    show q+3≠9 by omega,show q+3≠17 by omega,show q+3≠18 by omega,show q+3≠6 by omega,
    show q+4≠9 by omega,show q+4≠17 by omega,show q+4≠18 by omega,
    show q+4≠6 by omega,show q≠0 by omega]

theorem kept (X:Tape F) (i:Nat) (lo:27≤i) :
    (StencilCode.after X park).ix i=X.ix i ∧
    (StencilCode.after (StencilCode.after X park) pick).ix i=X.ix i:= by
  simp [park,pick,StencilCode.after,act,setI,ParityMachine.put,show i≠2 by omega,show i≠3 by omega,
    show i≠8 by omega,show i≠9 by omega,show i≠10 by omega,show i≠11 by omega,
    show i≠12 by omega,show i≠13 by omega,show i≠14 by omega,show i≠15 by omega,
    show i≠16 by omega]

theorem entry (X:Tape F) (low:27≤base) (root:X.ix 27=base)
    (hit:X.ix base=p+1) (big:27≤p) (q₀:X.ix (p+4)=q) (lo:27≤q) :
    let Z:=enter X
    Z.ix 3=p+1 ∧ Z.ix 8=X.ix (p+3) ∧ Z.ix 17=q+1 ∧ Z.ix 18=q+2 ∧
    Z.ix 6=X.ix (q+2) ∧ Z.ix 4=X.ix (q+3) ∧ Z.ix 5=X.ix (q+4) := by
  let A:=StencilCode.after X park
  have aux:A.ix 15=base:=root
  have active:A.ix (A.ix 15)=p+1:=by rw [aux];exact (kept X base low).1.trans hit
  obtain ⟨i,j,k⟩:=peek A active big ((kept X (p+4) (by omega)).1.trans q₀)
  obtain ⟨a,b,c,d,e⟩:=ports _ k lo
  exact ⟨i,j.trans (kept X _ (by omega)).1,a,b,c.trans (kept X _ (by omega)).2,
    d.trans (kept X _ (by omega)).2,e.trans (kept X _ (by omega)).2⟩

#print axioms entry
#print axioms runs
#print axioms freeze
#print axioms stash
end Reseat
end Repair
end WordRAM.FieldCPU
