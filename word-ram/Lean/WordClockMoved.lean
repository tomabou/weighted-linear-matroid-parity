
import WordClockRefresh
import WordClockCursor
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
def free (X:Tape F) (t:TensorBlocks.Table) (N D₀ i:Nat) :=
  D₀+N*9≤i ∧ i<X.ix (StencilPort.header t+1)

structure Space {b:Nat} (X:Tape F) (t:TensorBlocks.Table)
    (N D₀ n p q:Nat) : Prop where
  low:27≤p
  startAt:D₀+N*9≤p
  cap:Small b (q+4)
  apart:p+5≤q
  high:q+2<X.ix (StencilPort.header t+1)
  front:StencilPort.header t≤D₀
  values:∀i,X.ix i≤n

structure Moved (C:Codec F f) (B:Ctrl F P) (X:Tape F) (t:TensorBlocks.Table)
    (N D₀ n base p q:Nat) (σ:State b f) : Prop where
  parked:Parked C B X t N D₀ n σ
  high:∀i,27≤i→Small b i→i≠p→i≠p+2→i≠q+1→i≠q+2→index σ i=X.ix i
  root:index σ 15=base
  zero:index σ 2=0
  up:index σ 8=X.ix (p+3)

theorem Armed.moved (a:Armed C B X t N D₀ n base p q σ)
    (space:Space (b:=b) X t N D₀ n p q) (e:Change σ τ p q)
    (a0:index τ p≤n) (a2:index τ (p+2)≤n) (e1:index τ (q+1)≤n) (e2:index τ (q+2)≤n) :
    Moved C B X t N D₀ n base p q τ:=by
  obtain ⟨h,l,cap,d,lim,head,_⟩:=space
  have keep (i:Nat) (sm:Small b i) (v:i<2 ∨ 9<i)
      (sep:i<p ∨ q+2<i) : index τ i=index σ i:=
    e.stay _ sm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨?_,?_,(keep _ (cap.down (by omega)) (by omega) (by omega)).trans a.root,
    (e.stay _ (cap.down (by omega)) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)).trans a.zero,
    (e.stay _ (cap.down (by omega)) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)).trans a.up⟩
  · refine ⟨?_,e.data.trans a.parked.data,e.out.trans a.parked.out,?_,?_,
      (keep _ (cap.down (by omega)) (by omega) (by omega)).trans a.parked.count⟩
    · intro i sm v pin
      exact (keep _ sm v (by unfold Arena.pinned at pin;omega)).trans
        (a.parked.fixed _ sm v pin)
    · intro i sm v
      by_cases z:i=p
      · subst i;exact a0
      by_cases z₂:i=p+2
      · subst i;exact a2
      by_cases y:i=q+1
      · subst i;exact e1
      by_cases y₂:i=q+2
      · subst i;exact e2
      rw [e.stay _ sm (by omega) (by omega) z z₂ y y₂]
      exact a.parked.low _ sm v
    exact fun i j k=>(keep _ (cap.down (by omega)) (by omega) (by omega)).trans
      (a.parked.saved i j k)
  exact fun i hi sm a' b' c' d'=>(e.stay _ sm (by omega) (by omega) a' b' c' d').trans (a.high i hi sm)

def Landed (X:Tape F) (τ:State b f) (p q line:Nat) (names:Nat→Nat)
    : Option (Nat×Nat)→Prop
  | none => index τ p=0
  | some (i,j) => index τ p=X.ix p ∧ index τ (p+2)=X.ix (names i+1) ∧
      index τ (q+1)=X.ix (names i) ∧ index τ (q+2)=Cycle.loc line j

theorem boundPop {i j:Nat} (win:Cuts.pop xs colorAt J arg cut slot=some (i,j)) :
    j≤cut ∧ i∈xs ∨ cut>xs.length := by
  unfold Cuts.pop at win
  dsimp only at win
  split at win
  next lt=>
    by_cases lim:cut≤xs.length
    · left
      have y:=Nat.lt_of_lt_of_le lt lim
      rw [List.getElem?_eq_getElem y,Option.getD_some] at win
      cases win
      exact ⟨lt,List.getElem_mem _⟩
    right;omega
  contradiction

#print axioms Armed.moved
end Reseat
end Repair
end WordRAM.FieldCPU
