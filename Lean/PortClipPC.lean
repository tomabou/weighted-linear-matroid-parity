import PortClipBook
import PortClipJump
import PortNativePC
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A real fixed site in the host, including the measured return.
A source consumes no fictitious rank edit and is paired with its scan.
A normal collision appends *one* edit and earns exactly the actual
transcript difference, not a new scheduled search or a free reset. -/
namespace PortClip
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRoster (Layout Encoded Roster Shows)
open PortRoster.Stem (encode mark)
open PortRosterFuse (Staged clip)
open PortClipVacant (Pair Zero)
open ForestLine (Touch)
open PortPivot (Bid)
open PortBill (physical lines)
open PortFreshPairs (demand)
open PortFreshBank (Loaded Session Meter)
open PortRawPath (Resident)
open PortWalkPath (Prepared)
open PortLedger (Record)
open TensorBlocks (Table)
open ForestLine.Executable (Frontline Desk Shelf Clip Cutout)
open BoardCalendar (Log History)
open FiveStore (Store eval)
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n : Nat} {R C xs ys : List Nat} {r : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {z₀ z₁ : Record} {q b : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E : List Nat} {f g : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels}

open PortScanArena (Guard)
open RollKernel (Recipe)
open FiveBound (width)
open PortRankLedger (Added)
variable {l p : Nat}


open PortPrefix (size spent)
open PortPrefix (diff)
open PortTracked (front back body)
open PortNativePC (install beginAt segment)
open PortDispatchSteps (total)
open PortController (step)
variable {reject ret done c deg : Nat} {left right gap tail : Program} {price : Cmd}

def codeAt (a : Recipe .rect (2*l) (4*l+1)) (price : Cmd)
    (left : Program) (done : Nat) (right : Program) :=
  install a price left (program a) done right

variable (a : Recipe .rect (2*l) (4*l+1)) (price : Cmd)
    (reject ret done : Nat) (left right gap tail : Program)
    (h : Collision a.tab u d S v s x r q k ys z₀ z₁ sc A rs E f i j)
    (renew : Renew u v z₀ z₁) (hn : 0<u.n) (pc : x.pc=beginAt a price left)
include h renew hn pc

theorem sourcePC (empty : (site q f i j k).stem=none) :
    ∃ y m, Segment (PortController.step
      (body a price reject ret (codeAt a price left done right) gap tail) sc u) x y m ∧
      m≤400*physical u.n ∧ y.pc=done ∧ Linked u v z₁ ∧
      After a.tab u d S v s x y r q k ys z₁ sc A rs E f i j := by
  obtain ⟨y,g,out⟩ := source a h empty
  obtain ⟨m,e,cap⟩ := segment a price reject ret done left right gap tail g pc
  exact ⟨_,m,e,Nat.le_trans cap (PortClipCharge.linear hn),rfl,
    renew.source h.valid h.actual h.same,out.returned done⟩

theorem normalPC (stem : (site q f i j k).stem=some p)
    (gate : x.index 25=(site q f i j k).gate)
    (bits : mask a.tab u (site q f i j k).inside x)
    (hc : PortClipCharge.minimum a≤c) (deg : Nat) :
    let op := action s q f i j k p
    ∃ s₂ b, let w := append v op b
      FiveStoreBudget.tick (width u.n) s op=some (s₂,b) ∧
      Linked u w z₁ ∧ size v<size w ∧
      PortNative.Step a ret (front a price reject (codeAt a price left done right))
        (back a price reject ret (codeAt a price left done right) gap tail)
        sc u c deg v w (diff (spent u.n w) (spent u.n v)) x
        (fun y=>y.pc=done ∧ After a.tab u d S w s₂ x y r q k ys z₁ sc A rs E f i j) := by
  intro op
  obtain ⟨y,s₂,b,g,tick,_,out⟩ := normal a h stem gate bits
  obtain ⟨m,e,cap⟩ := segment a price reject ret done left right gap tail g pc
  have one : FiveStoreBudget.credit op=1 := rfl
  have next := renew.issue h.valid h.actual h.same one b
  have saved := next.certified out.prepared.resident.old
  have grow := grows v op b
  have discount : PortClipCharge.minimum a≤total a c := by unfold total;omega
  have pay := PortClipCharge.normalPay (v:=v) (j:=b)
    a hn discount deg one (Or.inl rfl)
  exact ⟨s₂,b,tick,next,grow.2,
    .embedded saved grow.1 e (Nat.le_trans cap pay) ⟨rfl,out.returned done⟩⟩

#print axioms sourcePC
#print axioms normalPC
end PortClip
