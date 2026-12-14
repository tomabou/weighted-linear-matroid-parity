import PortChartRoundOrdinary
import BoardChronicle
/-! The actual labels of newly idle children at a release decode
injectively into the *direct* slots of the retiring cut. A child
blossom is charged once, irrespective of its internal population. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable
open ParityDefect (defect)
open ParityBridge (Basis)
open PortPivot (normalized)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
open PortController (span)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {xs routes : Nat→List Nat} {h : Harvest F P} {i j : Nat} {storage : Nat→Nat→List Nat}
variable {z : Frontline F P} {b : Books P} {k t d : Nat} {δ : Lex P}
open ParityGuard (Closed)
open ParityGuard ParityBud ParitySenderTrack BoardCalendar
open Station (forgetKey)
variable {l : Log F P} {q : Pocket F P} {r : Nat} {c : Cutout}

open PortController (grand)
namespace Chronicle
variable {f : FiveRoundsLedger.Family} {label : Nat→Nat} {base x y : Nat}

def SlotCode (u : Input F P) (w : Books P) (k x : Nat) :=
  (x<grand u ∧ Gauge.Plain u w k x) ∨ ∃j,Child w j k ∧ x=grand u+j

def decode (u : Input F P) (label : Nat→Nat) (base x : Nat) :=
  if x-base < grand u then x-base else label (x-base-grand u)

theorem SlotCode.name (v : SlotCode u w k x) :
    Names u w label k (decode u label base (base+x)) := by
  rcases v with ⟨lo,p⟩|⟨i,c,rfl⟩
  · simp [decode,lo]; exact .inl p
  simp [decode, show ∀x, ¬grand u+x < grand u from by intro; omega]; exact .inr ⟨_,c,rfl⟩

theorem Placement.injCode (p : Placement u w f label) (v : SlotCode u w k x)
    (r : SlotCode u w k y) (e : decode u label base (base+x)=decode u label base (base+y)) :
    x=y := by
  rcases v with ⟨lo,_⟩|⟨i,c,rfl⟩ <;> rcases r with ⟨hi,_⟩|⟨j,d,rfl⟩
  · simpa [decode,lo,hi] using e
  · simp [decode,lo,show ∀x, ¬grand u+x < grand u from by intro; omega] at e
    have:=p.high _ d.key
    omega
  · simp [decode,hi,show ∀x, ¬grand u+x < grand u from by intro; omega] at e
    have:=p.high _ c.key
    omega
  · simp [decode, show ∀x, ¬grand u+x < grand u from by intro; omega] at e
    rw [p.inj _ c.key _ d.key e]

theorem Placement.charge (p : Placement u w f label) {L : List Nat} (nd : L.Nodup)
    (v : ∀i∈L,∃x,SlotCode u w k x ∧ base+x=i) :
    ∃Y:List Nat,L.length=Y.length ∧ Y.Nodup ∧ ∀y∈Y,Names u w label k y := by
  refine ⟨L.map (decode u label base), (List.length_map _).symm,nd_map nd ?_,?_⟩
  · intro i mi j mj e
    obtain ⟨x,c,rfl⟩:=v _ mi
    obtain ⟨y,d,rfl⟩:=v _ mj
    rw [p.injCode c d e]
  intro y my
  obtain ⟨i,mi,rfl⟩:=List.mem_map.mp my
  obtain ⟨x,c,rfl⟩:=v i mi
  exact c.name

#print axioms SlotCode.name
#print axioms Placement.charge
end Chronicle
open Chronicle (SlotCode)

theorem Station.splitCode (h : Station sc u s w) (mk : k∈w.cs)
    (even : u.m%2=0) (top : Topology w)
    (car : Station.Carriers h k) (mi : i∈h.board.w.panel)
    (on : w.sets k i=true) (nt : i≠RebuildMove.tip h.board.w k) :
    SlotCode u w k (Station.splitKey u w k i) := by
  have a : Docket w := ⟨top,h.escrow.unique,h.escrow.own,h.escrow.due⟩
  rcases car _ mi on nt with flat|⟨j,p⟩
  · rw [flat.keys i rfl]
    have m:=PortLaunch.fullPair even flat.small
    have same (j : Nat) (mj : j∈w.cs) : w.sets j (2*(i/2))=w.sets j i := by
      have both:=h.escrow.real _ mj _ m
      change w.sets j (2*(i/2))=w.sets j (2*(i/2)+1) at both
      have e : i=2*(i/2) ∨ i=2*(i/2)+1 := by omega
      grind only
    exact .inl ⟨flat.small,⟨ParityTight.ends_iff.mpr ⟨_,m,.inl rfl⟩,(same _ mk).trans on⟩,
      fun j c=>(same j c.key).trans (flat.bare _ (a.nd.mem_erase_iff.mpr ⟨c.ne,c.key⟩))⟩
  obtain ⟨ne,mj⟩:=a.nd.mem_erase_iff.mp p.key
  have sub : ParityConnectGate.Below w.sets j k := fun x yes=>
    (p.home _ (Reopen.cabin_iff.mpr (.inl yes))).1
  refine .inr ⟨j,⟨mj,ne,sub,?_⟩,(p.home _ p.owned).2.2⟩
  intro l ml t _
  by_cases eq : l=k
  · exact .inr eq
  apply Or.inl
  apply (a.door mj ml).mp
  rw [show w.sets l (bud w j)=false from p.clear _ (a.nd.mem_erase_iff.mpr ⟨eq,ml⟩),
    t _ (a.both mj).1]
  decide


#print axioms Station.splitCode
end PortChart.Exit
