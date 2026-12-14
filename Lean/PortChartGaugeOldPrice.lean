import PortChartGaugeOldShield

/-! The endpoint prices, coefficient signs and height origin of an untouched key agree exactly on the old support, even if the new active cuts have been reordered or reoriented. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ForestLine.Executable.Desk (Response)
open ParityGuard (Closed)
open ParityDefect (single defect)
variable {s z y : Frontline F P} {u₁ u₂ : Books P} {response : Response}

namespace Reopen
open ParityConnectGate (Below Laminar)
open ForestLine.Executable (Roster)
variable {g : ForestLine.Executable.Shelf F}

namespace Gauge
open ForestLine.Executable (Shelf)
open ForestLine.CutShear (triangle shifted)
open ParityProjection (perform turn clears)
open ParityTight (sep_symm)
variable {routes : Nat→List Nat} {origin : Lex P} {x y : Nat}

namespace Heritage
open ForestLine.Executable (Proposal)
open ParityPeelPass (Gate hull Secure Before fix legal same local_change)
open ParityPeelMixed (Away current)
open ParityBR (Graph)
variable {Q : Type} [IntModule Q] [LE Q] [LT Q] {d : Proposal F Q}
  {G : Graph Nat} {A M N : Nat→Nat→F} {rs X Y R C : List Nat}
  {p q : Gate Nat} {ps qs : List (Gate Nat)}

omit [LE P] [DecidableLE P] in
theorem minus {x y u v : Lex P} (p : x=y) (q : u=v) : x-u=y-v := by rw [p,q]

variable (ann : Annotated d G) (cap : Capital A rs d)

include cap in
omit [LT Q] in
theorem oldRow (live : i∈d.beforeRows) (after : i∈d.rows) : d.signed i=d.a i := by
  have was : i∈d.src := List.mem_append_left _ live
  rw [Proposal.signed,Proposal.prices,ParityDecode.signed,ParityPivotDual.col,
    ite_eq_left after,ite_eq_left was,cap.same i (List.mem_append_left _ live)]
  grind

include ann cap in
theorem oldCol (live : i∈d.beforeCols) (after : i∈d.cols) : d.signed i=d.a i := by
  have was : i∉d.src := ann.plan.labels.sep _ live
  have off : i∉d.rows := fun m=>ann.plan.post _ after (List.mem_append_left _ m)
  rw [Proposal.signed,Proposal.prices,ParityDecode.signed,ParityPivotDual.col,
    ite_eq_right off,ite_eq_right was,cap.same i (List.mem_append_right _ live)]

include ann in
theorem basisSame (no : i∉d.X++d.Y) : i∈d.B' ↔ i∈d.B := by
  rw [ann.plan.labels.new.mem_iff,ann.plan.labels.old.mem_iff]
  simp only [Proposal.X,Proposal.Y,List.mem_append] at no ⊢
  grind only

include ann cap in
theorem steady (live : i∈d.beforeRows++d.beforeCols) (no : i∉d.X++d.Y) :
    d.signed i=d.a i := by
  have e := basisSame ann no
  rcases List.mem_append.mp live with a|a
  · apply oldRow cap a
    rcases List.mem_append.mp a with b|b
    · exact List.mem_append_left _ (e.mpr b)
    exact List.mem_append_right _ (List.mem_append_left _
      ((List.mem_append.mp b).resolve_right (fun m=>no
        (List.mem_append_left _ (List.mem_append_right _ m)))))
  apply oldCol ann cap a
  rcases List.mem_append.mp a with b|b
  · have hit := ann.plan.labels.live.mem_iff.mpr (List.mem_append_right _ b)
    have old : i∉d.B := fun m=>ann.plan.labels.sep _ (List.mem_append_left _ b)
      (List.mem_append_left _ (List.mem_append_left _ m))
    exact List.mem_append_left _ ((List.mem_append.mp hit).resolve_left (fun m=>old (e.mp m)))
  exact List.mem_append_right _ (List.mem_append_left _
    ((List.mem_append.mp b).resolve_right (fun m=>no
      (List.mem_append_right _ (List.mem_append_right _ m)))))

variable [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P]
    [Std.LawfulOrderLT P] {h : Harvest F P} (ok : h.Sound sc u s w)

variable (mk : k∈h.board.old)
include ok mk

theorem sign (mi : place h.ledger k i) :
    ForestLine.coeff (rack h.board).B i=ForestLine.coeff h.front.desk.shelf.B i := by
  have e := basisSame ok.annotation (sharedSite ok mk mi).2
  change ForestLine.coeff h.board.B' i=ForestLine.coeff h.board.B i
  rw [ForestLine.coeff,ForestLine.coeff,ParityGrowth.sign,ParityGrowth.sign]
  simp only [e]

theorem stableH (mi : h.ledger.sets k i=true) :
    H (reserve h.board) i=H h.ledger i := by
  have axis := ok.phase.base.escrow.toNetwork.loc.scope k (label ok mk) i mi
  have group := ((decks h).1.append (decks h).2).subset axis
  have e := steady ok.annotation ok.capital group (sharedSite ok mk mi).2
  have z := depthEq ok (sharedSite ok mk mi).1
  rw [h.ledger.present (a:=h.front.desk) axis] at z
  exact minus e z

theorem budPrice :
    (reserve h.board).p (bud (reserve h.board) k) = h.ledger.p (bud h.ledger k) := by
  have ann := ok.annotation
  have pin := pinned ok mk
  have slot := ann.plan.data.old _ (gateIn (d:=h.board) mk)
  rw [pin.1,pin.2] at slot
  rw [sameBud ok mk,bud]
  split
  · exact oldCol ann ok.capital (List.mem_append_right _ (List.mem_append_left _ slot.2))
      (List.mem_append_right _ (List.mem_append_left _ slot.2))
  exact oldRow ok.capital (List.mem_append_right _ (List.mem_append_left _ slot.1))
    (List.mem_append_right _ (List.mem_append_left _ slot.1))

theorem fixedStart : start (reserve h.board) k=start h.ledger k := by
  have e := ancestorEq ok (label ok mk)
  have f : H (reserve h.board) (bud (reserve h.board) k)=H h.ledger (bud h.ledger k) :=
    minus (budPrice ok mk) e
  rw [start,start,e,f]

#print axioms steady
#print axioms sign
#print axioms stableH
#print axioms fixedStart
end Heritage
end Gauge
end Reopen
end Exit
end PortChart

