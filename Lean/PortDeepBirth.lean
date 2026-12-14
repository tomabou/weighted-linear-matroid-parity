import PortDeepSprout
namespace PortDeep
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Desk Frontline Book)
open PortArm (owner slot Directory)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open PortChart.Exit (Books velocity)
open PortScanArena (mark Arena)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortScrub (Start atStep atRun roles tags)
open PortClockShift (code)
open PortDeadlineMerge (key)
open PortLaunch.Records (ptr)
open ParityGuard (Role)
open ParityPrice (Lex)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E J K L M N R S T U V W X Y Z : Nat}
  {f : Frontline F P} {w : Books P} {s : Book P} {δ : Lex P}
  {a : Desk F P} {tag : Nat→Option Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}
open PortChart.Exit (Network Ports reverseRole)
open PortChart.Exit.Reopen (H)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (mirror)
open PortGauge.Trim.Yard.Files.Repair (Mirror role)
open PortRefresh.Raw (decode decodeCode changeRaw)
open PortClockShift (changeOne)
open PortGauge.Trim.Yard.Files.Repair (Registry Root readCmd readRun readFee)
open PortGauge.Trim.Yard.Files.Repair (Ready)
open PortGauge.Trim.Yard.Files (priceAt)
open FiveStore (Store)
variable {b : Desk F P} {labels : Nat→Option Nat} {rr : PortRoster.Roster}
  {book : Books P} {num past : Nat→Nat} {st : Store F}
open PortEpoch.Later (Live Toll)
open PortChart.Exit.SignedSweep (Pulse Flags)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {e₁ : Store F} {X₁ : PortPrefix.Book F P} {g₁ : Live t sc u X₁ x}
open PortSwing (read plusRun Point)
open PortRefresh (Freshened emit emitRun)
open PortShadow (prefresh prefreshRun route routeRun plant plantRun)
variable {ys : List Nat}
open PortChart.Exit (posted area oldPrice vacantPrice newMetrics)
open ForestLine.Executable (Shelf Cutout)
open PortRefresh (Prices)
open PortShadow (Signed)
variable {c : Cutout}

theorem bookLevels (w : Books P) (a : Desk F P) (c : Cutout) (k i : Nat) :
    H (w.folder a c (2*k) (2*k+1)) i=
    ParityProgressWitness.height w.sets w.cs (posted w a c (2*k) (2*k+1)) w.q i := by
  unfold Books.folder
  split
  · rfl
  exact (newMetrics (q:=w.q) (p:=posted w a c (2*k) (2*k+1)) (S:=w.sets)
    (show Desk.spare w.cs∉w.cs from fun m=>Nat.lt_irrefl _ (Desk.spareGt m))
    (area a c (2*k)) i i).2

theorem bookDelta (w : Books P) (a : Desk F P) (c : Cutout) (k : Nat)
    (scope : ∀l∈w.cs,∀i,w.sets l i=true→i∈a.shelf.axes)
    (fresh : a.shelf.Fresh (a.tag c (2*k) (2*k+1))) (i : Nat) :
    H (w.folder a c (2*k) (2*k+1)) i =
      if i=2*k ∨ i=2*k+1 then (w.folder a c (2*k) (2*k+1)).p i else H w i := by
  rw [bookLevels]
  by_cases e : i=2*k ∨ i=2*k+1
  · have free : i∉a.shelf.axes:=by rcases e with rfl|rfl; exact fresh.1;exact fresh.2.1
    rw [ite_eq_left e,vacantPrice scope free]
    unfold Books.folder;split <;> rfl
  rw [ite_eq_right e]
  unfold H ParityProgressWitness.height posted PortChart.Exit.install
  rw [ite_eq_right (show i≠(a.tag c (2*k) (2*k+1)).tip from fun eq=>e (.inl eq)),
      ite_eq_right (show i≠(a.tag c (2*k) (2*k+1)).bud from fun eq=>e (.inr eq))]

theorem Sprouted.post (h : Sprouted x y (ptr (queueBase t u) (a.s.mouth c)) u.n R k)
    (old : Exact u.n R x a w) (sign : Signed u.n R x a w)
    (scope : ∀l∈w.cs,∀i,w.sets l i=true→i∈a.shelf.axes)
    (price : Prices t u x a) (gate : a.s.mouth c∈a.shelf.axes)
    (fresh : a.shelf.Fresh (a.tag c (2*k) (2*k+1)))
    (bound : ∀i∈a.shelf.axes,i<physical u.n) (small : 2*k+1<physical u.n)
    (room : extent t u+physical u.n≤R) :
    Signed u.n R y (a.clip c (2*k) (2*k+1)) (w.folder a c (2*k) (2*k+1)) ∧
    Exact u.n R y (a.clip c (2*k) (2*k+1)) (w.folder a c (2*k) (2*k+1)) := by
  obtain ⟨z,e,g⟩:=h.phases
  have sz:=PortShadow.SignedAt.clip sign price fresh gate e
  have lt:=over (n:=u.n) (by unfold physical at small;omega) R
  have sg : Signed u.n R y (a.clip c (2*k) (2*k+1)) (w.folder a c (2*k) (2*k+1)) := by
    intro i mi
    have lim : i<physical u.n:=by
      rcases PortRole.entered mi with eq|eq|live
      · omega
      · omega
      exact bound i live
    rw [←sz _ mi]
    unfold key
    rw [g.vals _ (by unfold ptr base PortShadow.base;omega),
        g.vals _ (by unfold ptr base PortShadow.base;omega)]
  have pt:=bound _ gate
  have := PortScanArena.order t u
  have val : key z (ptr (queueBase t u) (a.s.mouth c))=key x (ptr (queueBase t u) (a.s.mouth c)) := by
    unfold key
    rw [e.vals _ (by unfold ptr PortShadow.base;omega),
      e.vals _ (by unfold ptr PortShadow.base;omega)]
  refine ⟨sg,?_⟩
  intro i mi
  rw [bookDelta w a c k scope fresh i]
  rcases PortRole.entered mi with eq|eq|live
  · subst i
    rw [ite_eq_left (Or.inl rfl),←sz _ mi,g.tip,val,e.tip]
  · subst i
    rw [ite_eq_left (Or.inr rfl),←sz _ mi,
      show ptr (base (vault u.n R) (physical u.n)) (2*k+1)=
        ptr (base (vault u.n R) (physical u.n)) (2*k)+2 by unfold ptr;omega,
      show ptr (PortShadow.base u.n R) (2*k+1)=ptr (PortShadow.base u.n R) (2*k)+2 by unfold ptr;omega,
      g.bud,val,e.bud]
  have free : i≠2*k ∧ i≠2*k+1:=Shelf.freed fresh live
  rw [ite_eq_right (by omega),←old _ live]
  unfold key
  rw [h.val _ (by unfold ptr PortShadow.base base;omega) (by unfold ptr;omega),
    h.val _ (by unfold ptr PortShadow.base base;omega) (by unfold ptr;omega)]
#print axioms bookLevels
#print axioms bookDelta
#print axioms Sprouted.post

end PortDeep
