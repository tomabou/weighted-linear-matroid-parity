import BoardEscorts
import BoardFluxAvailable
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open ForestLine (Touch)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7100
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y : Nat} {L : List Nat}

open Reopen.Gauge.Stack (extend)
open ParityGuard ParitySenderTrack
namespace Escorts
variable {r b t : Nat} {c : Cutout} {z : Frontline F P}


local notation "B" => reserve h.board
variable (a : h.Contact sc u) (busy : h.Busy u)
   (p : Folios sc u h.front h.ledger routes)

theorem available (old:Escorts w routes) (book:Archive u s w routes storage) (mk:k∈w.cs) :
    Boundary.Available u s w k := by
  intro i l d e ne
  exact (old k mk i l d e ne).elim
    (fun m=>.inl (Slice.tracked (book.main.stored _ mk _ m)))
    (fun m=>.inr (Slice.tracked (book.main.stored _ mk _ m)))

include a
theorem inherited (m:k∈h.board.old) (d:Child h.ledger j k) :
    j∈h.board.old := by
  rcases List.mem_append.mp (a.annotation.all.mem_iff.mpr d.key) with keep|new
  · exact keep
  have tip : h.ledger.sets j (tip h.ledger j)=true := (Docket.originalContact a).both d.key |>.1
  exact False.elim ((sharedSiteContact a m (d.below _ tip)).2 (a.newTip new))

include busy p
theorem restarted (old:Escorts h.ledger routes) :
    Escorts (B) (nextRoutes h routes) := by
  let R (_ : Tray F) (k : Nat) := ∀i l, Child (B) i k→Child (B) l k→i≠l→
    (B).stalk i∈nextRoutes h routes k ∨ (B).stalk l∈nextRoutes h routes k
  have rule : Rule sc u (B) (selector h) (rack h.board) R := by
    intro g k ls reach v mk _ i l d e ne
    rcases List.mem_append.mp (List.mem_reverse.mp mk) with kept|new
    · have kc:=labelContact a kept
      have e₁:=(childrenContact a kc).mp d
      have e₂:=(childrenContact a kc).mp e
      have m : (B).stalk i=h.ledger.stalk i := sameBudContact a (inherited a kept e₁)
      have n : (B).stalk l=h.ledger.stalk l := sameBudContact a (inherited a kept e₂)
      rw [m,n,oldRoutesContact a routes kept]
      exact old _ kc _ _ e₁ e₂ ne
    obtain ⟨r,choice,_,_⟩:=touchesContact a busy new reach
    have any {i} (q:Child (B) i k) (off:(B).stalk i≠r) :
        (B).stalk i∈nextRoutes h routes k := by
      have y:=Reopen.inside v q.key mk q.ne q.below (cabin_iff.mpr (.inr rfl))
      refine (generatedContact a routes reach choice _).mpr
        ⟨v.scope _ mk _ y,y,Ne.symm (separate v mk q.key),off,?_⟩
      intro l sub yes
      exact False.elim (Bool.false_ne_true ((childFree v q l sub).symm.trans yes))
    by_cases equal:(B).stalk i=r
    · right
      apply any e
      intro other
      have same : Slice.Mark (B) l ((B).stalk i) := by rw [equal,←other];exact Slice.outer
      exact ne (Slice.oneMark (a.restart busy p).present.base d.key e.key Slice.outer same)
    exact .inl (any d equal)
  exact fun k m=>certify a.vault (R:=R) (fun _ x=>x) rule k m

end Escorts


#print axioms Escorts.restarted
end PortChart.Exit
