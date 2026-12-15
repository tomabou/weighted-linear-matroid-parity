import PortChartPageSaved

/-! Exact transfer of a real hole in a maximally padded local page.
The hypothesis is an old page, not a post-exchange witness. The returned
page still contains all interior dummy endpoints, allowing later removal
of unused own pairs without revisiting any matrix or price operation. -/
namespace PortChart.Exit.Page
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ParityShieldRound ParityShieldCarry ForestLine.Executable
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
open ParityBRUnique (holes)
open ParityBR (Unique)
open ParityLayout ParityBridge PortPivot
variable {V₀ V₁ X Y : List Nat} {z v : Nat}

open ParityBR (Match)
open ForestLine (mate)

theorem paddedTransfer (start : h.Restart sc u routes) (mk : k∈h.board.new)
    (mv : v∈ends (graph u))
    (old : Slice.HasPage u h.front h.ledger k (if v∈h.walk then mate v else v)) :
    let s := h.restarted u routes
    let w := reserve h.board
    ∃ P₀ : List Nat, v∈P₀ ∧ Slice u s w k P₀ ∧
      (∀j∈s.desk.shelf.D++s.desk.shelf.E,w.sets k j=true→j∈P₀) ∧
      ∃m,Match (w.wires s.desk) (holes P₀ v) m := by
  let a := start.contact
  have key := a.annotation.all.subset (List.mem_append_right _ mk)
  have next : k∈(reserve h.board).cs := a.annotation.rosterOrder.mem_iff.mpr key
  have cab : Cabinet h.front h.ledger := ⟨a.cards.shape,a.cards.secure⟩
  change Slice.HasPage u h.front h.ledger k (hole h v) at old
  obtain ⟨L,mz,sl,un,all⟩ := Slice.padded a.phase.base cab key old
  obtain ⟨V₀,V₁,perm,b⟩ := prior a mk (pulled a mv) mz sl un all
  obtain ⟨X,Y,m,d⟩ := produce a b
  have holeOut : v∉X++Y := fun mem=>((transferPoint a mv sl mv key mz perm m).mp mem).1 rfl
  have was : v∈L := by
    have iff := (mateFacts a.phase.even mv).2.2 L (groundClosed a.phase.base key sl)
    unfold hole at mz
    split at mz <;> grind only
  have inside : ∀i∈v::(X++Y),(reserve h.board).sets k i=true := by
    intro i mi
    rcases List.mem_cons.mp mi with rfl|mi
    · exact (linesContact a key mv).trans (sl.inner _ was)
    exact d.on i mi
  have filled : ∀j∈(rack h.board).D++(rack h.board).E,(reserve h.board).sets k j=true→
      j∈v::(X++Y) := fun _ w z=>List.mem_cons_of_mem _ (d.loaded _ w z)
  refine ⟨v::(X++Y),List.mem_cons_self,⟨?_,?_,inside,?_,saved a.vault next inside filled⟩,?_,?_⟩
  · refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨holeOut,d.regular.nd⟩⟩
    exact fun e=>Bool.false_ne_true ((exclusive a.vault next).1.symm.trans (inside _ e))
  · exact fun _ mi=>start.present.base.escrow.loc.scope k next _ (inside _ mi)
  · intro e me
    have noL : e.1≠(reserve h.board).stalk k := fun eq=>
      Slice.noMark start.present.base next (bothEnds me).1 (Slice.marks.mpr (.inl eq))
    have noR : e.2≠(reserve h.board).stalk k := fun eq=>
      Slice.noMark start.present.base next (bothEnds me).2 (Slice.marks.mpr (.inl eq))
    rw [List.mem_cons,List.mem_cons (a:=e.2) (b:=(reserve h.board).stalk k),
      or_iff_right noL,or_iff_right noR]
    exact afterLine a mv sl key mz perm m me
  · change ∀j∈(post h routes).D++(post h routes).E,_
    rw [start.tour.spareD,start.tour.spareE]
    exact filled
  obtain ⟨f,p⟩:=d.matching start mk
  refine ⟨f,?_⟩
  have eq : holes (v::(X++Y)) v = fun i=>i∈X++Y := by
    funext i
    simp only [holes,List.mem_cons]
    grind only
  rw [eq]
  exact p

theorem transfer (start : h.Restart sc u routes) (mk : k∈h.board.new)
    (mv : v∈ends (graph u)) (_inn : h.ledger.sets k v=true)
    (old : Slice.HasPage u h.front h.ledger k (if v∈h.walk then mate v else v)) :
    ∃L : List Nat,v∈L ∧ Slice u (h.restarted u routes) (reserve h.board) k L ∧
      ∃m,Match ((reserve h.board).wires (h.restarted u routes).desk) (holes L v) m := by
  obtain ⟨T,p,q,_,r⟩:=paddedTransfer start mk mv old
  exact ⟨T,p,q,r⟩

#print axioms paddedTransfer
#print axioms transfer
end PortChart.Exit.Page
