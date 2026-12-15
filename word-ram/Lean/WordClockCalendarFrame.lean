import WordClockTransientCommit
import WordGaugeHeader
import WordFieldDimension
namespace WordAudit.Clock.Bind
open WordRAM WordRAM.Native WordRAM.FieldCPU WordRAM.Ordinary
open Lean.Grind ParityCode ForestLine.Executable PortChart.Exit PortChart.Exit.RoundState.Rotor
open RollCode (Tape pack)
open Repair.Reseat (sameAxis)
open StencilPort (header)
open Pane (address key)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6200
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {X Y:Tape F} {s:Frontline F P} {u:Input F P} {D N n m i b f w p q:Nat}
  {C:Codec F f} {name:Nat→Nat} {tab:TensorBlocks.Table}
  {S:FiveStore.Store F} {B:Ctrl F P} {σ:State b f}

theorem dry (eq:Ordinary.lower b C (pack B Y q)=σ) (p:Nat):
    σ.out=(Ordinary.lower b C (pack B X p)).out:=by
  rw [←eq];rfl

theorem roomAfter (same:sameAxis X Y D N) (shape:D=header tab+8+3*N)
    (buf:StencilRelink.Buffer tab S N w D Y) (scale:Seal.kept D N u X):
    Y.ix (header tab+1)=X.ix (header tab+1) ∧
    Y.ix 1=N ∧ Y.ix (header tab+5)+N=D ∧ Y.ix (header tab)=N ∧ Seal.kept D N u Y:=by
  refine ⟨same _ (by omega),buf.live.factors.dim,buf.ptr.symm,buf.live.dim,?_,?_⟩
  · exact (same _ (by unfold Seal.slot;omega)).trans scale.1
  exact (same _ (by unfold Seal.slot;omega)).trans scale.2

theorem dirAfter (same:sameAxis X Y D N) (d:Pane.Directory b n D N X s name)
    (logical:∀i∈s.desk.shelf.axes,i<N) (alloc:∀i∈s.desk.shelf.axes,name i<N)
    (sz:s.desk.shelf.axes.length≤N) (inc:n≤m) (cap:Small b m):
    Pane.Directory b m D N Y s name:=by
  refine ⟨d.lo,d.hi.trans inc,cap,?_,?_,?_,?_⟩
  · intro i mi
    have h:=d.hdr _ mi
    have t:=alloc i mi
    exact ⟨h.base,h.endAt.trans inc,h.cap,(same _ (by unfold address;omega)).trans h.block,
      by rw [same (address D N (name i)+1) (by unfold address;omega)];exact h.row,
      (same _ (by unfold address;omega)).trans h.label,h.limit.trans inc⟩
  · intro j lt a
    exact (same _ (by unfold address;omega)).trans (d.absent _ lt a)
  · intro i mi
    have:=logical i mi
    exact (same _ (by unfold Pane.key;omega)).trans (d.ptr _ mi)
  intro j i e
  obtain ⟨lt,_⟩:=List.getElem?_eq_some_iff.mp e
  exact (same _ (by unfold Pane.order;omega)).trans (d.list _ _ e)

#print axioms dry
#print axioms roomAfter
#print axioms dirAfter
end WordAudit.Clock.Bind
