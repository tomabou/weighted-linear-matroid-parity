import WordGaugeHeader
import WordClockAtlas
import WordFieldDimension

namespace WordAudit.Schur
open Lean.Grind WordRAM Ordinary Native ParityCode ForestLine.Executable
open RollCode (Tape pack)
open Probe (index)
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false

variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f n n' D N g pc:Nat} {C:Codec F f} {σ:State b f} {X U:Tape F}
  {u:Input F P} {s:Frontline F P} {name:Nat→Nat} {v:Ctrl F P}

/-- The three actual ordinary memory regions needed immediately after
signed release commit: old geometry, refreshed atlas, and dimension seal. -/
theorem lateGeometry
    (a:Pane.Directory b n D N U s name)
    (vault:FieldCPU.Seal.kept D N u U)
    (atlas:WordAudit.Clock.Agenda.Shelf.Atlas σ D N g)
    (axes:∀i∈s.desk.shelf.axes,i<N ∧ name i<N)
    (len:s.desk.shelf.axes.length≤N)
    (nn:2≤N) (more:n≤n') (cap:Small b n') (width:Small b (D+64*N))
    (seen:∀i,Small b i→(D+11*N≤i∧i<D+16*N ∨ D+63*N≤i∧i<D+64*N)→index σ i=U.ix i)
    (kept:∀i,Small b i→D+11*N≤i→i<D+64*N→(i<D+60*N∨D+62*N≤i)→X.ix i=index σ i)
    (fits:∀i,X.ix i≤n') :
    Pane.Directory b n' D N X s name ∧ FieldCPU.Seal.kept D N u X ∧
      WordAudit.Clock.Agenda.Shelf.Atlas (lower b C (pack v X pc)) D N g := by
  have dir (i:Nat) (l:D+11*N≤i) (h:i<D+16*N):X.ix i=U.ix i :=
    (kept i (width.down (by omega)) l (by omega) (.inl (by omega))).trans
      (seen i (width.down (by omega)) (.inl ⟨l,h⟩))
  have dims (i:Nat) (l:D+63*N≤i) (h:i<D+64*N):X.ix i=U.ix i :=
    (kept i (width.down (by omega)) (by omega) h (.inr (by omega))).trans
      (seen i (width.down (by omega)) (.inr ⟨l,h⟩))
  refine ⟨⟨a.lo,a.hi.trans more,cap,?_,?_,?_,?_⟩,?_,?_⟩
  · intro i mi
    have hi: name i<N := (axes i mi).2
    have H:=a.hdr i mi
    have each (j:Nat) (hj:j≤2): X.ix (Pane.address D N (name i)+j)=U.ix (Pane.address D N (name i)+j) := by
      apply dir <;> unfold Pane.address <;> omega
    exact ⟨H.base,H.endAt.trans more,H.cap,(each 0 (by decide)).trans H.block,
      by rw [each 1 (by decide)]; exact H.row,(each 2 (by decide)).trans H.label,H.limit.trans more⟩
  · intro i lt absent
    rw [dir _ (by unfold Pane.address;omega) (by unfold Pane.address;omega)]
    exact a.absent i lt absent
  · intro i mi
    have z: i<N := (axes i mi).1
    rw [dir _ (by unfold Pane.key;omega) (by unfold Pane.key;omega)]
    exact a.ptr i mi
  · intro j i entry
    have j0: j<s.desk.shelf.axes.length := (List.getElem?_eq_some_iff.mp entry).choose
    rw [dir _ (by unfold Pane.order;omega) (by unfold Pane.order;omega)]
    exact a.list j i entry
  · obtain ⟨a,b⟩:=vault
    exact ⟨(dims _ (by unfold FieldCPU.Seal.slot;omega) (by unfold FieldCPU.Seal.slot;omega)).trans a,
      (dims _ (by unfold FieldCPU.Seal.slot;omega) (by unfold FieldCPU.Seal.slot;omega)).trans b⟩
  apply atlas.keep
  intro h lo hi
  have upper := WordAudit.Clock.Agenda.Shelf.layout (D₀:=D) atlas.okay atlas.small
  unfold WordAudit.Clock.Agenda.Shelf.rbuf WordAudit.Clock.Agenda.Shelf.lbuf WordAudit.Clock.Agenda.Shelf.mark at upper
  unfold WordAudit.Clock.Agenda.Shelf.cells at lo
  have high : h<D+48*N := by omega
  have si : Small b h := width.down (by omega)
  change (idx b (X.ix (idx b h).val)).val=index σ h
  rw [idx_eq si,idx_eq (cap.down (fits h))]
  exact kept h si (by omega) (by omega) (.inl (by omega))

#print axioms lateGeometry
end WordAudit.Schur
