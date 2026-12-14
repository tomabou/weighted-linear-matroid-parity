import PortLaneStencilFrame

/-! Read the matrix cell for the actual currently loaded lane. Neither
the raw endpoint labels nor the matrix orientation are passed in from
a formal witness as executable advice. -/
namespace PortLaneRawContact
open Lean.Grind PortChart ParityCode ParityMachine
open PortLaneRAMRead (tape)
open StencilIndexState StencilIndexLive StencilRankLayout
open StencilPort (header)
open TensorBlocks (Table)
open FiveStore (Store)
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

def program (tab : Table) (lane : Nat) :=
  (block PortLaneRead.load ;;ₚ PortLaneTag.program lane) ;;ₚ PortLaneRAMRead.orient tab

def llabel (x : Ctrl F P) := x.index (x.index (x.index 83+2)+1)
def rlabel (x : Ctrl F P) := x.index (x.index (x.index 83+3)+1)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P} {s : Store F} {N w D : Nat} {tab : Table}

theorem run {lane : Nat} {direct row : Bool}
    (idx : Indexed tab N w D (tape x)) (live : Live tab s N w (tape x))
    (head : 100≤header tab) (cache : 100≤x.index (header tab+6))
    (room : N≤64*w*w) (slot : 100≤lane) (chosen : x.index lane=x.index 83) (p : 100≤x.index 83)
    (l : 100≤x.index (x.index 83+2)) (r : 100≤x.index (x.index 83+3))
    (hi : llabel x<N) (hj : rlabel x<N)
    (mode : x.index (x.index 83+5)=PortLaneTag.word direct row) :
    ∃ y, Runs sc u (program tab lane) x y (StencilRawRead.cost tab w+34) ∧
      y.field 1=(if row then FiveStore.eval s (llabel x) (rlabel x)
        else FiveStore.eval s (rlabel x) (llabel x)) ∧
      (∀ i≥100, y.index i=x.index i) ∧ (∀ i≥3, y.field i=x.field i) ∧
      y.index 60=x.index 60 ∧ y.index 87=x.index 87 ∧ y.index 83=x.index 83 ∧
      (∀ i, i<7 ∨ i=9 → y.index i=x.index i) ∧
      y.value=x.value ∧ y.result=x.result ∧ Live tab s N w (tape y) ∧ Indexed tab N w D (tape y) := by
  obtain ⟨a,read,records⟩ := PortLaneRead.run (sc:=sc) (u:=u) p l r
  have aPtr : a.index lane=x.index 83 := (records.frame _ (by simp; omega)).trans chosen
  have aTag : a.index (a.index lane+5)=PortLaneTag.word direct row := by
    rw [aPtr,records.frame _ (by simp; omega)]
    exact mode
  obtain ⟨b,decode,_,side,frame,bv,bf,br⟩ := PortLaneTag.run (sc:=sc) (u:=u) direct row slot
    (aPtr.symm ▸ p) aTag
  have outside : PortLaneStencilFrame.Outside (tape x) (tape b) := by
    refine ⟨?_,bf.trans records.field⟩
    intro i h
    change b.index i=x.index i
    exact (frame i (by simp; omega)).trans (records.frame i (by simp; omega))
  have active := (PortLaneStencilFrame.kept outside head live).live live
  have layout := PortLaneStencilFrame.indexed outside head live idx cache
  have bL : b.index 22=llabel x := (frame _ (by decide)).trans records.senderLabel
  have bR : b.index 23=rlabel x := (frame _ (by decide)).trans records.receiverLabel
  obtain ⟨y,query,c,keep,fy,yv,yr,endL,endI⟩ :=
    PortLaneRAMRead.query (sc:=sc) (u:=u) row side layout active room (bL.symm ▸ hi) (bR.symm ▸ hj)
  refine ⟨y,?_,?_,?_,?_,?_,?_,?_,?_,yv.trans (bv.trans records.values),
    yr.trans (br.trans records.result),endL,endI⟩
  · unfold program
    exact ((read.seq decode).seq query).mono (by omega)
  · cases row <;> simpa [PortLaneProbe.row,PortLaneProbe.col,tape,bL,bR] using c
  · intro i h
    exact (keep i (by omega) (.inr (.inr (by omega)))).trans (outside.ix i (.inr (.inr h)))
  · intro i h
    exact (fy i h).trans (congrFun (bf.trans records.field) i)
  · exact (keep 60 (by decide) (.inr (.inr (by decide)))).trans
      ((frame _ (by decide)).trans (records.frame 60 (by decide)))
  · exact (keep 87 (by decide) (.inr (.inr (by decide)))).trans
      ((frame _ (by decide)).trans (records.frame 87 (by decide)))
  · exact (keep 83 (by decide) (.inr (.inr (by decide)))).trans
      ((frame _ (by decide)).trans (records.frame 83 (by decide)))

  · intro i lo
    exact (keep i (by omega) (lo.imp id Or.inl)).trans
      ((frame i (by simp;omega)).trans (records.frame i (by simp;omega)))

#print axioms run
end PortLaneRawContact
