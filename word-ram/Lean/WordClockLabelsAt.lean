import WordClockLabelsRun
import WordClockReadout
import WordAuditLive
namespace WordRAM.FieldCPU.Repair.Reseat.LabelMap
open Ordinary Native Probe WordAudit.Foreign.Weave ParityCode
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {b f pc p q stop start line d h c m g i k j n z :Nat}
    {C:Codec F f} {I:InputROM b f} {prog pre: List Code} {σ τ υ:State b f} {H:File b}
    {s t y:Slots}

open StencilPort (header)
open RollCode (Tape pack)
open WordAudit.Clock.Cycle (loc)
variable {P:Type} {B:Ctrl F P} {X:Tape F} {u:Input F P} {N D r:Nat} {T:TensorBlocks.Table}
  {xs:List Nat} {names labels heads color:Nat→Nat} {weights:Ix b→Word b}

def loadPc (pc:Nat):=pc+width save
def finishPc (pc:Nat):=loadPc pc+25
def nextPc (pc:Nat):=finishPc pc + width restore
def code (pc:Nat):List Code:=
  emit save pc ++ (Strip.code (loadPc pc) (finishPc pc) ++ emit restore (finishPc pc))

theorem layout (place:At pc (code pc) prog) (room:Small b (nextPc pc)):
    Layout b pc (loadPc pc) (finishPc pc) prog:=by
  have l:=place.split (WordAudit.Foreign.Weave.span save pc)
  have h:=l.2.split (n:=25) rfl
  have m:Small b (loadPc pc+25):=room.down (Nat.le_add_right _ _)
  exact ⟨l.1.lines (WordAudit.Foreign.Weave.span ..) (m.down (Nat.le_add_right _ _)),rfl,h.1.lines rfl m,
    h.2.lines (WordAudit.Foreign.Weave.span ..) room⟩

theorem issue (a:Setup σ p n q d start line xs names labels heads color)
    (place:At pc (code pc) prog) (pos:σ.pc.val=pc)
    (shown:Arena.Shown C B T N D X σ z) (live:OnHeader σ X D N)
    (bound:Start prog u (pack B X pc) z)
    (room:Small b (z+fee n xs.length)) (size:nextPc pc≤z)
    (high:q+n≤X.ix (header T+1))
    (apart:D+16*N≤line) (lower:header T≤D):
    ∃τ k J,Run C (env C u weights) prog ⟨σ,H⟩ (.step ⟨τ,H⟩) k ∧
      k≤fee n xs.length ∧ τ.pc.val=nextPc pc ∧
      Preserved σ τ q n line xs.length ∧
      WordAudit.Clock.Cycle.Array τ line xs color J names ∧ WordClockJump.Good xs color J ∧
      Arena.Shown C B T N D X τ (z+k) ∧ OnHeader τ X D N ∧
      Start prog u (pack B X (nextPc pc)) (z+k):=by
  have low:Arena.Low σ z:=by
    intro i
    have sm:Small b i.val:=i.isLt
    have m:=shown.low _ sm
    unfold index at m
    rw [show idx b i.val=i from Fin.ext (idx_eq sm)] at m
    exact m
  obtain ⟨τ,k,J,w,lim,pos',pr,arr,g,b⟩:=run (I:=env C u weights) (C:=C) (H:=H) a
    (layout place (room.down (Nat.le_trans size (Nat.le_add_right _ _)))) pos low bound.prog room
  have floor:22<header T:=by unfold header RollRowRoute.fence;omega
  have v:=a.room;unfold loc at v
  refine ⟨τ,k,J,w,lim,pos',pr,arr,g,⟨?_,pr.data.trans shown.data,pr.out.trans shown.out,
    fun i _=>b (idx _ i)⟩,?_,?_⟩
  · intro i sm pin
    unfold Arena.pinned at pin
    exact (pr.regs i sm (by unfold keep;omega) (by unfold loc;omega) (by omega)).trans
      (shown.keep i sm pin)
  · intro i lo hi
    exact (pr.regs i (a.cap.down (by omega)) (by unfold keep;omega)
      (.inl (by omega)) (.inl (by omega))).trans (live i lo hi)
  have bigger {v:Nat} (h:v≤z):v≤z+k:=Nat.le_trans h (Nat.le_add_right _ _)
  exact ⟨⟨bigger size,fun i=>bigger (bound.moves.2 i)⟩,bigger bound.prog,bigger bound.rows,
    bigger bound.pairs,bigger bound.columns⟩

#print axioms issue
end WordRAM.FieldCPU.Repair.Reseat.LabelMap

