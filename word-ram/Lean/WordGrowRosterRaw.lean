import WordGrowRosterPack
import WordFieldArena
namespace WordAudit.Foreign.Weave.Roster
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open RollCode (pack)
open WordRAM.FieldCPU (state Start)
open StencilRelink (Buffer)
open Probe (Lines)
open StencilPort (header)
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f pc d a z n x w e m k q t₁ t₂ w₁ w₂ N D:Nat}
  {C:Codec F f} {I:InputROM b f} {H:File b} {u:Input F P} {T:TensorBlocks.Table}
  {Y X:RollCode.Tape F} {G:Ctrl F P} {S:FiveStore.Store F} {prog:List Code}
  {B D₀ N₀ E:List Nat} {t:Slots} {c:Plot}

def shift (X:RollCode.Tape F) (t:Slots):RollCode.Tape F:={X with ix:=t}

theorem drawTape (C:Codec F f) (I:InputROM b f) (H:File b)
    (run:Paint c X.ix t k) (site:Lines b pc (emit c pc) prog)
    (start:Start prog u (pack G X pc) n)
    (ports:Small b (peak c)) (room:Small b (n+k)) (endAt:pc+width c≤n+k):
    ∃j,Run C I prog (state C H (pack G X pc))
        (.step (state C H (pack G (shift X t) (pc+width c)))) j ∧ j≤k ∧
        Start prog u (pack G (shift X t) (pc+width c)) (n+k):=by
  obtain ⟨j,h,le⟩:=run
  have m:Capped X.ix n:=start.moves.2
  have st:=h.compile (C:=C) (I:=I) (H:=H) (σ:=Ordinary.lower b C (pack G X pc)) site ports m
    (room.down (by omega))
  exact ⟨_,st,le,⟨endAt,fun i=>Nat.le_trans (h.boundary m i) (by omega)⟩,
    Nat.le_trans start.prog (by omega),Nat.le_trans start.rows (by omega),Nat.le_trans start.pairs (by omega),
    Nat.le_trans start.columns (by omega)⟩

theorem packedBuffer (old:Buffer T S N w D X) (lo:26<D)
    (hi:D+49*N≤X.ix (header T+1)) {xs:List Nat} (size:xs.length≤N)
    (wr:Packed X.ix Y.ix (D+15*N) (D+48*N) xs) (keep:Y.mem=X.mem):
    Buffer T S N w D Y:=by
  have g:=StencilQuiet.low T
  apply FieldCPU.Arena.preserve old _ keep
  intro i h
  unfold FieldCPU.Arena.pinned at h
  apply wr.frame i <;> first | omega | unfold side;omega

def copyFee (N:Nat):=20*N+46

theorem rebuild (C:Codec F f) (I:InputROM b f) (H:File b)
    (site:Lines b pc (emit repack pc) prog) (start:Start prog u (pack G X pc) n)
    (old:Buffer T S N w D X) (lo:26<D) (hi:D+49*N≤X.ix (header T+1))
    (cap:Small b (n+copyFee N)) (endAt:pc+92≤n)
    (cfg:Setup X.ix (D+15*N) (D+48*N) z B D₀ N₀ E t₁ t₂ w₁ w₂)
    (input:Fetch X.ix (D+15*N) (B++D₀++N₀++E)) (size:(B++D₀++N₀++E).length≤N)
    (ok:z∉B++D₀++N₀++E)
    (newSize:(compose B D₀ N₀ E z t₁ t₂ w₁ w₂).length≤N):
    ∃Y j,Run C I prog (state C H (pack G X pc))
        (.step (state C H (pack G Y (pc+92)))) j ∧ j≤copyFee N ∧
        Start prog u (pack G Y (pc+92)) (n+copyFee N) ∧
        Buffer T S N w D Y ∧ Y.mem=X.mem ∧
        Packed X.ix Y.ix (D+15*N) (D+48*N) (compose B D₀ N₀ E z t₁ t₂ w₁ w₂):=by
  have pos:=old.live.positive
  have narrow:=old.live.narrow
  obtain ⟨t,run,wr⟩:=repackRun cfg input (by omega) (by omega) ok
  have wide:=start.moves.2 (header T+1)
  have bound:=run.le (show 20*(B++D₀++N₀++E).length+46≤copyFee N by unfold copyFee;omega)
  obtain ⟨j,step,le,ready⟩:=drawTape C I H bound site start
    (cap.down (by have:=repackPeak;omega)) cap (by rw [repackWidth]; omega)
  rw [repackWidth] at step ready
  exact ⟨_,j,step,le,ready,packedBuffer old lo hi newSize wr rfl,rfl,wr⟩

#print axioms rebuild
end WordAudit.Foreign.Weave.Roster
