import WordAuditSweepTrie
namespace WordAudit.Sweep
open Lean.Grind ParityCode ParityMachine ParityRectRun
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open Chrono.Tint (Reads load)
open RollCode (Tape pack setI)
open Probe (index Lines)
open WordRAM.FieldCPU (state)
open WordRAM.FieldCPU.DonorScan.Deck (Site)
open Flat.Trie (Tree Fixed convert route costAt)
open WordAudit.Schur (patch)
open WordBootCursor (write write_read)
open WordBootGate (save)
set_option maxHeartbeats 1200000
set_option maxRecDepth 7100
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f N D B n pc r i j k:Nat} {X Y:Tape F} {ctrl:Ctrl F P} {H J:File b} {e:Expr}
  {C:Codec F f} {I:InputROM b f} {prog:List Native.Code}
  {σ τ:State b f}

def extract (e:Expr) (r pc:Nat):List Native.Code:=
  [.compute false .old e]++route (pc+1)++[.ordinary (.mov (.reg r) (.reg 24))]

theorem ingest (site:Site prog b pc (extract e r pc)) (q:Table b B N X)
    (c:Const H.env) (dim:atReg H.env .terms N)
    (ev:Reads H.main H.env e i) (lt:i<N) (rr:r≤24):
    ∃Y k,Run C I prog (state C H (pack ctrl X pc))
       (.step (state C Y (pack ctrl (setI (setI X 24 i) r i) (pc+19)))) k ∧
       k≤load e+3+costAt N ∧ Kept H Y:=by
  have room:Small b (pc+19):=site.cap
  have step:Lines b (pc+1) (route (pc+1)) prog:=⟨site.left.right.cap,site.left.right.line⟩
  let L:=save H .old i
  have pc₁:Small b pc:=room.down (by omega)
  have pc₂:Small b (pc+1):=room.down (by omega)
  obtain ⟨d,v,p⟩:=ev
  have a:Native.Tick C I prog (state C H (pack ctrl X pc))
      (.step (state C L (pack ctrl X (pc+1)))) (d+2):=by
    unfold Native.Tick fetch
    change Do C I (lower b C (pack ctrl X pc)) H
      (prog.getD (idx b pc).val (.ordinary .abort)) _ _
    rw [idx_eq pc₁]
    have hd:prog.getD pc (.ordinary .abort)=.compute false .old e:=site.line 0 (show 0<19 by decide)
    rw [hd]
    have z:=Do.compute (lane:=false) (H:=H) (σ:=lower b C (pack ctrl X pc)) (C:=C)
      (I:=I) (dst:=.old) v v.fits
    unfold onward next go at z
    simp only [lower,pack,idx_eq pc₁] at z
    exact z
  have ml:atReg L.env .old i:=one_bound (show Small b i from v.fits)
  obtain ⟨τ,Y,j,run,l,pc',out,pf,_⟩:=convert (C:=C) (I:=I) (S:=L)
    step (idx_eq pc₂) (q.tree (pc:=pc+1) (ctrl:=ctrl) (C:=C)) ⟨c.one,c.neg,c.space⟩ q.wide ml dim lt q.ptr
  have small:Small b i:=v.fits
  have s:Small b 24:=c.space.down (by decide)
  have eτ:=rebound s small pc' pf out
  rw [eτ] at run out
  have last:=WordBootScanInit.movAt (C:=C) (I:=I) (H:=Y)
    (σ:=lower b C (pack ctrl (setI X 24 i) (pc+18))) (r:=r) (a:=24)
    (room.down (show pc+18≤pc+19 by omega)) (site.line 18 (show 18<19 by decide)) out
  rw [patch (s.down rr) (pc+18) i] at last
  refine ⟨Y,_,.more a (run.append (.one last)),by omega,pf.main,pf.aux,?_⟩
  intro z ne m n
  rw [pf.signed z n m]
  simp only [L,save,WordRAM.bind,ite_eq_right ne]

#print axioms ingest
end WordAudit.Sweep
