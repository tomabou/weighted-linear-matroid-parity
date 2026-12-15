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

variable {ret:Nat} {z:Int}
def Node (prog:List Native.Code) (pc:Nat) (o:Native.Code):Prop:=
  prog.getD pc (.ordinary .abort)=o

theorem splitAt (sp:Small b pc) (v:Node prog pc (.branch e .zero ret))
    (read:Reads H.main H.env e z) (dst:(if z≤0 then ret else pc+1)=i):
    ∃k,Run C I prog (state C H (pack ctrl X pc))
      (.step (state C H (pack ctrl X i))) k ∧ k≤load e+5:=by
  obtain ⟨d,r,l⟩:=read
  have t:=Do.branch (C:=C) (I:=I) (H:=H) (σ:=lower b C (pack ctrl X pc)) (target:=ret)
    r Eval.zero
  refine ⟨d+1+4,.one ?_,by omega⟩
  unfold Native.Tick fetch
  change Do C I (lower b C (pack ctrl X pc)) H (prog.getD (idx b pc).val (.ordinary .abort)) _ _
  unfold Node at v
  rw [idx_eq sp,v]
  unfold Native.chosen at t
  by_cases p:z≤0
  · rw [ite_eq_left (by omega)] at dst
    rw [ite_eq_left (by omega)] at t
    subst i;exact t
  rw [ite_eq_right p] at dst
  rw [ite_eq_right (by omega)] at t
  subst i
  unfold next go at t
  simp only [lower,pack,idx_eq sp] at t
  exact t

theorem hop (sp:Small b pc) (v:Node prog pc (.branch .zero .zero ret)):
    ∃k,Run C I prog (state C H (pack ctrl X pc))
      (.step (state C H (pack ctrl X ret))) k ∧ k≤6:=
  splitAt sp v Reads.zero (ite_eq_left (Int.le_refl _))

theorem setSigned {dst:Reg} (sp:Small b pc)
    (v:Node prog pc (.compute false dst e)) (read:Reads H.main H.env e z):
    ∃k,Run C I prog (state C H (pack ctrl X pc))
      (.step (state C (save H dst z) (pack ctrl X (pc+1)))) k ∧ k≤load e+2:=by
  obtain ⟨d,r,l⟩:=read
  have t:=Do.compute (C:=C) (I:=I) (H:=H) (σ:=lower b C (pack ctrl X pc)) (lane:=false)
    (dst:=dst) r r.fits
  refine ⟨d+2,.one ?_,by omega⟩
  unfold Native.Tick fetch
  change Do C I (lower b C (pack ctrl X pc)) H (prog.getD (idx b pc).val (.ordinary .abort)) _ _
  unfold Node at v
  rw [idx_eq sp,v]
  unfold onward next go at t
  simp only [lower,pack,idx_eq sp] at t
  exact t

#print axioms splitAt
#print axioms setSigned
end WordAudit.Sweep
