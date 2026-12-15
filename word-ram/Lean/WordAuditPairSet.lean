import WordAuditPairRead
import WordAuditPairExport
namespace WordAudit.Schur
open Lean.Grind ParityCode ParityMachine ParityRectRun
open WordRAM WordRAM.Ordinary WordRAM.Native WordRAM.Native.Low32 WordRAM.FieldCPU
open WordRAM.FieldCPU.DonorScan.Deck (Site fetchAdd exportNat save_eq twice)
open WordBootCursor (write write_read)
open WordBootAuxCPU (atPC)
open WordBootGate (save)
open Chrono.Tint (Reads load)
open RollCode (Tape pack setI)
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f n pc r i:Nat} {X:Tape F} {ctrl:Ctrl F P} {H:File b} {e:Expr}
  {C:Codec F f} {I:InputROM b f} {prog:List Native.Code}


def send (pc:Nat):List Native.Code:=
  output pc 22 (named (link 0))++(output (pc+6) 23 (named (link 1))++
    (output (pc+12) 24 (named via)++output (pc+18) 25 (named crown)))

def header (X:Tape F) (d r p g:Nat):Tape F:=setI (setI (setI (setI X 22 d) 23 r) 24 p) 25 g

theorem issue (site:Site prog b pc (send pc)) (c:Const H.env)
    {d r p g:Nat} (data:Loaded H.main H.env d r p g)
    (more:Loaded H.main (save H .hit 0).env d r p g):
    ∃l,Run C I prog (state C H (pack ctrl X pc))
       (.step (state C (save H .hit 0) (pack ctrl (header X d r p g) (pc+24)))) l ∧
      l≤2000+13*(d+r+p+g):=by
  have ord:Const (save H .hit 0).env:=⟨c.one,c.neg,c.space⟩
  obtain ⟨j₁,r₁,f₁⟩:=single (C:=C) (I:=I) (X:=X) (ctrl:=ctrl) (r:=22)
    site.left c (c.space.down (by decide)) data.row
  obtain ⟨j₂,r₂,f₂⟩:=single (C:=C) (I:=I) (X:=setI X 22 d) (ctrl:=ctrl) (r:=23)
    (pc:=pc+6) site.right.left ord (c.space.down (by decide)) more.col
  obtain ⟨j₃,r₃,f₃⟩:=single (C:=C) (I:=I) (X:=setI (setI X 22 d) 23 r) (ctrl:=ctrl) (r:=24)
    (pc:=pc+12) site.right.right.left ord (c.space.down (by decide)) more.par
  obtain ⟨j₄,r₄,f₄⟩:=single (C:=C) (I:=I) (X:=setI (setI (setI X 22 d) 23 r) 24 p)
    (ctrl:=ctrl) (r:=25) (pc:=pc+18) site.right.right.right ord (c.space.down (by decide)) more.gate
  rw [save_eq] at r₂ r₃ r₄
  have u:load (named (link 0))+load (named (link 1))+load (named via)+load (named crown)≤1964:=by decide
  exact ⟨_,r₁.append (r₂.append (r₃.append r₄)),by omega⟩

theorem stable (d r p g:Nat) (skip:i<22 ∨ 25<i) : (header X d r p g).ix i=X.ix i:=by
  simp [header,setI,ParityMachine.put,show i≠22 by omega,show i≠23 by omega,show i≠24 by omega,show i≠25 by omega]

theorem room {tab:TensorBlocks.Table} {T:FiveStore.Store F} {N W D:Nat}
    (b:StencilRelink.Buffer tab T N W D X) (high:25<X.ix (StencilPort.header tab+1))
    (d r p g:Nat):StencilRelink.Buffer tab T N W D (header X d r p g):=by
  have floor:49≤StencilPort.header tab:=by
    unfold StencilPort.header RollRowRoute.fence RollRowRoute.bank RollRoute.base;omega
  exact Arena.preserve b (fun _ h=>stable _ _ _ _ (by unfold Arena.pinned at h;omega)) rfl

theorem progress {u:Input F P} {d r p g ret:Nat} (pre:Start prog u (pack ctrl X ret) n)
    (st:pc+24≤n) (vals:d<n ∧ r<n ∧ p<n ∧ g<n):
    Start prog u (pack ctrl (header X d r p g) (pc+24)) n:=by
  refine ⟨⟨st,?_⟩,pre.prog,pre.rows,pre.pairs,pre.columns⟩
  intro i
  change (header X d r p g).ix i≤n
  have old:X.ix i≤n:=pre.moves.2 i
  simp only [header,setI,ParityMachine.put]
  repeat' first | split | omega

#print axioms issue
end WordAudit.Schur
