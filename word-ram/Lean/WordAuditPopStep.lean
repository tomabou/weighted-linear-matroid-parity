import WordAuditPopCore
namespace WordAudit.Nest
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open Reopen (tip)
open Reopen.Gauge (Docket)
open WordRAM WordRAM.Native WordRAM.Native.Low32
open Ingest (dir bit)
open WordWide (lit)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 4000
variable {P:Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
    [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {w:Books P} {i j k l n b m d p q r N:Nat} {xs ys:List Nat}
    {ρ:Env b} {h a y s t:Mem b} {z:Int}


open Ordinary Flat.Freeze
open Probe (index Lines)
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {f pc src:Nat} {C:Codec F f}
    {I:InputROM b f} {S:File b} {σ:Ordinary.State b f} {prog:List Code}



variable {stop:Nat}

def pop (pc stop:Nat):List Code:=gate stop ++ Flat.Pop.unpack (pc+5)

theorem popStep (L:Lines b pc (pop pc stop) prog) (atPc:σ.pc.val=pc) (space:Small b 66)
    (out:Output S.main (j::xs).reverse) :
    ∃τ Y,Run C I prog ⟨σ,S⟩ (.step ⟨τ,Y⟩) (358+13*j) ∧
      τ.pc.val=pc+10 ∧ Flat.Pop.Fixed σ τ ∧ index τ 17=j ∧
      Kept S.main Y.main ∧ Y.aux=S.aux ∧ Output Y.main xs.reverse ∧
      get Y.main .gram 8 23 xs.reverse.length=j ∧
      ∀i,get Y.main .gram 8 22 i=get S.main .gram 8 22 i:=by
  rw [List.reverse_cons] at out
  obtain ⟨left,right⟩:=WordAudit.Foreign.Notify.segments L
  obtain ⟨Y,path,frame,aux,sm,amt,neg,last,fixed⟩:=takeOne (C:=C) (I:=I) left atPc space out
  obtain ⟨τ,Z,run,pos,fr,e,main,same⟩:=Flat.Pop.run (C:=C) (I:=I) (σ:=go σ (pc+5))
    right (idx_eq left.cap) (space.down (by decide)) amt neg
  rw [show 358+13*j=351+(13*j+7) by omega]
  refine ⟨_,_,path.append run,pos,⟨fr.untouched,fr.data,fr.out⟩,e,?_⟩
  rw [main,same]
  exact ⟨frame,aux,sm,last,fixed⟩

#print axioms popStep
end WordAudit.Nest
