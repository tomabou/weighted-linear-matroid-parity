import WordFieldDonorGrand

namespace WordRAM.FieldCPU.Gift
open Lean.Grind WordRAM Ordinary Native ParityCode
open PortChart.Exit.RoundState.Rotor (Cursor)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8500
set_option maxHeartbeats 250000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u} {b R w K : Nat}
  {A H Y : File b} {L : Nat→Nat→Int}

theorem Charged.keepCore (q : Charged c A H L R w K)
    (main : Y.main=H.main) (aux : Y.aux=H.aux)
    (env : ∀ (r : Reg), r∈([.blocks,.width,.old,.hit,.blk,.dig,.labels,.scale] : List Reg) → (Y.env r).val=(H.env r).val) :
    Charged c A Y L R w K := by
  have eq : ∀ (r : Reg), r∈([.blocks,.width,.old,.hit,.blk,.dig,.labels,.scale] : List Reg) →
      ∀ z, atReg H.env r z→atReg Y.env r z :=
    fun r keep _ h=>(env r keep).trans h
  obtain ⟨V,M,table,zero,origin,axis⟩:=q.slots
  have t' : TripleTable Y V M _ R w K :=
    ⟨eq _ (by decide) _ table.br,eq _ (by decide) _ table.bw,
      by rw [aux];exact table.aux,by rw [main];exact table.main,table.norm,table.size⟩
  have reg : _ := q.reg
  exact ⟨by rw [main];exact q.prices,by rw [main];exact q.index,by rw [main];exact q.prev,
    by rw [main];exact q.labels,by rw [main];exact q.turns,by rw [main];exact q.roster,
    by rw [main];exact q.history,
    ⟨⟨eq _ (by decide) _ reg.src,eq _ (by decide) _ reg.dst,
      eq _ (by decide) _ reg.blk,eq _ (by decide) _ reg.dig⟩,
      ⟨eq _ (by decide) _ reg.fixed.one,eq _ (by decide) _ reg.fixed.neg,reg.fixed.space⟩⟩,
    by rw [main];exact q.dir,q.raw,by rw [main];exact q.address,q.source,q.align,⟨V,M,t',zero,origin,axis⟩⟩

#print axioms Charged.keepCore
end WordRAM.FieldCPU.Gift
