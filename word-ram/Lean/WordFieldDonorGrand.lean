import WordGaugeUnary
import WordOriginCharged

/-! The fixed field-rack program is free to clobber ordinary IX16.
Save the actual sealed dimension before entering it and reinstall IX16
afterwards, preserving the charged price-table ABI, including .hit. -/
namespace WordRAM.FieldCPU.ContactPolish
open Lean.Grind WordRAM Ordinary Native ParityCode
open WordBootAuxCPU (atPC)
open WordBootGate (save captureAt sameEnv ownEnv)
open WordBootCursor (write write_read write_other)
open WordRAM.FieldCPU.DonorScan.Deck (read compute fetchAdd exportNat twice)
set_option maxRecDepth 8500
set_option maxHeartbeats 420000
set_option linter.unusedSectionVars false

variable {F : Type} [Lean.Grind.Field F] [DecidableEq F] {b f pc g m : Nat}
  {C : Codec F f} {I : InputROM b f} {σ : State b f} {H : File b} {pr : List Code}

def parkGrand : List Code := [.capture .terms (.reg 16)]

theorem parkGrandRun (site : DonorScan.Deck.Site pr b pc parkGrand) (grand : read σ 16=g) :
    Run C I pr (atPC σ H pc) (.step (atPC σ (save H .terms g) (pc+1))) 3 ∧
    atReg (save H .terms g).env .terms g := by
  have t := captureAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.terms) (a:=.reg 16)
    (site.cap.down (Nat.le_add_right ..)) (site.line 0 (by decide))
  change labelAt σ (.reg 16)=g at grand
  rw [grand] at t
  exact ⟨.one t,ownEnv _ _ (by rw [←grand];exact WordBootGate.captured σ (.reg 16))⟩

def recoverGrand (pc : Nat) : List Code :=
  [.compute false .outer (.reg .hit)]++
    ([.ordinary (.lit (.reg 16) 0)]++
      (fetchAdd 16 (.reg .terms) (pc+2)++[.compute false .hit (.reg .outer)]))

theorem recoverGrandRun (site : DonorScan.Deck.Site pr b pc (recoverGrand pc))
    (neg : atReg H.env .scale (-1)) (grand : atReg H.env .terms g) (hit : atReg H.env .hit m) :
    ∃ Y,Run C I pr (atPC σ H pc) (.step (atPC (write σ 16 g) Y (pc+8))) (16+13*g) ∧
      read (write σ 16 g) 16=g ∧ Y.main=H.main ∧ Y.aux=H.aux ∧
      (∀r,r≠.outer→(Y.env r).val=(H.env r).val) := by
  let A:=save H .outer m
  let B:=save A .hit 0
  let Y:=save B .hit m
  have once := site.left
  have second := site.right.left
  have third := site.right.right.left
  have fourth := site.right.right.right
  have first := compute (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.outer)
    (once.cap.down (Nat.le_add_right ..)) (once.line 0 (by decide)) (var_read hit) hit.fit
  have pre := WordBootRows.litAt (C:=C) (I:=I) (σ:=σ) (H:=A) (r:=16) (z:=0)
    (second.cap.down (Nat.le_add_right ..)) (second.line 0 (by decide))
  have loc : DonorScan.Deck.Site pr b (pc+2) (fetchAdd 16 (.reg .terms) (pc+2)) := by simpa using third
  have exp := exportNat (C:=C) (I:=I) (σ:=write σ 16 0) (H:=A) (i:=0) loc
    (show atReg A.env .scale (-1) from neg) (write_read _ _ small_zero)
    (var_read (show atReg A.env .terms g from grand)) (by simpa using grand.small)
  have rr : atReg B.env .outer m := (sameEnv A (by decide : Reg.outer ≠ .hit) 0).trans (ownEnv H .outer hit.fit)
  change DonorScan.Deck.Site pr b (pc+7) [.compute false .hit (.reg .outer)] at fourth
  have last := compute (C:=C) (I:=I) (σ:=write σ 16 g) (H:=B) (dst:=.hit)
    (fourth.cap.down (Nat.le_add_right ..)) (fourth.line 0 (by decide)) (var_read rr) rr.fit
  simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.add_assoc] at pre exp last
  rw [twice] at exp
  refine ⟨Y,?_,write_read _ _ grand.small,rfl,rfl,?_⟩
  · rw [show 16+13*g= (1+2)+(1+(1+(2+(6+13*g))))+(1+2) by omega]
    exact (Run.more first (Run.more pre exp)).append (.one last)
  intro r ne
  by_cases same:r=.hit
  · subst r
    exact (ownEnv B .hit hit.fit).trans hit.symm
  exact (sameEnv B same _).trans ((sameEnv A same _).trans (sameEnv H ne _))

#print axioms parkGrandRun
#print axioms recoverGrandRun
end WordRAM.FieldCPU.ContactPolish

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

theorem Charged.keepOuterTerms (q : Charged c A H L R w K)
    (main : Y.main=H.main) (aux : Y.aux=H.aux)
    (env : ∀ (r : Reg), r ≠ Reg.outer → r ≠ Reg.terms → (Y.env r).val=(H.env r).val) :
    Charged c A Y L R w K := by
  have eq : ∀ (r : Reg), r ≠ Reg.outer → r ≠ Reg.terms → ∀ z,  atReg H.env r z→atReg Y.env r z :=
    fun r o t _ h=>(env r o t).trans h
  obtain ⟨V,M,table,zero,origin,axis⟩:=q.slots
  have t' : TripleTable Y V M _ R w K :=
    ⟨eq _ (by decide) (by decide) _ table.br,eq _ (by decide) (by decide) _ table.bw,
      by rw [aux];exact table.aux,by rw [main];exact table.main,table.norm,table.size⟩
  have reg : _ := q.reg
  exact ⟨by rw [main];exact q.prices,by rw [main];exact q.index,by rw [main];exact q.prev,
    by rw [main];exact q.labels,by rw [main];exact q.turns,by rw [main];exact q.roster,
    by rw [main];exact q.history,
    ⟨⟨eq _ (by decide) (by decide) _ reg.src,eq _ (by decide) (by decide) _ reg.dst,
      eq _ (by decide) (by decide) _ reg.blk,eq _ (by decide) (by decide) _ reg.dig⟩,
      ⟨eq _ (by decide) (by decide) _ reg.fixed.one,eq _ (by decide) (by decide) _ reg.fixed.neg,reg.fixed.space⟩⟩,
    by rw [main];exact q.dir,q.raw,by rw [main];exact q.address,q.source,q.align,⟨V,M,t',zero,origin,axis⟩⟩

#print axioms Charged.keepOuterTerms
end WordRAM.FieldCPU.Gift
