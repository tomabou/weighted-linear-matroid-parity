import WordFieldDonorGrand
import WordFieldArena

namespace WordRAM.FieldCPU.ContactPolish
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open WordBootAuxCPU (atPC)
open WordBootGate (save)
open WordBootCursor (write)
open PortChart (setI set_eq set_ne tape)
open PortController (grand)
open StencilPort (header)
open PortClip (Live)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8500
set_option maxHeartbeats 330000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] {b f pc n g m : Nat}
  {C : Codec F f} {I : InputROM b f} {H : File b} {pr : List Code}
  {u : Input F P} {x : Ctrl F P} {T : TensorBlocks.Table} {S : FiveStore.Store F}

theorem setGrand (x : Ctrl F P) (g : Nat) (b : Live T u S x) :
    Live T u S (setI x 16 g) := by
  apply Arena.preserve (Y:=tape (setI x 16 g)) b _ rfl
  intro i pin
  have low:=StencilQuiet.low T
  have high : 22≤x.index (header T+1) := b.directory.built.loA
  change (setI x 16 g).index i=x.index i
  apply set_ne
  intro eq
  subst i
  unfold Arena.pinned at pin
  change 16<7 ∨ 16=9 ∨ (header T≤16 ∧ 16<_) ∨ x.index (header T+1)≤16 at pin
  omega

theorem lowerSetGrand (C : Codec F f) (fit : Small b 16) :
    write (lower b C x) 16 g=lower b C (setI x 16 g) := by
  unfold write lower setI
  congr 1
  funext j
  simp only [ParityMachine.put]
  by_cases a:j=idx b 16
  · subst j;simp [idx_eq fit]
  have d:j.val≠16:=fun e=>a (Fin.ext (e.trans (idx_eq fit).symm))
  simp [a,d]

theorem recoverGrandCtrl (site : DonorScan.Deck.Site pr b pc (recoverGrand pc))
    (space : Small b 66) (neg : atReg H.env .scale (-1))
    (grandAt : atReg H.env .terms (grand u)) (hit : atReg H.env .hit m)
    (live : Live T u S x) (start : Start pr u (jump x pc) n) (cap : pc+8≤n)
    (small : grand u≤n) :
    ∃ Y,Run C I pr (state C H (jump x pc)) (.step (state C Y (jump (setI x 16 (grand u)) (pc+8))))
        (16+13*grand u) ∧
      Start pr u (jump (setI x 16 (grand u)) (pc+8)) n ∧
      Live T u S (setI x 16 (grand u)) ∧
      Y.main=H.main ∧ Y.aux=H.aux ∧ (∀r,r≠.outer→(Y.env r).val=(H.env r).val) := by
  obtain ⟨Y,out,_,ma,au,env⟩ := recoverGrandRun (C:=C) (I:=I) (σ:=lower b C x) site neg grandAt hit
  rw [lowerSetGrand C (space.down (by decide))] at out
  refine ⟨Y,out,⟨⟨cap,?_⟩,start.prog,start.rows,start.pairs,start.columns⟩,setGrand x _ live,ma,au,env⟩
  intro i
  change (setI x 16 (grand u)).index i≤n
  by_cases e:i=16
  · subst i;rw [set_eq];exact small
  rw [set_ne _ _ e]
  exact start.moves.2 i

#print axioms recoverGrandCtrl
end WordRAM.FieldCPU.ContactPolish
