import WordNativeEqPacked
import WordFieldDonorGuard
import PortChartGaugeMatch

/-! A physical donor test on two raw prices and two laminar depth labels.
The exact secondary comparison acts on a fixed four-operand instruction.
Its branch, the mask, and the finite-field nonzero test all agree with
the logical contact query. -/
namespace WordRAM.FieldCPU.DonorSelect
open Lean.Grind Ordinary Native ParityCode ParityPrice WordGram
open Equality (check)
open PortGauge.Seek (Query)
open WordBootAuxCPU (atPC jumpAt)
open WordRelative WordRadixTrace WordTags WordPairMachine

set_option maxRecDepth 8200
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

def operands : Args := [(.reg 25,1),(.reg 26,1),(.reg 32,-1),(.reg 33,1)]
def code (p yes no : Nat) : List Code :=
  check operands (p+3) ++ [.ordinary (.jump no)] ++ DonorGuard.code (p+3) yes no

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {b f m r w K p yes no i : Nat}
  {C : Codec F f} {I : InputROM b f} {σ : State b f} {H : File b} {prog : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat} {ls : List Nat} {v : Nat→Int}
  {q : Query P} {S : FiveStore.Store F}

structure Placed (pr : List Code) (p yes no : Nat) : Prop where
  setupAt : pr.getD p (.ordinary .abort)=.prepare operands
  eqAt : pr.getD (p+1) (.ordinary .abort)=Equality.branch digitRow compareGram (p+3)
  missAt : pr.getD (p+2) (.ordinary .abort)=.ordinary (.jump no)
  guardAt : DonorGuard.Placed pr (p+3) yes no

theorem native (layout : Placed prog p yes no) (fit : Small b (p+7))
    (table : TripleTable H V M m r w K)
    (legal : ∀ e∈operands,labelAt σ e.1<m ∧ e.2.natAbs≤1)
    (ord : (WordRAM.order r w).filterMap dec=ls.reverse)
    (matched : combination V (resolve σ operands)=fill dec v)
    (sem : Piece sc ls (q.target-q.score i) (row M (resolve σ operands)).1 v)
    (sm : small32 v ls.reverse)
    (sk : Small b 4) (one : Small b 1)
    (neg : atReg (setup σ H operands).env .scale (-1))
    (cap : Small b (4*K)) (room : Room b 4 1 16 w)
    (mask : labelAt σ (.reg 31)≠labelAt σ (.reg 28) ↔ q.mask i=true)
    (probe : DonorGuard.value C σ=q.probe S i) :
    ∃ k, Run C I prog (atPC σ H p)
      (.step (atPC σ (setup σ H operands) (if q.hit S i then yes else no))) k ∧
      k≤116+queryCost r w 4 ∧ TripleTable (setup σ H operands) V M m r w K := by
  have room' (j : Nat) (le : j≤7) : Small b (p+j) := fit.down (by omega)
  have fit0 : Small b p := fit.down (by omega)
  have pc1 : next (go σ p)=go σ (p+1) := by simp only [next,go,idx_eq fit0]
  have pc2 : next (next (go σ p))=go σ (p+2) := by
    rw [pc1]; simp only [next,go,idx_eq (room' 1 (by decide)),Nat.add_assoc,show (1:Nat)+1=2 by decide]
  have fetch0 : fetch prog (go σ p)=.prepare operands := by simpa only [fetch,go,idx_eq fit0] using layout.setupAt
  have fetch1 : fetch prog (next (go σ p))=Equality.branch digitRow compareGram (p+3) := by
    rw [pc1]; simpa only [fetch,go,idx_eq (room' 1 (by decide))] using layout.eqAt
  have sub0 : q.target-q.score i=0 ↔ q.target=q.score i := by grind only
  obtain ⟨k,r₀,kLe,tab⟩ := Equality.testPacked (C:=C) (I:=I) (σ:=go σ p) table operands
    (p+3) fetch0 fetch1 legal ord matched sem sm sk one neg cap room
  change Run C I prog (atPC σ H p)
    (.step ⟨if q.target-q.score i=0 then go (next (go σ p)) (p+3)
      else next (next (go σ p)),setup σ H operands⟩) k at r₀
  change k≤112+queryCost r w 4 at kLe
  by_cases eq:q.target=q.score i
  · rw [ite_eq_left (sub0.mpr eq),pc1] at r₀
    have r₀' : Run C I prog (atPC σ H p) (.step (atPC σ (setup σ H operands) (p+3))) k := r₀
    obtain ⟨j,r₁,fee⟩ := DonorGuard.native (C:=C) (I:=I) (σ:=σ) (H:=setup σ H operands)
      layout.guardAt (show Small b (p+3+4) from by simpa only [Nat.add_assoc] using fit)
    have h : q.hit S i=true ↔ labelAt σ (.reg 31)≠labelAt σ (.reg 28) ∧ DonorGuard.value C σ≠0 := by
      simp only [Query.hit,Bool.and_eq_true,decide_eq_true_eq,eq,and_true,mask,probe]
    exact ⟨k+j,r₀'.append (by simpa only [h] using r₁),by omega,tab⟩
  · rw [ite_eq_right (fun e=>eq (sub0.mp e)),pc2] at r₀
    have r₀' : Run C I prog (atPC σ H p) (.step (atPC σ (setup σ H operands) (p+2))) k := r₀
    have r₁ := jumpAt (C:=C) (I:=I) (σ:=σ) (H:=setup σ H operands) (room' 2 (by decide)) layout.missAt
    have miss : q.hit S i=false := by simp [Query.hit,eq]
    exact ⟨k+1,by simpa only [miss,Bool.false_eq_true,ite_false] using r₀'.append (.one r₁),by omega,tab⟩

#print axioms native
end WordRAM.FieldCPU.DonorSelect
