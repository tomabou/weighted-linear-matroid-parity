import WordFieldContactCopyRelay
import WordFieldContactCopyPlan
import WordGaugeDeckIssue
import WordBasisLaunch
namespace WordRAM.FieldCPU.ContactSeed.CopyMap
open Lean.Grind WordRAM Native Ordinary ParityCode
open WordRAM.Native.Low32 (Const)
open WordBootAuxCPU (atPC)
open WordBootGate (save captureAt ownEnv)
open PortChart.Exit (Books)
set_option maxHeartbeats 1100000
set_option maxRecDepth 9400
set_option linter.unusedSectionVars false

def relayN := Expr.add (.reg .terms) (.reg .labels)
def close (header : Nat) : List Code := [.capture .terms (.reg header),
  .compute false .seen relayN,.execute false (relay false)]

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F]
  {b f pc N g q : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f}
  {H : File b} {prog : List Code} {w : Books P}

theorem recover (loc : DonorScan.Deck.Site prog b pc (close q)) (fixed : Const H.env)
    (size : labelAt σ (.reg q)=N) (hi : Small b (N+1))
    (copied : ∀i<N,get H.main .gram 7 (N+1) i=(w.copied g i:Int)+1) :
    ∃B,Run C I prog (atPC σ H pc) (.step (atPC σ B (pc+3))) (13+99*N) ∧
      (∀i<N,get B.main .gram 31 slot i=(w.copied g i:Int)+1) ∧
      RelayFrame H.main B.main false N ∧ B.aux=H.aux ∧
      (∀r,r ≠ .seen → r ≠ .terms →B.env r=H.env r) := by
  let A:=save H .terms N
  let D:=save A .seen ((N:Int)+1)
  have cap := captureAt (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=.reg q) (dst:=.terms)
    (loc.cap.down (by change pc≤pc+3;omega)) (loc.line 0 (show 0<3 by decide))
  rw [size] at cap
  have count : atReg A.env .terms N := ownEnv H .terms (nat_fits (hi.down (by omega)))
  have bound : Fits b ((N:Int)+1) := by rw [←Int.natCast_succ];exact nat_fits hi
  have one : atReg A.env .labels 1 := by simpa [A,atReg,save,bind] using fixed.one
  have e : Eval A.main A.env relayN ((N:Int)+1) 3 := .add (var_read count) (var_read one) bound
  have move := DonorScan.Deck.compute (C:=C) (I:=I) (σ:=σ) (H:=A) (dst:=.seen)
    (loc.cap.down (by change pc+1≤pc+3;omega)) (loc.line 1 (show 1<3 by decide)) e bound
  have seen : atReg D.env .seen (N+1:Nat) := by
    rw [Int.natCast_succ]
    exact ownEnv A .seen bound
  have d : Const D.env := ⟨fixed.one,fixed.neg,fixed.space⟩
  obtain ⟨Y,store,frame,done⟩:=transfer (h:=D.main) false d count seen
  have exec := WordRAM.Native.Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=D)
    (loc.cap.down (by change pc+2≤pc+3;omega)) (loc.line 2 (show 2<3 by decide)) store
  let B:=D.save false Y
  refine ⟨B,?_,fun i hi=>(done _ hi).trans (copied _ hi),frame,rfl,?_⟩
  · have t := Run.more cap (.more move (.one exec))
    have timing : (3+(5+(4+99*N+1)))=13+99*N := by omega
    rw [timing] at t
    simpa only [Nat.zero_add,Nat.add_zero,Nat.add_assoc] using t
  intro r n m
  simp [B,D,A,save,File.save,bind,n,m]

#print axioms recover
end WordRAM.FieldCPU.ContactSeed.CopyMap
