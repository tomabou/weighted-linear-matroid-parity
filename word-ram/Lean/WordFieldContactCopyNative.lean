import WordFieldContactCopyRelay
import WordFieldContactCopyPlan
import WordGaugeDeckIssue
import WordBasisLaunch
namespace WordRAM.FieldCPU.ContactSeed.CopyMap
open Lean.Grind WordRAM Native Ordinary ParityCode ForestLine.Executable
open WordRAM.Native.Low32 (Const)
open WordRAM.Native.Low32.Chrono (tracks)
open WordRAM.Native.Low32.Chrono.Tint (number)
open WordBootAuxCPU (atPC)
open WordBootGate (save ownEnv)
open PortChart.Exit (Books)
set_option maxHeartbeats 1400000
set_option maxRecDepth 9000
set_option linter.unusedSectionVars false

def reserveE := Expr.add (.reg .terms) (.reg .labels)
def setup : List Code := [.compute false .seen spanE,.compute false .tj slackE,
  .execute false historyMap,.compute false .seen reserveE,.execute false (relay true)]

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {b f pc N M : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {H : File b}
  {prog : List Code} {w : Books P} {D : Desk F P}

theorem populate (loc : DonorScan.Deck.Site prog b pc setup) (const : Const H.env)
    (len : atReg H.env .terms N) (high : Small b (N+1)) (history : History H.main w N)
    (tracks : tracks H.main 0 N (number D)) (axes : ∀i∈D.shelf.axes,i<N)
    (shape : 2*D.vacant+2*M=N) :
    ∃B q,Run C I prog (atPC σ H pc) (.step (atPC σ B (pc+5))) q ∧
      q≤70+299*N+168*D.vacant+195*M ∧
      (∀i<N,get B.main .gram 7 (N+1) i=(w.copied D.vacant i:Int)+1) ∧
      (∀a i j k,Small b i→Small b j→(a≠.gram ∨ i≠31 ∨ j≠slot)→
        (a≠.gram ∨ i≠7 ∨ j≠N+1)→get B.main a i j k=get H.main a i j k) ∧
      B.aux=H.aux ∧ (∀r,r ≠ .seen → r ≠ .tj →B.env r=H.env r) := by
  have fit (i : Nat) (hi:i≤5) : Small b (pc+i) := loc.cap.down (by change pc+i≤pc+5;omega)
  have hspan : Fits b (2*D.vacant:Nat) := nat_fits (len.small.down (by omega))
  obtain ⟨z,zv,zfee⟩:=computeSpan const len tracks axes (by omega)
  let A:=save H .seen (2*D.vacant:Nat)
  let B:=save A .tj (M:Nat)
  have a : Const A.env := ⟨const.one,const.neg,const.space⟩
  have bc : Const B.env := ⟨const.one,const.neg,const.space⟩
  have ae : atReg A.env .seen (2*D.vacant:Nat) := ownEnv H .seen hspan
  have be : atReg B.env .seen (2*D.vacant:Nat) := ae
  have bn : atReg B.env .terms N := len
  have hm : Fits b (M:Int) := nat_fits (len.small.down (by omega))
  have bm : atReg B.env .tj M := ownEnv A .tj hm
  have op0 := DonorScan.Deck.compute (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.seen)
    (fit 0 (by decide)) (loc.line 0 (by decide)) zv hspan
  have adim : atReg A.env .terms N := by simpa [A,atReg,save,bind] using len
  have op1 := DonorScan.Deck.compute (C:=C) (I:=I) (σ:=σ) (H:=A) (dst:=.tj)
    (fit 1 (by decide)) (loc.line 1 (by decide)) (computeSlack (h:=A.main) a adim ae shape) hm
  obtain ⟨q,ex,keeps,copies⟩:= historyRun (h:=B.main) bc bn be bm shape history
  let Q:=B.save false q
  have op2 := WordRAM.Native.Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=B)
    (fit 2 (by decide)) (loc.line 2 (by decide)) ex
  have hN : Fits b ((N:Int)+1) := by
    rw [←Int.natCast_succ]
    exact nat_fits high
  let W:=save Q .seen ((N:Int)+1)
  have one : atReg Q.env .labels 1 := by simpa [Q,B,A,atReg,File.save,save,bind] using const.one
  have qdim : atReg Q.env .terms N := by simpa [Q,B,A,atReg,File.save,save,bind] using len
  have ee : Eval Q.main Q.env reserveE ((N:Int)+1) 3 := .add (var_read qdim) (var_read one) hN
  have op3 := DonorScan.Deck.compute (C:=C) (I:=I) (σ:=σ) (H:=Q) (dst:=.seen)
    (fit 3 (by decide)) (loc.line 3 (by decide)) ee hN
  have wc : Const W.env := ⟨const.one,const.neg,const.space⟩
  have wt : atReg W.env .terms N := len
  have ws : atReg W.env .seen (N+1:Nat) := by
    rw [Int.natCast_succ]
    exact ownEnv Q .seen hN
  obtain ⟨x,posted,ret,expected⟩:=transfer (h:=W.main) true wc wt ws
  let Y:=W.save false x
  have op4 := WordRAM.Native.Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=W)
    (fit 4 (by decide)) (loc.line 4 (by decide)) posted
  have both := Run.more op0 (Run.more op1 (Run.more op2 (Run.more op3 (Run.one op4))))
  refine ⟨Y,_,by simpa only [Nat.zero_add,Nat.add_zero,Nat.add_assoc] using both,by omega,?_,?_,rfl,?_⟩
  · intro i hi
    exact (expected i hi).trans (copies i hi)
  · intro a i j k si sj n0 n1
    exact (ret.get a i j k si sj n1).trans (keeps.source si sj n0)
  intro r ra rb
  simp [Y,W,Q,B,A,save,File.save,bind,ra,rb]

#print axioms populate
end WordRAM.FieldCPU.ContactSeed.CopyMap
