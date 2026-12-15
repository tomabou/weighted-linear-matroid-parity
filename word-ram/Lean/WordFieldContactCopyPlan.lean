import WordFieldContactCopyHistory
import WordGaugeGiftFeed

namespace WordRAM.FieldCPU.ContactSeed.CopyMap
open Lean.Grind WordRAM Native ParityCode
open WordRAM.Native.Low32 (Const)
open WordRAM.Native.Low32.Chrono (tracks)
open WordRAM.Native.Low32.Chrono.Tint (number)
open WordRAM.Native.Low32.Chrono.Tint.Alumni.Signals (oldE oldVacant)
open WordWide (lit)
open ForestLine.Executable (Desk)
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000
set_option linter.unusedSectionVars false

def spanE := Expr.mul (lit 2) oldE
def halfE (r : Reg) := Expr.quot (.reg r) (lit 2)
def slackE := Expr.add (halfE .terms) (.mul (.reg .scale) (halfE .seen))

variable {F P : Type} {b N : Nat} {h : Mem b} {ρ : Env b} {D : Desk F P}

theorem computeSpan [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    (cfg : Const ρ) (len : atReg ρ .terms N) (marks : tracks h 0 N (number D))
    (axes : ∀i∈D.shelf.axes,i<N) (bound : 2*D.vacant≤N) :
    ∃t,Eval h ρ spanE (2*D.vacant:Nat) t ∧ t≤10+34*N := by
  obtain ⟨q,e,f⟩:=oldVacant cfg len marks axes
  have num : Fits b (2*(D.vacant:Int)) := by
    rw [show (2:Int)*↑D.vacant=↑(2*D.vacant:Nat) by push_cast;ring]
    exact nat_fits (len.small.down bound)
  change Eval h ρ oldE (D.vacant:Nat) q at e
  have result := Eval.mul (cfg.literal (h:=h) 2 (by decide)) e num
  rw [show (2:Int)*↑D.vacant=↑(2*D.vacant:Nat) by push_cast;ring] at result
  exact ⟨_,result,by omega⟩

theorem halfReg (cfg : Const ρ) {r : Reg} {z : Nat} (v : atReg ρ r (2*z:Nat)) :
    Eval h ρ (halfE r) z 7 := by
  have fit : Fits b (z:Int) := nat_fits (v.small.down (by omega))
  exact .quot (var_read v) (cfg.literal 2 (by decide)) (by decide) (by push_cast;ring) fit

theorem computeSlack (cfg : Const ρ) {g M : Nat}
    (len : atReg ρ .terms N) (first : atReg ρ .seen (2*g:Nat)) (endAt : 2*g+2*M=N) :
    Eval h ρ slackE M 17 := by
  have len' : atReg ρ .terms (2*(g+M):Nat) := by
    rw [show 2*(g+M)=N by omega];exact len
  have a := halfReg (h:=h) cfg len'
  have half := halfReg (h:=h) cfg first
  have neg : Fits b ((-1:Int)*g) := by
    have v := first.small
    unfold Small at v
    unfold Fits
    omega
  have sm : Fits b (M:Int) := nat_fits (len.small.down (by omega))
  have eq : ((g+M:Nat):Int)+(-1)*g=(M:Int) := by push_cast;ring
  have ready := Eval.add a (Eval.mul (var_read cfg.neg) half neg) (eq.symm ▸ sm)
  rw [eq] at ready
  exact ready

#print axioms computeSpan
#print axioms computeSlack
end WordRAM.FieldCPU.ContactSeed.CopyMap
