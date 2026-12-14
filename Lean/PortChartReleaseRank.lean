import PortChartReleaseCursor

/-! The actual price-zero elimination is one rank edit and two
axis retirement edits. No assumption that the width counter avoids a
rebuild between calls is made. -/
namespace PortEpoch.Physical.Schur
open Lean.Grind StencilCode StencilPort StencilPivotCursor
  StencilQuiet ParityMachine
open StencilRelink (Buffer)
open StencilPivotFetch (locate)
open RollCode (Tape setI)
open RollKernel (Recipe)
open TensorBlocks (Table)
open PortBill (physical)
open FiveBound (width)
open FiveStore (Store eval)
open FiveStoreBudget (tick)
open PortChart.Exit.Sweeper.Evict (Trace)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [DecidableEq F] {x y : Tape F} {s v s₁ s₂ : Store F}
  {t : Table} {D N w d r i j k n c : Nat}


structure Trail (n : Nat) (s : Store F) (d r c : Nat)
    (z : Store F) (j : Nat) : Prop where
  hit : eval s d r≠0
  trace : ∃mid u a b g,
    tick (width n) s (FivePivot.op (eval s) d r)=some (mid,a) ∧
    tick (width n) mid (.retireRow c)=some (u,b) ∧
    tick (width n) u (.retireCol c)=some (z,g) ∧ j=a+b+g

def program (a:Recipe .rect (2*k) (4*k+1)) :=
  ((((park a.tab ;;ₜ StencilPivotBuild.cmd a.tab) ;;ₜ PortDispatch.cmd a) ;;ₜ
    (fetch a.tab ;;ₜ StencilEdit.cmd a (.retire false))) ;;ₜ
    (fetch a.tab ;;ₜ StencilEdit.cmd a (.retire true)))

def charge (a:Recipe .rect (2*k) (4*k+1)) (n j:Nat) :=
  3*route (physical n)+StencilPivotBuild.factor a.tab*(physical n*width n)+
    (3*StencilEdit.factor a.tab*(physical n*width n)+
      j*(StencilRepeat.fee a (physical n)+256*(physical n)^2))+18

theorem execute (a:Recipe .rect (2*k) (4*k+1))
    (b:Buffer a.tab s (physical n) (width n) D x)
    (space:key D (physical n)<x.ix (header a.tab+1))
    (row:x.ix 22=d) (col:x.ix 23=r) (donor:x.ix 24=c)
    (hd:d<physical n) (hr:r<physical n) (hc:c<physical n)
    (nz:eval s d r≠0) :
    ∃y z j,Runs (program a) x y (charge a n j) ∧ Trail n s d r c z j ∧
      Buffer a.tab z (physical n) (width n) D y ∧ Stable a.tab (physical n) D x y := by
  have room:=PortDispatch.capacity n
  have hu:=PortDispatch.padded n
  obtain ⟨x₀,k₀,b₀,f₀,r₀,c₀,save⟩:=parkRun b space
  have i:=r₀.trans row
  have j:=c₀.trans col
  obtain ⟨x₁,k₁,g⟩:=StencilPivotBuild.run b₀ room (by rw [i];exact hd)
    (by rw [j];exact hr) (by rw [i,j];exact nz)
  rw [i,j] at g
  obtain ⟨x₂,s₂,j₂,m₂,k₂,b₂,f₂⟩:=PortDispatch.rank a n g.buffer g.args g.tag
  have frame:=g.frame.trans f₂
  have space₀:=Nat.lt_of_lt_of_le space f₀.base
  have name₂ : x₂.ix (key D (physical n))=c:=
    (frame.free _ (Nat.le_refl _) space₀).trans (save.trans donor)
  obtain ⟨x₃,k₃,b₃,f₃,h₃⟩:=fetchRun b₂ name₂
  obtain ⟨x₄,s₄,j₄,m₄,k₄,b₄,f₄⟩:=StencilEdit.run a hu room b₃ (.retire false h₃ hc)
  have frame₄:=frame.trans (f₃.trans f₄)
  have name₄ : x₄.ix (key D (physical n))=c:=
    (frame₄.free _ (Nat.le_refl _) space₀).trans (save.trans donor)
  obtain ⟨x₅,k₅,b₅,f₅,h₅⟩:=fetchRun b₄ name₄
  obtain ⟨y,z,j₆,m₆,k₆,by₀,f₆⟩:=StencilEdit.run a hu room b₅ (.retire true h₅ hc)
  refine ⟨y,z,j₂+j₄+j₆,?_,⟨nz,s₂,s₄,j₂,j₄,j₆,m₂,m₄,m₆,rfl⟩,by₀,
    f₀.trans (Stable.frame (frame₄.trans (f₅.trans f₆)))⟩
  refine ((((k₀.seq k₁).seq k₂).seq (k₃.seq k₄)).seq (k₅.seq k₆)).mono ?_
  unfold charge StencilEdit.fee
  rw [Nat.mul_assoc 3,Nat.add_mul (j₂+j₄),Nat.add_mul j₂]
  omega

#print axioms execute
end PortEpoch.Physical.Schur
