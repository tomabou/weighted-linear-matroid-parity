import PortChartMaterial
import PortPivotRestart
import StencilInit

/-! Transport a charged signed-endpoint pass to the actual StencilStartup interface. This module does not suppose the pass is free or evaluate semantic prices in the machine. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j k l r c a b : Nat}


open TensorBlocks (Table)
variable {D : Job F P} {t : Table} {price : Cmd} {C : Nat}

def Signed (D : Job F P) (x : Ctrl F P) : Prop :=
  ∀ k<D.N, (⟨x.value (D.bank+2*k),x.value (D.bank+2*k+1)⟩ : Lex P) =
    if k<span D.u then resumeH D.u D.sc D.x D.d k else 0

def SignedPass (price : Cmd) (C : Nat) (D : Job F P) : Prop :=
  ∀ {x}, PriceInput D x → ∃ y, Runs D.sc D.u price x y (C*D.N^2) ∧
    y.field=x.field ∧ y.result=x.result ∧ (∀ i<51, y.index i=x.index i) ∧ Signed D y

theorem Signed.move (s : Signed D x) (v : y.value=x.value) : Signed D y := by
  intro k hk
  rw [v]
  exact s k hk

def tape (x : Ctrl F P) : RollCode.Tape F := ⟨x.index,x.field⟩

def releaseOps : List Atom := [.mov 0 37,.mov 1 41,.mov 9 38,.mov 21 39]
def release := block releaseOps

structure Placed (t : Table) (D : Job F P) (x : Ctrl F P) : Prop where
  chart : StencilStartup.Chart t D.u.n D.base (phase2 D.u D.d).M (tape x)
  signed : Signed D x
  result : x.result=D.x.result

theorem released (p : Charted D (phase2 D.u D.d).M x)
    (space : D.reserve=RollRoute.reserve t) (hdr : D.header=StencilPort.header t)
    (f : y.field=x.field) (r : y.result=x.result) (ix : ∀ i<51, y.index i=x.index i)
    (s : Signed D y) : Placed t D (after D.sc y releaseOps) := by
  have g := p.price.regs.move (y:=y) (fun i hi=>ix _ (by omega))
  refine ⟨⟨D.positive,g.n,g.logical,g.base,g.limit,?_,?_,?_⟩,s.move rfl,r.trans p.result⟩
  · rw [←space];unfold Job.base;omega
  · rw [←hdr];unfold Job.base Job.N;omega
  · intro i hi j hj
    exact (congrFun f _).trans (p.data i hi j hj)

theorem readyForStencil (p : Charted D (phase2 D.u D.d).M x)
    (space : D.reserve=RollRoute.reserve t) (hdr : D.header=StencilPort.header t)
    (pass : SignedPass price C D) :
    ∃ z, Runs D.sc D.u (price ;;ₚ release) x z (C*D.N^2+4) ∧ Placed t D z := by
  obtain ⟨y,h,f,r,ix,s⟩ := pass p.price
  exact ⟨_,h.seq (straight D.sc D.u y releaseOps),released p space hdr f r ix s⟩

end PortChart
