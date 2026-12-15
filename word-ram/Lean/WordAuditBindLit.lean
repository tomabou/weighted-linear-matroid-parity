import WordAuditBeacon
import WordFieldCapDock
namespace WordAudit.Clock.Bind
open WordRAM WordRAM.Native WordRAM.Ordinary
open Probe (index Lines)
open Low32.Flat.Freeze
open WordRAM.Native.Low32
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
set_option maxRecDepth 6500
variable {b f pc n D N i j k:Nat}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}

def flags:List Code:=[.lit .labels 1,.lit .scale (-1)]
def litFile (H:File b):=setReg (setReg H .labels 1) .scale (-1)

theorem resetFlags (L:Lines b pc flags prog) (pos:σ.pc.val=pc) (size:Small b 66):
    Run C I prog ⟨σ,H⟩ (.step ⟨go σ (pc+2),litFile H⟩) 2 ∧
      Const (litFile H).env ∧ (go σ (pc+2)).pc.val=pc+2:=by
  let A:=setReg H .labels 1
  let Y:=setReg A .scale (-1)
  have one:Small b 1:=size.down (by decide)
  have a:passage C I σ prog pc 0 1 H A 1:=
    Flat.Shuttle.pass (op:=.lit .labels 1) L ⟨by decide,rfl⟩ (Do.lit _ one)
  have b₀:passage C I σ prog pc 1 2 A Y 1:=
    Flat.Shuttle.pass (op:=.lit .scale (-1)) L ⟨by decide,rfl⟩ (Do.lit _ one)
  have neg:atReg Y.env .scale (-1):=by
    have f:Fits b (-1):=one
    simp [Y,setReg,WordRAM.bind,atReg,decode f]
  have unit:atReg A.env .labels (1:Nat):=one_bound one
  have p:=a.andThen b₀
  have e:go σ (pc+0)=σ:=by
    have eq:idx b (pc+0)=σ.pc:=Fin.ext (by rw [Nat.add_zero,←pos];exact idx_eq σ.pc.isLt)
    simp only [go,eq]
  unfold passage at p
  rw [e] at p
  exact ⟨p,⟨unit,neg,size⟩,idx_eq L.cap⟩

theorem litState {V:Store} {M:Nat→Int} {K m r w:Nat} {L R:Nat→Nat}
    (s:Virtual.StateOf H V M m r w K L R n):
    Virtual.StateOf (litFile H) V M m r w K L R n:=
  ⟨⟨s.store.br,s.store.bw,s.store.aux,s.store.main,s.store.norm,s.store.size⟩,s.tags,s.aux⟩

#print axioms resetFlags
#print axioms litState
end WordAudit.Clock.Bind
