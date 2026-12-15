import WordFieldDeckLoop
namespace WordRAM.Native.Low32.Deck
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open Ingest (bit)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6900
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b m n d t q i k r j N a z l e y x : Nat} {ρ : Env b} {h old out : Mem b}
open Ordinary
open WordBootAuxCPU (atPC inst jumpAt)
open WordBootGate (captureAt save ownEnv)
open Probe (index Lines)
open Pane (Directory key address)
variable {f D pc : Nat} {C : Codec F f} {I : InputROM b f}
  {σ τ υ : State b f} {H U Y : File b} {prog : List Code}
  {X : RollCode.Tape F} {name : Nat→Nat} {s : Frontline F P}
  {op:Code} {src dst:Adr}

variable {p:Nat}
theorem load (L:Lines b pc (code pc) prog) (base:Base σ H D N p s name):
    ∃τ U q,Run C I prog (atPC σ H pc) (.step (atPC τ U (pc+28))) q ∧ q≤3+224*N ∧
      Result σ τ D N p s name ∧ Still H U:=by
  obtain ⟨τ,U,q,g,cost,f,st,c⟩:=loop (C:=C) (I:=I) L base (Nat.le_refl _)
  have stop:=test (C:=C) (I:=I) (σ:=τ) (H:=U) (a:=2) (t:=28) (dst:=.reg 19) (src:=.reg 22)
    L ⟨by decide,rfl⟩ c.count c.here
  rw [ite_eq_left (Nat.le_refl _)] at stop
  refine ⟨τ,U,_,g.cat stop,by omega,⟨f.data,f.output,f.same,f.heads,
    fun i m=>f.live i m (base.bound _ m),f.slots,fun i m n=>f.rest i m (.inr n),?_⟩,st⟩
  unfold At address at c
  rw [show D+11*N+3*N=D+14*N by omega,show D+57*N+2*N=D+59*N by omega,show D+59*N+N=D+60*N by omega] at c
  exact c

theorem Given.ofPane (p:Directory b n D N X s name) (space:Small b (D+60*N))
    (eq:∀j,j<n→index σ j=X.ix j) (bound:∀i∈s.desk.shelf.axes,name i<N)
    (color:∀i∈s.desk.shelf.axes,Colors H.main s i (name i)) :
    Given σ H D N s name:=by
  have wide:=p.hi
  refine ⟨Nat.le_trans (by decide) p.lo,space,bound,?_,?_⟩
  · intro i m
    have:=bound i m
    rw [eq _ (by unfold address;omega),eq _ (by unfold address;omega)]
    exact ⟨color i m,(p.hdr i m).row,(p.hdr i m).label⟩
  intro i m ne
  exact (eq _ (by unfold address;omega)).trans (p.absent _ m ne)

#print axioms load
#print axioms Given.ofPane
end WordRAM.Native.Low32.Deck
