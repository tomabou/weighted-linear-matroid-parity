import WordFieldDeckRecover
namespace WordRAM.Native.Low32.Deck.Back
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

variable {δ:State b f}
structure Kept (σ τ:State b f):Prop where
  data:τ.data=σ.data
  output:τ.out=σ.out
  same:∀j,Small b j→away j→index τ j=index σ j

theorem advance (L:Lines b pc (code pc) prog) (p:At σ a y z N) (tail:index σ 24=a+2)
    (lo:27≤a) (gap:a+3≤y) (cap:Small b (y+1)) (lt:z<N):
    ∃τ,Go C I prog pc 8 2 σ τ H H 4 ∧ Kept σ τ ∧ At τ (a+3) (y+1) (z+1) N:=by
  let A:=wr σ 17 (a+3)
  let B:=wr A 21 (y+1)
  let τ:=wr B 22 (z+1)
  have n:Small b (N+1):=by rw [←p.cap];exact (σ.ix (idx b 25)).isLt
  have e (j:Nat) (sj:Small b j):index A j=if j=17 then a+3 else index σ j:=
    read (cap.down (by omega)) (cap.down (by omega)) sj
  have f (j:Nat) (sj:Small b j):index B j=if j=21 then y+1 else index A j:=
    read (cap.down (by omega)) cap sj
  have g (j:Nat) (sj:Small b j):index τ j=if j=22 then z+1 else index B j:=
    read (cap.down (by omega)) (n.down (by omega)) sj
  have first:index A 21=y:=by rw [e _ (cap.down (by omega)),ite_eq_right (by decide),p.backup]
  have second:index B 22=z:=by
    rw [f _ (cap.down (by omega)),ite_eq_right (by decide),e _ (cap.down (by omega)),ite_eq_right (by decide),p.here]
  have s₀:Go C I prog pc 8 9 σ A H H 1:=inc (a:=8) (dst:=.reg 17) (src:=.reg 24) (j:=17)
    L ⟨by decide,rfl⟩ rfl tail
  have s₁:Go C I prog pc 9 10 A B H H 1:=inc (a:=9) (dst:=.reg 21) (src:=.reg 21) (j:=21)
    L ⟨by decide,rfl⟩ rfl first
  have s₂:Go C I prog pc 10 11 B τ H H 1:=inc (a:=10) (dst:=.reg 22) (src:=.reg 22) (j:=22)
    L ⟨by decide,rfl⟩ rfl second
  refine ⟨τ,((s₀.cat s₁).cat s₂).cat (jump (a:=11) (t:=2) L ⟨by decide,rfl⟩),⟨rfl,rfl,?_⟩,?_⟩
  · intro j sj hj;unfold away at hj
    rw [g j sj,ite_eq_right (by omega),f j sj,ite_eq_right (by omega),e j sj,ite_eq_right (by omega)]
  constructor <;>rw [g _ (cap.down (by omega)),f _ (cap.down (by omega)),e _ (cap.down (by omega))] <;>
    (repeat first | rfl | exact p.endAt | exact p.cap | rw [ite_eq_left rfl] | rw [ite_eq_right (by decide)])

structure Settled (σ τ δ:State b f) (D N z:Nat):Prop where
  data:τ.data=σ.data
  output:τ.out=σ.out
  same:∀j,Small b j→away j→(j<D+11*N ∨ D+11*N+3*z≤j)→index τ j=index σ j
  heads:∀i<z,index τ (address D N i)=index σ (address D N i)
  side:∀i<z,index τ (address D N i+1)=index δ (address D N i+1)
  id:∀i<z,index τ (address D N i+2)=index δ (address D N i+2)

theorem Settled.nextStep {γ β:State b f} (r:Ready σ δ D N) (zN:z<N)
    (g:Settled σ τ δ D N z) (e:Prefix τ υ (address D N z))
    (v:Recovered υ γ δ (address D N z)) (t:Kept γ β):
    Settled σ β δ D N (z+1):=by
  have lo:=r.low;have cap:=r.span
  unfold address at v
  have keep (j:Nat) (sj:Small b j) (h:away j) (m:j≠D+11*N+3*z+1) (n:j≠D+11*N+3*z+2):
      index β j=index τ j:=by
    rw [t.same j sj h,v.same j sj m n]
    unfold away at h;exact e.same j sj (by omega) (by omega)
  refine ⟨t.data.trans (v.data.trans (e.data.trans g.data)),t.output.trans (v.output.trans (e.output.trans g.output)),?_,?_,?_,?_⟩
  · intro j sj h m
    rw [keep _ sj h (by omega) (by omega),g.same _ sj h (by omega)]
  · intro j hj
    by_cases m:j=z
    · subst j
      unfold address
      rw [keep _ (cap.down (by omega)) (.inr (by omega)) (by omega) (by omega)]
      exact g.same _ (cap.down (by omega)) (.inr (by omega)) (by omega)
    apply Eq.trans _ (g.heads j (by omega))
    unfold address;exact keep _ (cap.down (by omega)) (.inr (by omega)) (by omega) (by omega)
  · intro j hj
    by_cases m:j=z
    · subst j;unfold address;exact (t.same _ (cap.down (by omega)) (.inr (by omega))).trans v.side
    apply Eq.trans _ (g.side j (by omega))
    unfold address;exact keep _ (cap.down (by omega)) (.inr (by omega)) (by omega) (by omega)
  intro j hj
  by_cases m:j=z
  · subst j;unfold address;exact (t.same _ (cap.down (by omega)) (.inr (by omega))).trans v.id
  apply Eq.trans _ (g.id j (by omega))
  unfold address;exact keep _ (cap.down (by omega)) (.inr (by omega)) (by omega) (by omega)
#print axioms Settled.nextStep
end WordRAM.Native.Low32.Deck.Back
