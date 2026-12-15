import WordFieldDeckBack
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
structure At (σ:State b f) (a y z N:Nat):Prop where
  hdr:index σ 17=a
  endAt:index σ 19=N
  backup:index σ 21=y
  here:index σ 22=z
  cap:index σ 25=N+1

structure Due (σ δ:State b f) (a y z N:Nat):Prop where
  side: (if index σ (a+2)≤N+1 then index σ (a+1) else index σ y)=index δ (a+1)
  id: (if index σ (a+2)≤N+1 then index σ (a+2) else z)=index δ (a+2)

structure Ready (σ δ:State b f) (D N:Nat):Prop where
  low:27≤D+11*N
  span:Small b (D+60*N)
  start:index σ 17=D+11*N
  count:index σ 19=N
  backup:index σ 21=D+59*N
  due:∀i<N,Due σ δ (address D N i) (D+59*N+i) i N

theorem enter (L:Lines b pc (code pc) prog) (p:At σ a y z N) (lo:27≤a) (cap:Small b (a+3)) (lt:z<N):
    ∃τ,Go C I prog pc 2 5 σ τ H H 3 ∧ Prefix σ τ a ∧ At τ a y z N:=by
  have c:=test (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=2) (t:=12) (dst:=.reg 19) (src:=.reg 22)
    L ⟨by decide,rfl⟩ p.endAt p.here
  rw [ite_eq_right (Nat.not_le.mpr lt)] at c
  have e:=inc (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=3) (dst:=.reg 23) (src:=.reg 17) (j:=23)
    L ⟨by decide,rfl⟩ rfl p.hdr
  have q:index (wr σ 23 (a+1)) 23=a+1:=by rw [read (cap.down (by omega)) (cap.down (by omega))
    (cap.down (by omega)),ite_eq_left rfl]
  have g:=inc (C:=C) (I:=I) (H:=H) (a:=4) (dst:=.reg 24) (src:=.reg 23) (j:=24)
    L ⟨by decide,rfl⟩ rfl q
  let τ:=wr (wr σ 23 (a+1)) 24 (a+2)
  have eq (j:Nat) (sj:Small b j) : index τ j=
      if j=24 then a+2 else if j=23 then a+1 else index σ j:=by
    unfold τ
    rw [read (cap.down (by omega)) (cap.down (by omega)) sj,read (cap.down (by omega)) (cap.down (by omega)) sj]
  have keep (j:Nat) (hj:j≤26) (r:j≠23) (s:j≠24):index τ j=index σ j:=by
    rw [eq _ (cap.down (by omega)),ite_eq_right s,ite_eq_right r]
  refine ⟨τ,(c.cat e).cat g,⟨rfl,rfl,?_,?_,?_⟩,?_⟩
  · intro j sj m n;rw [eq j sj,ite_eq_right n,ite_eq_right m]
  · rw [eq _ (cap.down (by omega)),ite_eq_right (by decide),ite_eq_left rfl]
  · rw [eq _ (cap.down (by omega)),ite_eq_left rfl]
  constructor <;>rw [keep _ (by decide) (by decide) (by decide)]
  all_goals first | exact p.hdr | exact p.endAt | exact p.backup | exact p.here | exact p.cap

structure Recovered (σ τ δ:State b f) (a:Nat):Prop where
  data:τ.data=σ.data
  output:τ.out=σ.out
  same:∀j,Small b j→j≠a+1→j≠a+2→index τ j=index σ j
  side:index τ (a+1)=index δ (a+1)
  id:index τ (a+2)=index δ (a+2)

theorem recover (L:Lines b pc (code pc) prog) (p:At σ a y z N) (due:Due σ δ a y z N)
    (h:index σ 23=a+1) (t:index σ 24=a+2) (lo:27≤a) (cap:Small b (a+3)):
    ∃τ q,Go C I prog pc 5 8 σ τ H H q ∧ q≤3 ∧ Recovered σ τ δ a ∧ At τ a y z N ∧ index τ 24=a+2:=by
  have e:=test (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=5) (t:=8)
    (dst:=.ptr 24) (src:=.reg 25) L ⟨by decide,rfl⟩ (deref t) p.cap
  obtain ⟨s,u⟩:=due
  by_cases m:index σ (a+2)≤N+1
  · rw [ite_eq_left m] at e s u
    exact ⟨σ,1,e,by decide,⟨rfl,rfl,fun _ _ _ _=>rfl,s,u⟩,p,t⟩
  rw [ite_eq_right m] at e s u
  let A:=wr σ (a+1) (index σ y)
  let τ:=wr A (a+2) z
  have ea (j:Nat) (sj:Small b j):index A j=if j=a+1 then index σ y else index σ j:=
    read (cap.down (by omega)) (σ.ix (idx b y)).isLt sj
  have et (j:Nat) (sj:Small b j):index τ j=if j=a+2 then z else index A j:=
    read (cap.down (by omega)) (u.symm ▸ (show Small b (index δ (a+2)) from (δ.ix (idx b (a+2))).isLt)) sj
  have keep (j:Nat) (sj:Small b j) (u:j≠a+1) (v:j≠a+2):index τ j=index σ j:=by
    rw [et j sj,ite_eq_right v,ea j sj,ite_eq_right u]
  have low (j:Nat) (hj:j≤26):index τ j=index σ j:=keep _ (cap.down (by omega)) (by omega) (by omega)
  have ea₀:index A 24=a+2:=by rw [ea _ (cap.down (by omega)),ite_eq_right (by omega),t]
  have ea₁:index A 22=z:=by rw [ea _ (cap.down (by omega)),ite_eq_right (by omega),p.here]
  have m₁:Go C I prog pc 6 7 σ A H H 1:=
    move (a:=6) (dst:=.ptr 23) (src:=.ptr 21) L ⟨by decide,rfl⟩ (ptr h) (deref p.backup)
  have m₂:Go C I prog pc 7 8 A τ H H 1:=
    move (a:=7) (dst:=.ptr 24) (src:=.reg 22) L ⟨by decide,rfl⟩ (ptr ea₀) ea₁
  refine ⟨τ,3,(e.cat m₁).cat m₂,by decide,⟨rfl,rfl,keep,?_,?_⟩,?_,(low 24 (by decide)).trans t⟩
  · rw [et _ (cap.down (by omega)),ite_eq_right (by omega),ea _ (cap.down (by omega)),ite_eq_left rfl,s]
  · rw [et _ (cap.down (by omega)),ite_eq_left rfl,u]
  constructor <;>rw [low _ (by decide)]
  all_goals first | exact p.hdr | exact p.endAt | exact p.backup | exact p.here | exact p.cap
#print axioms recover
end WordRAM.Native.Low32.Deck.Back
