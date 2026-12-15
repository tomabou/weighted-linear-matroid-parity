import WordFieldDeckAdvance
import WordFieldDeckLaunch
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

variable {δ:State b f} {p:Nat}

theorem launch (pr:Given δ U D N s name) (res:Result δ τ D N p s name)
    (start:index σ 17=D+11*N) (count:index σ 19=N) (backup:index σ 21=D+59*N)
    (side:∀i<N,index σ (address D N i+1)=index τ (address D N i+1))
    (id:∀i<N,index σ (address D N i+2)=index τ (address D N i+2))
    (saved:∀i<N,index σ (D+59*N+i)=index τ (D+59*N+i)):
    Ready σ δ D N:=by
  refine ⟨pr.low,pr.extent,start,count,backup,?_⟩
  intro i m
  constructor <;>rw [id _ m]
  · rw [side _ m,saved _ m]
    by_cases v:Pane.live s name i
    · obtain ⟨j,e,rfl⟩:=v
      obtain ⟨_,h,t⟩:=res.live j e
      rw [h,ite_eq_right (by omega),t]
    rw [(res.absent i m v).2,pr.absent i m v,ite_eq_left (Nat.le_refl _),(res.absent i m v).1]
  by_cases v:Pane.live s name i
  · obtain ⟨j,e,rfl⟩:=v
    rw [(res.live j e).2.1,ite_eq_right (by omega),(pr.ready j e).2.2]
  rw [(res.absent i m v).2,pr.absent i m v,ite_eq_left (Nat.le_refl _)]

theorem loop (L:Lines b pc (code pc) prog) (r:Ready σ δ D N) (lt:z≤N):
    ∃τ q,Go C I prog pc 0 2 σ τ H H q ∧ q≤2+10*z ∧ Settled σ τ δ D N z ∧ At τ (address D N z) (D+59*N+z) z N:=by
  have low:=r.low;have cap:=r.span
  induction z with
  | zero=>
    let A:=wr σ 22 0
    let τ:=wr A 25 (N+1)
    have e (j:Nat) (sj:Small b j):index A j=if j=22 then 0 else index σ j:=read (cap.down (by omega)) small_zero sj
    have t (j:Nat) (sj:Small b j):index τ j=if j=25 then N+1 else index A j:=
      read (cap.down (by omega)) (cap.down (by omega)) sj
    have c:index A 19=N:=by rw [e _ (cap.down (by omega)),ite_eq_right (by decide),r.count]
    have u:Go C I prog pc 0 1 σ A H H 1:=konst (a:=0) (dst:=.reg 22) (j:=22) L ⟨by decide,rfl⟩ rfl
    have v:Go C I prog pc 1 2 A τ H H 1:=inc (a:=1) (dst:=.reg 25) (src:=.reg 19) (j:=25) L ⟨by decide,rfl⟩ rfl c
    refine ⟨τ,2,u.cat v,by decide,⟨rfl,rfl,?_,fun i m=>by omega,fun i m=>by omega,fun i m=>by omega⟩,?_⟩
    · intro j sj a _
      unfold away at a
      rw [t j sj,ite_eq_right (by omega),e j sj,ite_eq_right (by omega)]
    constructor <;>rw [t _ (cap.down (by omega)),e _ (cap.down (by omega))] <;>
      (repeat first | rfl | exact r.start | exact r.count | exact r.backup | rw [ite_eq_left rfl] | rw [ite_eq_right (by decide)])
  | succ z ih=>
    obtain ⟨τ,q,g,cost,f,h⟩:=ih (by omega)
    obtain ⟨υ,u,t,k⟩:=enter (C:=C) (I:=I) (H:=H) L h
      (by unfold address;omega) (cap.down (by unfold address;omega)) lt
    have prior (j:Nat) (small:j≤D+60*N) (lo:D+11*N+3*z≤j):index υ j=index σ j:=
      (t.same j (cap.down small) (by omega) (by omega)).trans (f.same _ (cap.down small) (.inr (by omega)) (.inr lo))
    have due:Due υ δ (address D N z) (D+59*N+z) z N:=by
      have e:=prior (address D N z+2) (by unfold address;omega) (by unfold address;omega)
      constructor
      · rw [e,prior (address D N z+1) (by unfold address;omega) (by unfold address;omega),
          prior (D+59*N+z) (by omega) (by omega)];exact (r.due z lt).side
      rw [e];exact (r.due z lt).id
    obtain ⟨β,l,a,b,v,w,cur⟩:=recover (C:=C) (I:=I) (H:=H) L k due t.here t.tail
      (by unfold address;omega) (cap.down (by unfold address;omega))
    obtain ⟨γ,c,d,e⟩:=advance (C:=C) (I:=I) (H:=H) L w cur
      (by unfold address;omega) (by unfold address;omega) (cap.down (by omega)) lt
    refine ⟨γ,_,((g.cat u).cat a).cat c,by omega,f.nextStep r lt t v d,?_⟩
    rw [show address D N (z+1)=address D N z+3 by unfold address;omega,←Nat.add_assoc]
    exact e

theorem restore (L:Lines b pc (code pc) prog) (r:Ready σ δ D N) :
    ∃τ q,Run C I prog (atPC σ H pc) (.step (atPC τ H (pc+12))) q ∧ q≤3+10*N ∧
      Settled σ τ δ D N N ∧ At τ (D+14*N) (D+60*N) N N:=by
  obtain ⟨τ,q,g,cost,f,h⟩:=loop (C:=C) (I:=I) (H:=H) L r (Nat.le_refl _)
  have stop:=test (C:=C) (I:=I) (σ:=τ) (H:=H) (a:=2) (t:=12) (dst:=.reg 19) (src:=.reg 22)
    L ⟨by decide,rfl⟩ h.endAt h.here
  rw [ite_eq_left (Nat.le_refl _)] at stop
  refine ⟨τ,_,g.cat stop,by omega,f,?_⟩
  rw [show address D N N=D+14*N by unfold address;omega,show D+59*N+N=D+60*N by omega] at h
  exact h

#print axioms launch
#print axioms restore
end WordRAM.Native.Low32.Deck.Back
