import WordGiftLift
import WordGiftClean
import WordGiftVisit
import WordGaugeHigh

namespace WordRAM.Native.Consult.Cross
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k D ret top i j hit miss emptyPc m d u A R w addr base : Nat}
  {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Sheet F P} {name : Nat → Nat} {sc : Scalars P} {T : TensorBlocks.Table}
  {h : Enabled T sc inp s} {role : Role} {o vv : Nat → Int}
  {xs : List Cell} {owner : Cell → Nat} {dec : Coord → Option Nat}
  {M : Nat → Int} {V : Store}





open Low32 Low32.Chrono Low32.Chrono.Tint
open WordWide (lit)
open ParityUnits ParitySenderTrack ParityGrowthFork
variable {A₀ : Desk F P} {N t : Nat} {Y : Mem b} {ρ : Env b} {B₀ : Reg}

open WordBootGate (ownEnv captureAt)
open WordBootAuxCPU (atPC)
open WordBootWeightInit (litAt)
open FieldCPU.Gift.Restore (Keeps)
open StencilPort (header)
variable {I : InputROM b f} {p q : Nat}

def sameKey : Expr :=
  .test (.add (above .inner) (.mul (.reg .scale) (above .outer))) .zero (.reg .labels)

def forkAt (T : TensorBlocks.Table) (q : Nat) : List Code :=
  [.lit .scale (-1),.lit .labels 1,.capture .terms (.reg (header T)),.branch sameKey .zero q]

theorem compare (v : A₀.LiveState sc) (hp : A₀.s.g.role i=.plus)
    (hq : A₀.s.g.role j=.plus) (inside : ∀j∈A₀.shelf.axes,j<N)
    (live : Relay.Live Y N A₀.s) (tr : tracks Y 0 N (number A₀))
    (s : Const ρ) (len : atReg ρ .terms N) (space : Small b (N+1))
    (left : atReg ρ .inner (A₀.s.g.block i)) (right : atReg ρ .outer (A₀.s.g.block j)) :
    ∃t,Eval Y ρ sameKey (if A₀.ancestorAt i=A₀.ancestorAt j then 0 else 1) t ∧ t≤180*N+33:=by
  obtain ⟨a,m,am,si⟩:=ancestor v hp inside live tr s len space (.inl rfl) left
  obtain ⟨d,w,dm,sj⟩:=ancestor v hq inside live tr s len space (.inr rfl) right
  have r:=Eval.mul (var_read s.neg) w (by unfold Fits;unfold Small at sj;omega)
  have e:=Eval.add m r (by unfold Fits;unfold Small at si sj;omega)
  unfold sameKey
  split
  · rw [show ((A₀.ancestorAt i+1:Nat):Int)+(-1)*((A₀.ancestorAt j+1:Nat):Int)=0 by omega] at e
    exact ⟨_,.yes e .zero,by omega⟩
  exact ⟨_,.no e (by omega) (var_read s.one),by omega⟩

theorem fork (en : Enabled T sc inp s)
    (rows : tracks H.main 0 (physical inp.n) (number s.line.desk))
    (live : Relay.Live H.main (physical inp.n) s.line.desk.s)
    (pins : Roots H s s.line.desk.meet)
    (hit : s.line.desk.meet=some (i,j))
    (loc : Lines b p (forkAt T q) prog)
    (pos : σ.pc.val=p) (addr : index σ (header T)=physical inp.n)
    (space : Small b (physical inp.n+1)) (room : Small b 66) :
    ∃G t,Run C I prog ⟨σ,H⟩
      (.step (atPC σ G (if s.line.desk.ancestorAt i=s.line.desk.ancestorAt j then q else p+4))) t ∧
      t≤180*physical inp.n+43 ∧ Keeps H G ∧ Roots G s s.line.desk.meet :=by
  let A:=WordBootGate.save H .scale (-1)
  let B:=WordBootGate.save A .labels 1
  let G:=WordBootGate.save B .terms (physical inp.n)
  have cap : Small b (p+4):=loc.cap
  have a : Fits b (-1):=room.down (show (-1:Int).natAbs≤66 by decide)
  have d : Fits b 1:=room.down (show (1:Int).natAbs≤66 by decide)
  have t₀:=litAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.scale)
    (cap.down (show p≤p+4 by omega)) (loc.line 0 (by change 0<4;decide)) a
  have t₁:=litAt (C:=C) (I:=I) (σ:=σ) (H:=A) (dst:=.labels)
    (cap.down (show p+1≤p+4 by omega)) (loc.line 1 (by change 1<4;decide)) d
  have t₂:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=B) (dst:=.terms) (a:=.reg (header T))
    (cap.down (show p+2≤p+4 by omega)) (loc.line 2 (by change 2<4;decide))
  rw [show labelAt σ (.reg (header T))=physical inp.n from addr] at t₂
  have z : Const G.env:=⟨ownEnv A .labels d,ownEnv H .scale a,room⟩
  have n : atReg G.env .terms (physical inp.n):=ownEnv B .terms (nat_fits (space.down (by omega)))
  have v:=en.reached.authorized.1.state.mounted.st.armed.ready.live
  obtain ⟨_,hp,hq⟩:=(v.found hit).1
  have k:= (WordOrbit.Packed.high en.legal en.reached).2
  obtain ⟨l,r⟩:=pins _ _ hit
  obtain ⟨t,e,le⟩:=compare v hp hq k live rows z n space l r
  let eq:=s.line.desk.ancestorAt i=s.line.desk.ancestorAt j
  have ok:=cap.down (show p+3≤p+4 by omega)
  have y : Tick C I prog (atPC σ G (p+3))
      (chosen (Ordinary.go σ (p+3)) G (if eq then 0 else 1) 0 q) (t+1+4):=by
    unfold Tick Native.fetch atPC
    change Do C I (Ordinary.go σ (p+3)) G (prog.getD (idx b (p+3)).val _) _ _
    rw [idx_eq ok,loc.line 3 (by change 3<4;decide)]
    exact .branch e .zero
  have start : atPC σ H p=⟨σ,H⟩:=by
    rw [←pos]
    simp only [atPC,Ordinary.go,show idx b σ.pc.val=σ.pc from Fin.ext (idx_eq σ.pc.isLt)]
  have choose : chosen (Ordinary.go σ (p+3)) G (if eq then 0 else 1) 0 q =
      .step (atPC σ G (if eq then q else p+4)):=by
    unfold chosen atPC next Ordinary.go
    rw [idx_eq ok]
    by_cases h:eq
    · rw [ite_eq_left h,ite_eq_left (by decide),ite_eq_left h]
    · rw [ite_eq_right h,ite_eq_right (by decide),ite_eq_right h]
  rw [choose] at y
  rw [←start]
  exact ⟨G,_,.more t₀ (.more t₁ (.more t₂ (.one y))),by omega,⟨rfl,rfl,rfl,rfl⟩,pins⟩

#print axioms fork
end WordRAM.Native.Consult.Cross
