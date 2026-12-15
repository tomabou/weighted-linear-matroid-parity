import WordClockRestartPaint
namespace WordRAM.Native.Pane.Restart
open Ordinary Probe Lean.Grind ParityCode ForestLine.Executable
open PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortBill (physical)
open PortController (grand)
open WordRelative.Source
open WordOrbit.Address (axes initial)
open Low32 Low32.Chrono Low32.Chrono.Tint
open Consult.Track Consult.Track.Flow
open WordBootAuxCPU (atPC)
set_option maxHeartbeats 1100000
set_option maxRecDepth 5600
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {x:Sheet F P} {sc:Scalars P} {u:Input F P} {c:Cursor sc u}
  {D N n b f i j k l pc:Nat} {T:TensorBlocks.Table} {H G J:File b} {h:Mem b}
  {σ τ υ:State b f} {C:Codec F f} {I:InputROM b f} {prog:List Code}
  {X Y:RollCode.Tape F}

open WordAudit.Foreign.Weave
variable {s t z:Slots} {g w d r:Nat}

open WordBootGate (save ownEnv captureAt)

structure Keep (H G:File b):Prop where
  main:G.main=H.main
  aux:G.aux=H.aux
  same:∀ r : Reg, r ≠ .old → r ≠ .outer → r ≠ .inner → r ≠ .terms → G.env r = H.env r

theorem Keep.refl (H:File b):Keep H H:=⟨rfl,rfl,fun _ _ _ _ _=>rfl⟩
theorem Keep.trans (a:Keep H G) (b:Keep G J):Keep H J:=
  ⟨b.main.trans a.main,b.aux.trans a.aux,fun _ l m n k=>(b.same _ l m n k).trans (a.same _ l m n k)⟩
theorem Keep.cfg (a:Keep H G) (k:Const H.env):Const G.env:=
  ⟨by unfold atReg;rw [a.same .labels (by decide) (by decide) (by decide) (by decide)];exact k.one,
   by unfold atReg;rw [a.same .scale (by decide) (by decide) (by decide) (by decide)];exact k.neg,k.space⟩

def grab:List Code:=[.capture .old (.reg 16),.capture .outer (.reg 13),.capture .inner (.reg 10)]
def pull (pc:Nat):=grab++Bank.series jobs (pc+3)
def price (N:Nat):=9+Bank.price jobs (2*N)

theorem runPull (site:Lines b pc (pull pc) prog) (cfg:Const H.env)
    (sm:Small b (D+16*N)) (a:Paper x N H.main) (m:j<N) (v:AtRow (index σ) D N j):
    ∃τ G q, Run C I prog (atPC σ H pc) (.step (atPC τ G (pc+32))) q ∧ q≤price N ∧
      Keep H G ∧ Bank.Filled σ τ (answer x D N j) jobs:=by
  have cap:Small b (pc+32):=site.cap
  unfold pull at site
  obtain ⟨p₀,p₁⟩:=Sweep.split site
  let H₁:=save H .old (D+14*N:Nat)
  let H₂:=save H₁ .outer (N+1:Nat)
  let H₃:=save H₂ .inner j
  have k:Keep H H₃:=⟨rfl,rfl,by
    intro r l m₀ n _
    simp [H₃,H₂,H₁,save,bind,l,m₀,n]⟩
  have t₁:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.old) (a:=.reg 16)
    (cap.down (show pc≤pc+32 by omega)) (p₀.line 0 (by decide))
  have t₂:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=H₁) (dst:=.outer) (a:=.reg 13)
    (cap.down (show pc+1≤pc+32 by omega)) (p₀.line 1 (by decide))
  have t₃:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=H₂) (dst:=.inner) (a:=.reg 10)
    (cap.down (show pc+2≤pc+32 by omega)) (p₀.line 2 (by decide))
  rw [show labelAt σ (.reg 16)=D+14*N from v.base] at t₁
  rw [show labelAt σ (.reg 13)=N+1 from v.last] at t₂
  rw [show labelAt σ (.reg 10)=j from v.pos] at t₃
  have q₁:atReg H₃.env .old (D+14*N:Nat):=ownEnv H .old (nat_fits (sm.down (by omega)))
  have q₂:atReg H₃.env .outer (N+1:Nat):=ownEnv H₁ .outer (nat_fits (sm.down (by omega)))
  have q₃:atReg H₃.env .inner j:=ownEnv H₂ .inner (nat_fits (sm.down (by omega)))
  have data:Paper x N H₃.main:=a
  have c₀:=k.cfg cfg
  obtain ⟨τ,J,t,go,fee,h,f⟩:=Bank.batch (σ:=σ) (C:=C) (I:=I) (H:=H₃) (G:=H₃)
    (p:=pc+3) p₁ (data.plan m c₀ q₃ q₁ q₂ sm) c₀ ⟨rfl,rfl,fun _ _=>rfl⟩ sm
    (fun _ _ _=>v.base)
  refine ⟨τ,J,_,.more t₁ (.more t₂ (.more t₃ go)),?_,k.trans ⟨h.main,h.aux,fun _ _ _ _ t=>h.same _ t⟩,f⟩
  unfold price;omega

theorem pulled (v:AtRow (index σ) D N j)
    (f:Bank.Filled σ τ (answer x D N j) jobs) (sm:Small b 66):
    AtRow (index τ) D N j ∧ Values x (index τ) D N j ∧
    ∀i,Small b i→free i→index τ i=index σ i:=by
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,⟨f.val _ (.head _),f.val _ (.tail _ (.head _)),
    f.val _ (.tail _ (.tail _ (.head _))),f.val _ (.tail _ (.tail _ (.tail _ (.head _))))⟩,?_⟩
  · exact (f.same 10 (sm.down (by decide)) (by simp [jobs])).trans v.pos
  · exact (f.same 11 (sm.down (by decide)) (by simp [jobs])).trans v.header
  · exact (f.same 12 (sm.down (by decide)) (by simp [jobs])).trans v.list
  · exact (f.same 13 (sm.down (by decide)) (by simp [jobs])).trans v.last
  · exact (f.same 16 (sm.down (by decide)) (by simp [jobs])).trans v.base
  · exact (f.same 19 (sm.down (by decide)) (by simp [jobs])).trans v.endAt
  intro i sz fi
  apply f.same i sz
  simp [jobs]; unfold free at fi;omega

#print axioms runPull
#print axioms pulled

end WordRAM.Native.Pane.Restart

