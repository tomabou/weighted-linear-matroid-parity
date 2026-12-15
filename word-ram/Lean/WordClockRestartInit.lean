import WordClockRestartBody
import WordClockPrimerUtil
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

open WordAudit.Clock.Agenda.Primer (moved zeroed)
open StencilPort (header)
def init (g:Nat):=
  copy 19 1 ⋈ₛ WordAudit.Clock.Agenda.Selector.load 11 (g+5) 12 ⋈ₛ
  WordAudit.Clock.Agenda.Selector.load 16 11 3 ⋈ₛ
  WordAudit.Clock.Agenda.Selector.load 12 16 1 ⋈ₛ
  copy 13 19 ⋈ₛ inc 13 ⋈ₛ clear 10
def startCost (N:Nat):=28*N+13

theorem sizeBound (ng:22<g):peak (init g)≤g+5:=by
  have fixed:peak (WordAudit.Clock.Agenda.Selector.advance 11 12)=22:=by decide
  change max 19 (max (max (max 11 (g+5)) (peak (WordAudit.Clock.Agenda.Selector.advance 11 12))) 22)≤g+5
  omega

theorem preset (s:Slots) (ng:22<g) (num:s 1=N) (ref:s (g+5)+N=D):
    ∃t,Paint (init g) s t (startCost N) ∧ AtRow t D N 0 ∧ ∀i,free i→t i=s i:=by
  obtain ⟨t1,p1,e1,r1⟩:=moved s 19 1
  rw [num] at e1
  obtain ⟨t2,p2,e2,r2⟩:=WordAudit.Clock.Agenda.Selector.plus t1 11 (g+5) 12 (by decide) (by decide)
  rw [e1] at p2 e2
  rw [r1 (g+5) (by omega)] at e2
  obtain ⟨t3,p3,e3,r3⟩:=WordAudit.Clock.Agenda.Selector.plus t2 16 11 3 (by decide) (by decide)
  have a2: t2 19=N:=(r2 _ (by decide) (by decide)).trans e1
  rw [a2] at p3 e3
  rw [e2] at e3
  obtain ⟨t4,p4,e4,r4⟩:=WordAudit.Clock.Agenda.Selector.plus t3 12 16 1 (by decide) (by decide)
  have a3:t3 19=N:=(r3 _ (by decide) (by decide)).trans a2
  rw [a3] at p4 e4
  rw [e3] at e4
  obtain ⟨t5,p5,e5,r5⟩:=moved t4 13 19
  have a4:t4 19=N:=(r4 _ (by decide) (by decide)).trans a3
  rw [a4] at e5
  obtain ⟨t6,p6,e6,r6⟩:=nextAt t5 13
  rw [e5] at e6
  obtain ⟨t7,p7,e7,r7⟩:=zeroed t6 10
  refine ⟨t7,(p1.join (p2.join (p3.join (p4.join (p5.join (p6.join p7)))))).le
    (by unfold startCost;omega),⟨e7,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [r7 11 (by decide),r6 11 (by decide),r5 11 (by decide),r4 11 (by decide) (by decide),
      r3 11 (by decide) (by decide),e2];unfold address;omega
  · rw [r7 12 (by decide),r6 12 (by decide),r5 12 (by decide),e4];unfold order;omega
  · rw [r7 13 (by decide),e6]
  · rw [r7 16 (by decide),r6 16 (by decide),r5 16 (by decide),r4 16 (by decide) (by decide),e3];omega
  · rw [r7 19 (by decide),r6 19 (by decide),r5 19 (by decide),a4]
  intro i fi;unfold free at fi
  rw [r7 i (by omega),r6 i (by omega),r5 i (by omega),r4 i (by omega) (by omega),
    r3 i (by omega) (by omega),r2 i (by omega) (by omega),r1 i (by omega)]

def cost (N:Nat):=startCost N+(rate N*N+1)
def program (g pc:Nat):=emit (init g) pc++cycleCode (pc+width (init g))
def length (g:Nat):=width (init g)+45
theorem spanProgram (g pc:Nat):(program g pc).length=length g:=by
  rw [program,List.length_append,WordAudit.Foreign.Weave.span]
  rfl

theorem prepaid (N:Nat):startCost N+11*N≤cost N:=by
  have z:=Nat.mul_le_mul_right N (show 11≤rate N by unfold rate;omega)
  unfold cost;omega

theorem drive (site:Lines b pc (program g pc) prog)
    (ng:22<g) (gn:Small b (g+5)) (num:index σ 1=N) (base:index σ (g+5)+N=D)
    (cfg:Const H.env) (a:Paper x N H.main)
    (limit:D+16*N≤n) (lo:42≤D+11*N) (v:Capped (index σ) n) (room:Small b (n+cost N)):
    ∃τ G q,Run C I prog (atPC σ H pc) (.step (atPC τ G (pc+length g))) q ∧ q≤cost N ∧
      Keep H G ∧ Pass σ τ D N ∧ StateAt x τ D N (n+startCost N+11*N) N:=by
  unfold program at site
  obtain ⟨v₀,v₁⟩:=Sweep.split site
  rw [WordAudit.Foreign.Weave.span] at v₁
  obtain ⟨t,p,h,keep⟩:=preset (index σ) ng num base
  have funds:=prepaid N
  obtain ⟨υ,l,z,le,eq,d,o,bound⟩:=film (C:=C) (H:=H) (I:=I) v₀ p
    (gn.down (sizeBound ng)) v (room.down (by omega))
  have r:AtRow (index υ) D N 0:=
    ⟨(eq _ (cfg.space.down (by decide))).trans h.pos,(eq _ (cfg.space.down (by decide))).trans h.header,
      (eq _ (cfg.space.down (by decide))).trans h.list,(eq _ (cfg.space.down (by decide))).trans h.last,
      (eq _ (cfg.space.down (by decide))).trans h.base,(eq _ (cfg.space.down (by decide))).trans h.endAt⟩
  have pass:Pass σ υ D N:=⟨d,o,fun i si f _=>(eq i si).trans (keep _ f)⟩
  obtain ⟨τ,J,q,run,f,k,u,ok⟩:=loopAt (C:=C) (I:=I) (σ:=υ) (n:=n+startCost N)
    (j:=0) (k:=N) v₁ lo (by omega) (by omega) (room.down (by omega)) cfg a
    ⟨r,by intro i hi;omega,bound⟩
  rw [length,←Nat.add_assoc]
  exact ⟨τ,J,_,z.append run,Nat.add_le_add le f,k,pass.trans u,ok⟩
#print axioms drive

end WordRAM.Native.Pane.Restart

