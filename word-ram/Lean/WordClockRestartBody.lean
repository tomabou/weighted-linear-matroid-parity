import WordClockRestartFilm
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

def body (pc:Nat):=pull pc ++ emit paint (pc+32)
def cycleCode (pc:Nat):List Code:=
  [.ordinary (.le (.reg 19) (.reg 10) (pc+45))]++
    (body (pc+1)++[.ordinary (.jump pc)])
def rate (N:Nat):=price N+13

structure StateAt (x:Sheet F P) (σ:State b f) (D N n j:Nat):Prop where
  line:AtRow (index σ) D N j
  past:∀i<j,Sent x (index σ) D N i
  cap:Capped (index σ) n

structure Pass (σ τ:State b f) (D N:Nat):Prop where
  data:τ.data=σ.data
  out:τ.out=σ.out
  same:∀i,Small b i→free i→(i<D+11*N ∨ D+16*N≤i)→index τ i=index σ i

theorem Pass.trans (a:Pass σ τ D N) (u:Pass τ υ D N):Pass σ υ D N:=
  ⟨u.data.trans a.data,u.out.trans a.out,
   fun i si f g=>(u.same i si f g).trans (a.same i si f g)⟩

theorem stepAt (site:Lines b pc (body pc) prog) (cfg:Const H.env)
    (sm:Small b (n+11)) (lo:42≤D+11*N) (lim:D+16*N≤n) (a:Paper x N H.main)
    (m:j<N) (u:StateAt x σ D N n j):
    ∃υ G q,Run C I prog (atPC σ H pc) (.step (atPC υ G (pc+43))) q ∧ q≤price N+11 ∧
      Keep H G ∧ Pass σ υ D N ∧ StateAt x υ D N (n+11) (j+1):=by
  have wide:Small b (D+16*N):=sm.down (by omega)
  unfold body at site
  obtain ⟨v,y⟩:=Sweep.split site
  obtain ⟨τ,G,q,f,fee,h,z⟩:=runPull (C:=C) (I:=I) v cfg wide a m u.line
  obtain ⟨l,val,e⟩:=pulled u.line z cfg.space
  have bound:=capPull a m lim u.cap z
  obtain ⟨s,draw,ok⟩:=paintOK a m lo l val
  obtain ⟨υ,g,w,p,same,data,out,cap⟩:=film (C:=C) (I:=I) (H:=G)
    (pc:=pc+32) y draw (cfg.space.down (by decide)) bound sm
  have away (i:Nat) (si:Small b i) (fi:free i) (ai:apart x D N j i):index υ i=index σ i:=
    (same i si).trans ((ok.same _ fi ai).trans (e i si fi))
  refine ⟨υ,G,_,f.append w,Nat.add_le_add fee p,h,⟨data.trans z.data,out.trans z.out,?_⟩,
    ⟨?_,?_,cap⟩⟩
  · intro i si fi g
    have low:=a.under m
    exact away i si fi (by unfold apart address key order;omega)
  · exact ⟨(same 10 (cfg.space.down (by decide))).trans ok.reg.pos,
      (same 11 (cfg.space.down (by decide))).trans ok.reg.header,
      (same 12 (cfg.space.down (by decide))).trans ok.reg.list,
      (same 13 (cfg.space.down (by decide))).trans ok.reg.last,
      (same 16 (cfg.space.down (by decide))).trans ok.reg.base,
      (same 19 (cfg.space.down (by decide))).trans ok.reg.endAt⟩
  intro i r
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ r) with old|rfl
  · exact (u.past _ old).next away wide lo m old a
  exact ok.sent.transfer (fun i _ _ le=>same i (wide.down (Nat.le_of_lt le))) lo m (a.under m)

theorem loopAt (L:Lines b pc (cycleCode pc) prog) (lo:42≤D+11*N)
    (e:j+k=N) (lim:D+16*N≤n) (room:Small b (n+11*k))
    (cfg:Const H.env) (a:Paper x N H.main) (u:StateAt x σ D N n j):
    ∃τ G q,Run C I prog (atPC σ H pc) (.step (atPC τ G (pc+45))) q ∧
      q≤rate N*k+1 ∧ Keep H G ∧ Pass σ τ D N ∧ StateAt x τ D N (n+11*k) N:=by
  have cap:Small b (pc+45):=L.cap
  obtain ⟨v,l⟩:=Sweep.split (show Lines b pc
    ([.ordinary (.le (.reg 19) (.reg 10) (pc+45))]++
      (body (pc+1)++[.ordinary (.jump pc)])) prog from L)
  obtain ⟨r,o⟩:=Sweep.split l
  induction k generalizing j σ H n with
  | zero=>
    have c:=WordBootAuxCPU.leAt (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=19) (c:=10) (dest:=pc+45)
      (cap.down (show pc≤pc+45 by omega)) (v.line 0 (by change 0<1; decide))
    rw [show labelAt σ (.reg 19)=N from u.line.endAt,show labelAt σ (.reg 10)=j from u.line.pos,
      ite_eq_left (by omega)] at c
    have je:j=N:=by omega
    subst j
    exact ⟨σ,H,_,.one c,by omega,.refl _,⟨rfl,rfl,fun _ _ _ _=>rfl⟩,by simpa using u⟩
  | succ k ih=>
    have c:=WordBootAuxCPU.leAt (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=19) (c:=10) (dest:=pc+45)
      (cap.down (show pc≤pc+45 by omega)) (v.line 0 (by change 0<1; decide))
    rw [show labelAt σ (.reg 19)=N from u.line.endAt,show labelAt σ (.reg 10)=j from u.line.pos,
      ite_eq_right (by omega)] at c
    rw [Nat.mul_succ 11,show n+(11*k+11)=n+11+11*k by omega] at room ⊢
    obtain ⟨υ,J,q,t,h,keep,pass,cur⟩:=stepAt (C:=C) (I:=I) (pc:=pc+1)
      r cfg (room.down (by omega)) lo lim a (by omega) u
    have back:=WordBootAuxCPU.jumpAt (C:=C) (I:=I) (σ:=υ) (H:=J) (dest:=pc)
      (cap.down (show pc+44≤pc+45 by omega)) (o.line 0 (by change 0<1; decide))
    have a':Paper x N J.main:=keep.main.symm ▸ a
    obtain ⟨τ,G,g,w,p,h',pass',cur'⟩:=ih (j:=j+1) (by omega) (by omega) room (keep.cfg cfg) a' cur
    exact ⟨τ,G,_,.more c (t.append (.more back w)),by
      rw [Nat.mul_succ];unfold rate at *;omega,keep.trans h',pass.trans pass',cur'⟩
#print axioms loopAt

end WordRAM.Native.Pane.Restart

