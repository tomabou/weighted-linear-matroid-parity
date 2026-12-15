import WordGrowColdFlags
import WordGrowColdReady
import WordGaugeBitmapRise
import WordRepackFirst
namespace WordRAM.Native.Consult.Track.ColdRows
open Low32 Low32.Chrono Low32.Chrono.Tint
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

open Ordinary WordRelative.Source WordOrbit.Stamp.Color
open Low32.Salary.Opening (free dirAt)
open PortBill (physical)
open Consult.Track.Flow (Flags)
open Flow.Fuse.Counter (Numbers)
open Native.Birth (shift)
open WordOrbit.Address (axes)
open WordBootPrimaryCPU (diff diff_eval)
open WordBootGate (ownEnv)
open WordBootAuxCPU (atPC)
open WordBootWeightAbs (compAt)
open FieldCPU.Repair.Reseat (At)
variable {T:TensorBlocks.Table} {ok:Good T sc u (boot T sc u)}
  {K:Nat} {L:Nat→Int} {D₀:Nat→Nat} {B H G J Z:File b} {Y:Mem b}
  {f₀:Nat} {codec:Codec F f₀} {I:InputROM b f₀} {σ:State b f₀} {prog:List Code}

/-- Persistent cut and sparse coefficient metadata after the cold signed pass. -/
structure Signed (ok:Good T sc u (boot T sc u)) (L:Nat→Int) (K:Nat) (G:File b):Prop where
  first:Native.Birth.First ok L K G
  cash:Salary.Cash.Live sc G.main (grand u) (free u) (seed ok).x (dirAt u)
  dir:Repack.Active.Directory G.main (fun i=>Native.Birth.shift (grand u)+grand u+i) (seed ok).x.line.desk.shelf.axes
    (Native.Birth.shift (grand u)+grand u+span u)
  flags:Flags G.main (physical u.n) (seed ok).x.line.desk
  marker:Marker.Stored G.main (seed ok).x.line
  present:Present G.main (physical u.n) (axes (seed ok).x)
  journal:Salary.Roster.Journal.Placed G.main (seed ok).x
  nums:Numbers G.main (seed ok).x (span u)

structure Link (h z:Mem b):Prop where
  gr:∀p,Small b p→p≠13→p≠14→∀j k,get z .gram p j k=get h .gram p j k
  key:∀i,Small b (i+1)→get z .gram 13 (i+1) 0=get h .gram 13 (i+1) 0
  other:∀t,t≠.gram→z t=h t

theorem link (f:Flow.Fuse.Counter.Frame h old) (e:Preserved old out) (s:Small b 66):Link h out:=by
  refine ⟨fun l sl a c i j=>(e.gr l sl c _ _).trans
      (f.same _ _ _ (.inl (by rw [idx_eq sl];exact a))),?_,
      fun k sk=>(e.other k sk).trans (f.other k sk)⟩
  intro i _si
  exact (e.gr 13 (s.down (by decide)) (by decide) _ _).trans
    (f.same _ _ _ (.inr (.inr (.inl (by rw [idx_eq small_zero];decide)))))

theorem Link.has (a:Link h out) {X:ParityPrice.Lex P} (p:Has sc h n i X):
    Has sc out n i X:=by
  obtain ⟨α,r,d⟩:=p.present
  exact ⟨α,⟨r.addr,fun _ m=>(a.gr 0 small_zero (by decide) (by decide) _ _).trans (r.read _ m),r.bound⟩,d⟩

theorem Link.cash (a:Link h out) (big:Small b 66)
    (v:Salary.Cash.Live sc h n j x D₀):
    Salary.Cash.Live sc out n j x D₀:=
  ⟨⟨fun i hi=>⟨(v.ready.1 i hi).1,a.has (v.ready.1 i hi).2⟩,v.ready.2.1,a.has v.ready.2.2⟩,
   fun i hi=>(a.gr 10 (big.down (by decide)) (by decide) (by decide) _ _).trans (v.alias _ hi)⟩

theorem Link.dir (a:Link h out) {xs:List Nat}
    (v:Repack.Active.Directory h D₀ xs n):Repack.Active.Directory out D₀ xs n:=
  ⟨v.zero,v.addr,fun i m=>(a.key i (v.addr _ m)).trans (v.row _ m),v.bound⟩

theorem Link.flags (a:Link h out) (s:Small b 66) {A:Desk F P} (v:Flags h N A):Flags out N A:=by
  have p:=a.gr 8 (s.down (by decide)) (by decide) (by decide)
  refine ⟨fun i mi=>(p 0 _).trans (v.rows i mi),⟨?_,?_,v.active.room⟩,?_,
    Flow.liftRole v.role (fun j _ _=>p j)⟩
  · intro i mi;rw [p 4];exact v.active.toTable i mi
  · intro i mi;unfold Relay.parent Relay.key;rw [p 4]
    exact v.active.valid i mi
  intro i mi;unfold Entry.view;rw [p 19];exact v.gate i mi

theorem basis (v:Native.Birth.First ok L K H):
    Native.Birth.Live H (grand u) (Native.Birth.shift (grand u)) (span u):=by
  obtain ⟨_,_,D,y,prog,M,V,scJ,uJ,ini,started,build,slots⟩:=v
  have z:=build.ready
  rw [uJ] at z
  exact z

theorem Link.first (a:Link H.main G.main) (aux:G.aux=H.aux)
    (br:G.env .blocks=H.env .blocks) (bw:G.env .width=H.env .width)
    (ready:Native.Birth.First ok L K H) (fresh:Native.Birth.Live G (grand u) (Native.Birth.shift (grand u)) (span u)):
    Native.Birth.First ok L K G:=by
  obtain ⟨low,rich,W,y,prog,M,V,scJ,uJ,ini,started,build,slots⟩:=ready
  have sr:=build.ready.fixed.space
  have r5:=a.gr 5 (sr.down (by decide)) (by decide) (by decide)
  have r6:=a.gr 6 (sr.down (by decide)) (by decide) (by decide)
  have dig:=a.other .digit (by decide)
  refine ⟨⟨fun i hi=>⟨(low.base _ hi).1,a.has (low.base _ hi).2⟩,low.zero.1,a.has low.zero.2⟩,
    ?_,W,y,prog,M,V,scJ,uJ,ini,started,?_,slots⟩
  · obtain ⟨J',v,c,o₁,o₂,o₃,o₄,md⟩:=rich
    refine ⟨J',v,c,o₁,o₂,o₃,o₄,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intros
    · rw [r5];apply md.coord;assumption
    · rw [r5];apply md.buddy;assumption
    · rw [r5];apply md.direct;assumption
    · rw [r5];apply md.indirect;assumption
    · rw [r5];apply md.swing;assumption
    · rw [r6];exact md.line
    · rw [r6];exact md.top
    · rw [r6];exact md.mate
  refine ⟨⟨by unfold atReg;rw [br];exact build.table.br,by unfold atReg;rw [bw];exact build.table.bw,?_,?_,build.table.norm,build.table.size⟩,
      build.supply,?_,build.rows⟩
  · rw [aux];exact build.table.aux
  · intro i hi;unfold get;rw [dig];exact build.table.main _ hi
  rw [uJ];exact fresh

def outerExpr:=Expr.add (diff .hit .inner) (diff .labels .old)

theorem outerEval (c:Const H.env) (hit:atReg H.env .hit (k+n+i:Nat))
    (inner:atReg H.env .inner n) (old:atReg H.env .old (i+1:Nat)):
    Eval H.main H.env outerExpr k 11:=by
  have f : Fits b ((H.env .hit).val-(H.env .inner).val):=by
    rw [show (H.env .hit).val=(k+n+i:Nat) from hit,show (H.env .inner).val=(n:Int) from inner]
    rw [show (((k+n+i:Nat):Int)-n)=↑(k+i:Nat) by omega]
    exact nat_fits (hit.small.down (by omega))
  have g : Fits b ((H.env .labels).val-(H.env .old).val):=by
    rw [show (H.env .labels).val=1 from c.one,show (H.env .old).val=(i+1:Nat) from old]
    rw [show (1:Int)-(i+1:Nat)=-(i:Int) by omega]
    simp only [Fits,Int.natAbs_neg]
    exact nat_fits (old.small.down (by omega))
  have l:=diff_eval H.main H.env .hit .inner c.neg f
  have r:=diff_eval H.main H.env .labels .old c.neg g
  have eq:((H.env .hit).val-(H.env .inner).val)+((H.env .labels).val-(H.env .old).val)=k:=by
    rw [show (H.env .hit).val=(k+n+i:Nat) from hit,show (H.env .inner).val=(n:Int) from inner,
      show (H.env .labels).val=1 from c.one,show (H.env .old).val=(i+1:Nat) from old];omega
  have fit:Fits b (k:Int):=nat_fits (hit.small.down (by omega))
  exact eq ▸ Eval.add l r (eq.symm ▸ fit)

structure Steady (H G:File b):Prop where
  aux:G.aux=H.aux
  same:∀r,r≠.ti → r≠.tj → r≠.terms → r≠.inner → r≠.outer → r≠.seen → r≠.dig → G.env r=H.env r

theorem Steady.const (a:Steady H G) (c:Const H.env):Const G.env:=by
  refine ⟨?_,?_,c.space⟩
  · unfold atReg;rw [a.same .labels (by decide) (by decide) (by decide) (by decide)
       (by decide) (by decide) (by decide)];exact c.one
  unfold atReg;rw [a.same .scale (by decide) (by decide) (by decide) (by decide)
       (by decide) (by decide) (by decide)];exact c.neg

theorem Steady.trans (a:Steady H G) (e:Steady G Z):Steady H Z:=
  ⟨e.aux.trans a.aux,fun r l v w o i j u=>(e.same r l v w o i j u).trans (a.same r l v w o i j u)⟩

theorem Steady.signed (a:Steady H G) (link:Link H.main G.main)
    (orig:Native.Birth.First ok L K H)
    (fresh:Native.Birth.Live G (grand u) (Native.Birth.shift (grand u)) (span u)):
    Native.Birth.First ok L K G:=
  link.first a.aux (a.same .blocks (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (a.same .width (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)) orig fresh

theorem restoreOuter (room:Small b p) (site:prog.getD p (.ordinary .abort)=.compute false .outer outerExpr)
    (orig:Native.Birth.Live H n k i) (s:Steady H G)
    (v:atReg G.env .inner n) (t:atReg G.env .terms n) (dig:atReg G.env .dig 0):
    ∃Z,Run codec I prog (atPC σ G p) (.step (atPC σ Z (p+1))) 13 ∧ Z.main=G.main ∧
      Steady H Z ∧ Native.Birth.Live Z n k i:=by
  have c:=s.const orig.fixed
  have hit:atReg G.env .hit (k+n+i:Nat):=by
    unfold atReg;rw [s.same .hit (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)];exact orig.next
  have old:atReg G.env .old (i+1:Nat):=by
    unfold atReg;rw [s.same .old (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)];exact orig.ix
  have blk:atReg G.env .blk 0:=by
    unfold atReg;rw [s.same .blk (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)];exact orig.blk
  have e:=outerEval c hit v old
  have step:=compAt (C:=codec) (I:=I) (σ:=σ) (H:=G) room site e orig.shift.fit
  refine ⟨WordBootGate.save G .outer k,.one step,rfl,s.trans ⟨rfl,?_⟩,
    ⟨⟨v,ownEnv _ _ orig.shift.fit,hit,old,blk,dig⟩,t,⟨c.one,c.neg,c.space⟩⟩⟩
  intro r _ _ _ _ ne _ _
  change WordRAM.bind G.env .outer _ r=_
  rw [WordRAM.bind,ite_eq_right ne]

#print axioms restoreOuter
#print axioms Link.first
end WordRAM.Native.Consult.Track.ColdRows
