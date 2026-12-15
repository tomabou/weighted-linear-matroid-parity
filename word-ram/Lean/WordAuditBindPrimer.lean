import WordAuditEntry
import WordGaugeChildTip
import WordGaugeChildSign
import WordAuditBindBackup
import WordClockAnchorDelta
import WordAuditBindPassage
-- WordAuditBindAliases.lean
namespace WordRAM.Native.Low32.Flat.Switch
open WordWide (lit)
open Ordinary Lean.Grind Freeze
set_option maxHeartbeats 1900000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {b f i n d r j k l:Nat}
  {C:Codec F f} {I:InputROM b f} {σ:State b f} {code:List Code} {h old a y:Mem b} {ρ:Env b}
open Probe (Lines)
variable {pc q cost:Nat} {S U V:File b}

open Shuttle (link Ready)
def Finger (h:Mem b) (d w:Nat) :=
  ∃i j v:Nat,Small b (i+1) ∧ Small b (j+1) ∧ get h .gram 2 d 0=i+1 ∧ get h .gram 2 d 1=j+1 ∧
    get h .gram 8 0 (if get h .gram 7 d (i+1)=0 then i else j)=v ∧
    get h .gram 8 19 v=w

theorem named (c:Ready ρ d n) (p:Finger h d k) :
    ∃cost,Eval h ρ gate k cost ∧ cost≤120:=by
  obtain ⟨i,j,v₀,si,sj,first,last,source,line⟩:=p
  have l:Eval h ρ (link 0) (i+1:Nat) 8:=by
    rw [Int.natCast_add,Int.natCast_one,←first]
    exact .load (c.literal 2 (by decide)) (var_read c.child) zero_read
  have r:Eval h ρ (link 1) (j+1:Nat) 10:=by
    rw [Int.natCast_add,Int.natCast_one,←last]
    exact .load (c.literal 2 (by decide)) (var_read c.child) (c.literal 1 (by decide))
  have b':=Eval.load (a:=.gram) (c.literal 7 (by decide)) (var_read c.child) l
  let m:=if get h .gram 7 d (i+1)=0 then i else j
  have value:∃q,Eval h ρ bud (m+1:Nat) q ∧ q≤36:=by
    unfold m
    split
    next eq=>rw [eq] at b';exact ⟨_,.yes b' l,by decide⟩
    next eq=>exact ⟨_,.no b' eq r,by decide⟩
  obtain ⟨q,v,bound⟩:=value
  have fit:Small b m:=by unfold m;split <;> unfold Small at * <;> omega
  have code:=Eval.add v (var_read c.neg) (by
    rw [show ((m+1:Nat):Int) + -1=m by omega];exact nat_fits fit)
  rw [show ((m+1:Nat):Int) + -1=m by omega] at code
  have get₁:=Eval.load (a:=.gram) (c.literal 8 (by decide)) zero_read code
  change get h .gram 8 0 m=v₀ at source
  rw [source] at get₁
  have get₂:=Eval.load (a:=.gram) (c.literal 8 (by decide)) (c.literal 19 (by decide)) get₁
  rw [line] at get₂

  exact ⟨_,get₂,by omega⟩
end WordRAM.Native.Low32.Flat.Switch

namespace WordAudit.Anchor.Primer
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open WordWide (lit)
open WordBootAuxCPU (atPC)
open Flat Flat.Freeze
open ForestLine.Executable PortChart.Exit
open Probe (index Lines)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {b f i d n N k a z base r w:Nat}
  {C:Codec F f} {I:InputROM b f} {σ:State b f} {prog:List Code} {h:Mem b} {ρ:Env b}
  {H:File b} {pc:Nat}
def plus (e:Expr):Expr:=.add (.load .gram (lit 13) .zero (lit 3)) e

theorem sum {e:Expr} (r:Const ρ) (slot:WordRAM.get h .gram 13 0 3=base) (val:Eval h ρ e a d)
    (fit:Small b (base+a)):Eval h ρ (plus e) (base+a:Nat) (37+d):=by
  have load:Eval h ρ (.load .gram (lit 13) .zero (lit 3)) base 36:=by
    rw [←slot];exact .load (r.literal 13 (by decide)) zero_read (r.literal 3 (by decide))
  rw [Int.natCast_add,show 37+d=36+d+1 by omega]
  exact .add load val (by rw [←Int.natCast_add];exact nat_fits fit)

def aliases:List Code:=[.capture .dig (.reg 14),.capture .terms (.reg 15),
     .compute false .seen (plus Switch.gate),.compute false .old (plus Chrono.Spray.Tip.actual)]

variable {P:Type} {W:Books P}
theorem resolved (L:Lines b pc aliases prog)
    (key:index σ 14=k) (cnt:index σ 15=n) (c:Const H.env)
    (left:Switch.Finger H.main k a) (s:atReg H.env .width w)
    (first:WordRAM.get H.main .gram 2 k 0=Ingest.dir (W.link k).1)
    (last:WordRAM.get H.main .gram 2 k 1=Ingest.dir (W.link k).2)
    (member:WordRAM.get H.main .gram 7 k (Ingest.dir (W.link k).1)=Ingest.bit (W.sets k (W.link k).1))
    (slot:WordRAM.get H.main .gram 13 0 3=base)
    (ea:Small b (base+a)) (ez:Small b (base+W.tip k)):
    ∃Y q,passage C I σ prog pc 0 4 H Y q ∧ q≤244 ∧
      Y.main=H.main ∧ Y.aux=H.aux ∧ Const Y.env ∧ atReg Y.env .dig k ∧
      atReg Y.env .terms n ∧ atReg Y.env .seen (base+a:Nat) ∧ atReg Y.env .old (base+W.tip k:Nat) ∧
      Y.env .blocks=H.env .blocks ∧ Y.env .width=H.env .width:=by
  let A:=setReg H .dig k
  let B:=setReg A .terms n
  have first₀:passage C I σ prog pc 0 1 H A 3:=Shuttle.grab L ⟨by decide,rfl⟩ key
  have first₁:passage C I σ prog pc 1 2 A B 3:=Shuttle.grab L ⟨by decide,rfl⟩ cnt
  have dig:atReg A.env .dig k:=one_bound (key ▸ (σ.ix (idx b 14)).isLt)
  have terms:atReg B.env .terms n:=one_bound (cnt ▸ (σ.ix (idx b 15)).isLt)
  have bc:Const B.env:=⟨c.one,c.neg,c.space⟩
  have setup:Shuttle.Ready B.env k w:=⟨bc,dig,s⟩
  obtain ⟨p,e,le⟩:=Switch.named setup left
  have read:=sum bc slot e ea
  let D:=setReg B .seen (base+a:Nat)
  have first₂:passage C I σ prog pc 2 3 B D (37+p+2):=
    Shuttle.pass (op:=.compute false .seen (plus Switch.gate)) L ⟨by decide,rfl⟩ (Do.compute read read.fits)
  have dc:Const D.env:=⟨c.one,c.neg,c.space⟩
  obtain ⟨q,t,lt⟩:=Chrono.Spray.Tip.locate dc (show atReg D.env .dig k from dig) first last member ez
  have read₂:=sum dc slot t ez
  let E:=setReg D .old (base+W.tip k:Nat)
  have first₃:passage C I σ prog pc 3 4 D E (37+q+2):=
    Shuttle.pass (op:=.compute false .old (plus Chrono.Spray.Tip.actual)) L ⟨by decide,rfl⟩ (Do.compute read₂ read₂.fits)
  exact ⟨E,_,((first₀.andThen first₁).andThen first₂).andThen first₃,by omega,
    rfl,rfl,⟨c.one,c.neg,c.space⟩,dig,terms,(show atReg D.env .seen (base+a:Nat) from one_bound ea),
    one_bound ez,rfl,rfl⟩

#print axioms resolved
end WordAudit.Anchor.Primer
-- WordAuditBindStint.lean
namespace WordAudit.Anchor.Primer
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open WordWide (lit)
open WordBootAuxCPU (atPC)
open Flat Flat.Freeze
open ForestLine.Executable PortChart.Exit
open Probe (index Lines)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {b f i d n N k a z base r w:Nat}
  {C:Codec F f} {I:InputROM b f} {σ:State b f} {prog:List Code} {h:Mem b} {ρ:Env b}
  {H:File b} {pc:Nat}

open Salary.Gather
variable {V:Store} {M:Nat→Int} {m K:Nat}

def metric (i:Nat):Expr:=.load .gram (lit 29) .zero (lit i)
def tune:List Code:=[.lit .labels 1,.lit .scale (-1),.lit .old 2,.lit .outer 3,
    .capture .terms (.reg 15),.compute false .blocks (metric 0),.compute false .width (metric 1)]

theorem registers (L:Lines b pc tune prog) (wide:Small b 66) (cnt:index σ 15=n)
    (sr:WordRAM.get H.main .gram 29 0 0=r) (sw:WordRAM.get H.main .gram 29 0 1=w):
    ∃Y,passage C I σ prog pc 0 7 H Y 137 ∧ Y.main=H.main ∧ Y.aux=H.aux ∧
      Setup Y.env 2 3 r w ∧ atReg Y.env .terms n:=by
  let A:=setReg H .labels 1
  let B:=setReg A .scale (-1)
  let D:=setReg B .old 2
  let E:=setReg D .outer 3
  let G:=setReg E .terms n
  let J:=setReg G .blocks r
  let Y:=setReg J .width w
  have one:Small b 1:=wide.down (by decide)
  have q₀:passage C I σ prog pc 0 1 H A 1:=
    Shuttle.pass (op:=.lit .labels 1) L ⟨by decide,rfl⟩ (Do.lit _ one)
  have q₁:passage C I σ prog pc 1 2 A B 1:=
    Shuttle.pass (op:=.lit .scale (-1)) L ⟨by decide,rfl⟩ (Do.lit _ one)
  have q₂:passage C I σ prog pc 2 3 B D 1:=
    Shuttle.pass (op:=.lit .old 2) L ⟨by decide,rfl⟩ (Do.lit _ (wide.down (by decide:2≤66)))
  have q₃:passage C I σ prog pc 3 4 D E 1:=
    Shuttle.pass (op:=.lit .outer 3) L ⟨by decide,rfl⟩ (Do.lit _ (wide.down (by decide:3≤66)))
  have q₄:passage C I σ prog pc 4 5 E G 3:=Shuttle.grab L ⟨by decide,rfl⟩ cnt
  have tag:atReg A.env .labels (1:Nat):=one_bound one
  have neg:atReg B.env .scale (-1):=by
    have f:Fits b (-1):=one
    simp [B,setReg,WordRAM.bind,atReg,decode f]
  have ready:Const G.env:=⟨tag,neg,wide⟩
  have blk:Eval H.main G.env (metric 0) r 62:=by
    rw [←sr];exact .load (ready.literal 29 (by decide)) zero_read zero_read
  have q₅:passage C I σ prog pc 5 6 G J 64:=
    Shuttle.pass (op:=.compute false .blocks (metric 0)) L ⟨by decide,rfl⟩ (Do.compute blk blk.fits)
  have ready':Const J.env:=⟨tag,neg,wide⟩
  have wid:Eval H.main J.env (metric 1) w 64:=by
    rw [←sw];exact .load (ready'.literal 29 (by decide)) zero_read (ready'.literal 1 (by decide))
  have q₆:passage C I σ prog pc 6 7 J Y 66:=
    Shuttle.pass (op:=.compute false .width (metric 1)) L ⟨by decide,rfl⟩ (Do.compute wid wid.fits)
  have a:atReg D.env .old (2:Nat):=one_bound (wide.down (by decide))
  have z:atReg E.env .outer (3:Nat):=one_bound (wide.down (by decide))
  have br:atReg J.env .blocks r:=one_bound (show Small b r from blk.fits)
  have bw:atReg Y.env .width w:=one_bound (show Small b w from wid.fits)
  have tr:atReg G.env .terms n:=one_bound (cnt ▸ (σ.ix (idx b 15)).isLt)
  exact ⟨Y,(((((q₀.andThen q₁).andThen q₂).andThen q₃).andThen q₄).andThen q₅).andThen q₆,
    rfl,rfl,⟨⟨tag,neg,wide⟩,a,z,br,bw⟩,tr⟩

def drawing (pc:Nat):List Code:=tune++Chart.chart (pc+7)
theorem draw (L:Lines b pc (drawing pc) prog) (wide:Small b 66) (cnt:index σ 15=n)
    (sr:WordRAM.get H.main .gram 29 0 0=r) (sw:WordRAM.get H.main .gram 29 0 1=w)
    (pos:0<w) (room:Small b (n+1)) (fit:n≤r*w):
    ∃Y,Run C I prog (atPC σ H pc) (.step (atPC σ Y (pc+17))) (146+48*n) ∧
      Y.main=H.main ∧ Setup Y.env 2 3 r w ∧ Chart.Done H.aux Y.aux n r w 0:=by
  unfold drawing at L
  obtain ⟨l,u⟩:=WordAudit.Foreign.Notify.segments L
  obtain ⟨B,run,e,eq,s,d⟩:=registers (C:=C) (I:=I) l wide cnt sr sw
  have site:Chart.Site prog (pc+7):=by
    intro i m; exact u.line i m
  obtain ⟨Y,path,data,same,ok⟩:=Chart.load (C:=C) (I:=I) (σ:=σ) site u.cap room pos s d fit
  rw [show 146+48*n=137+(9+48*n) by omega]
  exact ⟨Y,run.append path,same.trans e,ok,eq ▸ data⟩

#print axioms draw
end WordAudit.Anchor.Primer
-- WordAuditBindInitial.lean
namespace WordAudit.Anchor.Primer
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open WordWide (lit)
open WordBootAuxCPU (atPC)
open Flat Flat.Freeze
open ForestLine.Executable PortChart.Exit
open Probe (index Lines)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {b f i d n N k a z base r w:Nat}
  {C:Codec F f} {I:InputROM b f} {σ:State b f} {prog:List Code} {h:Mem b} {ρ:Env b}
  {H:File b} {pc:Nat}

open Salary.Gather
variable {V:Store} {M:Nat→Int} {m K:Nat}
variable {P:Type} {W:Books P} {f₀:Nat→Int}
structure Loaded (H:File b) (W:Books P) (k a base n r w:Nat)
    (V:Store) (m:Nat) (f₀:Nat→Int):Prop where
  sr:WordRAM.get H.main .gram 29 0 0=r
  sw:WordRAM.get H.main .gram 29 0 1=w
  left:Switch.Finger H.main k a
  first:WordRAM.get H.main .gram 2 k 0=Ingest.dir (W.link k).1
  last:WordRAM.get H.main .gram 2 k 1=Ingest.dir (W.link k).2
  member:WordRAM.get H.main .gram 7 k (Ingest.dir (W.link k).1)=Ingest.bit (W.sets k (W.link k).1)
  slot:WordRAM.get H.main .gram 13 0 3=base
  capacity:Small b m
  ea:base+a<m
  ez:base+W.tip k<m
  table:WordRAM.Table H.aux V m r w
  pos:0<w
  room:Small b (2*n)
  fit:n≤r*w
  eq:∀q,V (base+a) q - V (base+W.tip k) q=Native.fill (desc w n) (fun i=>2*f₀ i) q
  norm:∀i d,(V i d).natAbs≤16
  bounds:∀i<n,-2≤f₀ i ∧ f₀ i≤2

structure Armed (H:File b) (V:Store) (n m r w k:Nat) (f₀:Nat→Int):Prop where
  table:WordRAM.Table H.aux V m r w
  chart:Delta.Chart H.aux n r w
  paid:∀d<n,WordRAM.get H.aux .coeff d 6 0=f₀ d
  c:Const H.env
  ct:atReg H.env .terms n
  parent:atReg H.env .dig k

def start (pc:Nat):List Code:=drawing pc++(aliases++Delta.code)

theorem initial (L:Lines b pc (start pc) prog) (wide:Small b 66) (cnt:index σ 15=n)
    (key:index σ 14=k) (p:Loaded H W k a base n r w V m f₀):
    ∃Y q,Run C I prog (atPC σ H pc) (.step (atPC σ Y (pc+22))) q ∧ q≤395+116*n ∧
      Y.main=H.main ∧ Armed Y V n m r w k f₀:=by
  unfold start at L
  obtain ⟨l,mid⟩:=Foreign.Notify.segments L
  obtain ⟨u,top⟩:=Foreign.Notify.segments mid
  have small:Small b (n+1):=by
    by_cases hn:0<n
    · exact p.room.down (by omega)
    exact wide.down (by omega)
  obtain ⟨B,path,e,s,done⟩:=draw (C:=C) (I:=I) l wide cnt p.sr p.sw p.pos small p.fit
  obtain ⟨A,q,more,fee,main,aux,c,dig,ct,en,tip,_,_⟩:=
    resolved (H:=B) (C:=C) (I:=I) (W:=W) (a:=a) (base:=base) u key cnt s.toConst (e ▸ p.left) s.bw
      (by rw [e];exact p.first) (by rw [e];exact p.last) (by rw [e];exact p.member) (by rw [e];exact p.slot)
      (p.capacity.down (by have:=p.ea;omega)) (p.capacity.down (by have:=p.ez;omega))
  have chart:Delta.Chart A.aux n r w:=by rw [aux];exact fun i hi=>done.cells i (Nat.zero_le _) hi
  have mat:WordRAM.Table A.aux V m r w:=by
    rw [aux]
    refine ⟨?_,?_⟩
    · simpa only [WordRAM.get,done.off .digit (by decide)] using p.table.digits
    simpa only [WordRAM.get,done.off .gram (by decide)] using p.table.matrix
  obtain ⟨y,run,fr,spec⟩:=Delta.run c en tip ct chart mat p.ea p.ez p.eq p.norm p.bounds
  have step:=WordRAM.Native.Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=A) (l:=true)
    (top.cap.down (Nat.le_add_right _ _)) (top.line 0 (by decide)) run
  exact ⟨A.save true y,_,(path.append more).append (.one step),by omega,main.trans e,
    ⟨fr.table mat,fr.chart chart,spec,c,ct,dig⟩⟩

#print axioms initial
end WordAudit.Anchor.Primer
-- WordAuditBindComposed.lean
namespace WordAudit.Anchor.Primer
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open WordWide (lit)
open WordBootAuxCPU (atPC)
open Flat Flat.Freeze
open ForestLine.Executable PortChart.Exit
open Probe (index Lines)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {b f i d n N k a z base r w:Nat}
  {C:Codec F f} {I:InputROM b f} {σ:State b f} {prog:List Code} {h:Mem b} {ρ:Env b}
  {H:File b} {pc:Nat}

open Salary.Gather
variable {V:Store} {M:Nat→Int} {m K:Nat}
variable {P:Type} {W:Books P} {f₀:Nat→Int}
open Chrono.Spray

structure Images (H Y:File b) (V:Store) (n m r w k:Nat) (f₀:Nat→Int):Prop where
  main:Y.main=H.main
  table:WordRAM.Table Y.aux V m r w
  chart:Delta.Chart Y.aux n r w
  paid:∀d<n,WordRAM.get Y.aux .coeff d 6 0=f₀ d
  flag:Stripe.View Y.aux k n f₀
  orient:∀d<n,WordRAM.get Y.aux .coeff d 1 0=Sign.sign H.main d

def drawFlags (pc:Nat):List Code:=Sign.code pc++[.execute true Stripe.painting]

theorem flags (L:Lines b pc (drawFlags pc) prog) (p:Armed H V n m r w k f₀) (small:Small b (2*n)):
    ∃Y q,Run C I prog (atPC σ H pc) (.step (atPC σ Y (pc+7))) q ∧ q≤14+187*n ∧
      Images H Y V n m r w k f₀:=by
  unfold drawFlags at L
  obtain ⟨l,top⟩:=Foreign.Notify.segments L
  obtain ⟨B,q,path,fee,keep,out⟩:=Sign.native (C:=C) (I:=I) (σ:=σ) l p.c p.ct small
  have pay (d:Nat) (hd:d<n):WordRAM.get B.aux .coeff d 6 0=f₀ d:=
    (keep.read d _ _ (p.c.space.down (by decide)) small_zero (.inl (by decide))).trans (p.paid d hd)
  have cnt:atReg B.env .terms n:=by unfold atReg; rw [keep.regs _ (by decide) (by decide)];exact p.ct
  have dig:atReg B.env .dig k:=by unfold atReg; rw [keep.regs _ (by decide) (by decide)];exact p.parent
  have c:Const B.env:=⟨by unfold atReg; rw [keep.regs _ (by decide) (by decide)];exact p.c.one,
    by unfold atReg; rw [keep.regs _ (by decide) (by decide)];exact p.c.neg,p.c.space⟩
  obtain ⟨y,run,fr,view⟩:=Stripe.run c cnt dig small pay
  have step:=WordRAM.Native.Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=B) (l:=true)
    (top.cap.down (Nat.le_add_right _ _)) (top.line 0 (by decide)) run
  have aside (l:Bank) (ne:l≠.coeff):y l=H.aux l:=by
    rw [←keep.other l ne]
    funext i j q
    exact fr _ _ _ _ (.inl ne)
  refine ⟨B.save true y,_,path.append (.one step),by omega,keep.main,?_,?_,?_,view,?_⟩
  · refine ⟨?_,?_⟩
    · change ∀i<r,∀a<m,∀j<w,WordRAM.get y .digit i a j=V a (i,j)
      simpa only [WordRAM.get,aside .digit (by decide)] using p.table.digits
    · change ∀i<r,∀a<m,∀j<m,WordRAM.get y .gram i a j=_
      simpa only [WordRAM.get,aside .gram (by decide)] using p.table.matrix
  · change Delta.Chart y n r w
    simpa only [Delta.Chart,WordRAM.get,aside .label (by decide)] using p.chart
  · exact fun d hd=>(fr.delta (c.space.down (by decide))).trans (pay d hd)
  intro d hd
  change WordRAM.get y .coeff d 1 0=_
  rw [←out _ hd]
  unfold WordRAM.get
  exact congrArg Subtype.val (fr _ _ _ _ (.inr (by rw [idx_eq (c.space.down (by decide:1≤66))];decide)))

def issue (pc:Nat):List Code:=start pc++drawFlags (pc+22)
theorem charged (L:Lines b pc (issue pc) prog) (wide:Small b 66) (cnt:index σ 15=n)
    (key:index σ 14=k) (p:Loaded H W k a base n r w V m f₀):
    ∃Y q,Run C I prog (atPC σ H pc) (.step (atPC σ Y (pc+29))) q ∧ q≤409+303*n ∧
      Images H Y V n m r w k f₀:=by
  unfold issue at L
  obtain ⟨l,u⟩:=Foreign.Notify.segments L
  obtain ⟨A,c,path,pay,main,ws⟩:=initial (C:=C) (I:=I) l wide cnt key p
  obtain ⟨Y,q,more,fee,t⟩:=flags (C:=C) (I:=I) (σ:=σ) u ws p.room
  exact ⟨Y,_,path.append more,by omega,t.main.trans main,t.table,t.chart,t.paid,t.flag,
    fun d hd=>(t.orient d hd).trans (by rw [main])⟩

#print axioms charged
end WordAudit.Anchor.Primer
