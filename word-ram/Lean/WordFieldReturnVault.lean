import WordAuditPairPrepare
namespace WordAudit.Pairs.Build
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortEpoch.Physical.Sparse (bitReal doorBits)
open WordAudit.Foreign.Weave (response)
open WordAudit.Foreign.Notify (entry)
open WordOrbit.Address (axes)
open WordRAM WordRAM.Native WordRAM.Native.Low32
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {bill : Bill} {D E : Record}
  {b k d i j l N:Nat} {name:Nat→Nat} {M h:Mem b} {t:WordAudit.Tick F P} {δ:ParityPrice.Lex P}
local notation "Q" => (qtile u x k)

open WordWide (lit)
open WordRAM.Native.Low32.Ingest (bit)
open WordRAM.Native.Low32.Chrono.Tint (Reads load)
open WordAudit.Nest (Tabs Axis Output shield)
variable {ρ:Env b} {a' y' z':Mem b} {xs:List Nat} {g top p l₀ n q:Nat} {e e₁:Expr} {v:Int}

open BoardWalk
variable {s:Frontline F P} {pred pred':Nat→Prop} {q₀:Tiles}

variable {e₂:Expr} {G:ParityBR.Graph Nat} {L:List Nat}

open WordRAM.Ordinary
open WordRAM.Native.Low32.Flat
open Freeze (passage gap advance setReg)
open Probe (Lines)
variable {f pc:Nat} {C:Codec F f} {I:InputROM b f} {σ:State b f}
  {prog:List Code} {S U:File b} {A:Mem b}

theorem cell_kept (X:Lines b pc (route pc) prog) (a:Aim h x.pre.line name N)
    (v:Pack h N u x k t name) (r:Realized sc u x k t) (w:Anchor.Witness sc u x k S.aux name)
    (width:2*grand u≤N) (sz:Small b (g+grand u))
    (size:atReg S.env .width N) (fj:Frame h S.main) (c:Lit S.env u x k name g)
    (tr:atReg S.env .ti d) (lo:d<grand u)
    (old:Draft M S.main N x.pre.line name Q g (touch Q (flats S.aux name x k d))):
    ∃Y n,passage C I σ prog pc 1 1 S Y n ∧ n≤735 ∧ Frame h Y.main ∧ Y.aux=S.aux ∧ atReg Y.env .width N ∧
      Lit Y.env u x k name g ∧ atReg Y.env .ti (d+1:Nat) ∧
      Draft M Y.main N x.pre.line name Q g (touch Q (flats S.aux name x k (d+1))):=by
  have skip:passage C I σ prog pc 1 2 S S 10:=by
    have ev:=Do.branch (C:=C) (I:=I) (σ:=go σ (pc+1)) (H:=S) (target:=pc+6)
      (Freeze.test c.toConst c.funds tr) Eval.zero
    unfold WordRAM.Native.chosen at ev
    rw [ite_eq_right (by omega)] at ev
    exact Shuttle.pass (op:=.branch (gap .terms .ti) .zero (pc+6)) X ⟨by simp [route],rfl⟩ ev
  let B:=setReg S .seen (amount S.aux name x k d)
  have md:=measured r w c tr lo
  have read:passage C I σ prog pc 2 3 S B 13:=
    Shuttle.pass (op:=.compute true .seen signal) X ⟨by simp [route],rfl⟩ (.compute md md.fits)
  have c':Base B.env u g:=⟨⟨c.one,c.neg,c.space⟩,c.funds,c.fee⟩
  have st:atReg B.env .ti d:=tr
  have got:atReg B.env .seen (amount S.aux name x k d):=by
    simp [B,setReg,atReg,WordRAM.bind,WordRAM.decode md.fits]
  obtain ⟨m,q,fired,f,done,fee⟩:=flat_cell c' a v r w fj st got width lo sz old
  let D:File b:={B with main:=m}
  let Y:=setReg D .ti (d+1:Nat)
  have run:passage C I σ prog pc 3 4 B D (q+1):=
    Shuttle.pass (op:=.execute false flatCmd) X ⟨by simp [route],rfl⟩ (.execute fired)
  have sm:=c.funds.small.down lo
  have bump:passage C I σ prog pc 4 5 D Y 5:=
    Shuttle.pass (op:=.compute false .ti (advance .ti)) X ⟨by simp [route],rfl⟩
      (.compute (Freeze.bump c'.toConst st sm) (nat_fits sm))
  have tail:passage C I σ prog pc 5 1 Y Y 6:=jump (e:=.zero) X ⟨by decide,rfl⟩ .zero (by decide)
  exact ⟨Y,_,(((skip.andThen read).andThen run).andThen bump).andThen tail,by omega,fj.trans f,
    rfl,size,⟨⟨⟨c.one,c.neg,c.space⟩,c.funds,c.fee⟩,c.ap,c.tp,c.key,c.gl⟩,one_bound sm,done⟩

theorem walked (X:Lines b pc (route pc) prog) (a:Aim S.main x.pre.line name N)
    (v:Pack S.main N u x k t name) (r:Realized sc u x k t) (w:Anchor.Witness sc u x k S.aux name)
    (size:atReg S.env .width N) (width:2*grand u≤N) (sz:Small b (g+grand u)) (c:Lit S.env u x k name g):
    ∃Y n,passage C I σ prog pc 0 6 S Y n ∧ n≤11+735*grand u ∧ Frame S.main Y.main ∧ Y.aux=S.aux ∧ atReg Y.env .width N ∧
      Lit Y.env u x k name g ∧
      Draft S.main Y.main N x.pre.line name Q g (touch Q (flats S.aux name x k (grand u))):=by
  have step (d:Nat) (le:d≤grand u):
      ∃Y n,passage C I σ prog pc 0 1 S Y n ∧ n≤1+735*d ∧ Frame S.main Y.main ∧ Y.aux=S.aux ∧ atReg Y.env .width N ∧
      Lit Y.env u x k name g ∧ atReg Y.env .ti d ∧
      Draft S.main Y.main N x.pre.line name Q g (touch Q (flats S.aux name x k d)):=by
    induction d with
    | zero =>
      let B:=setReg S .ti 0
      have on:passage C I σ prog pc 0 1 S B 1:=
        Shuttle.pass (op:=.lit .ti 0) X ⟨by simp [route],rfl⟩ (.lit _ fits_zero)
      refine ⟨B,1,on,by decide,.refl _,rfl,size,⟨⟨⟨c.one,c.neg,c.space⟩,c.funds,c.fee⟩,c.ap,c.tp,c.key,c.gl⟩,
        one_bound small_zero,⟨retag (first (s:=x.pre.line) (name:=name) v.empty) ?_,?_,?_,fun _ _ _=>rfl⟩⟩
      · intro i;simp [touch,flats]
      · intro i _ seen;simp [touch,flats] at seen
      intro i _ seen;simp [touch,flats] at seen
    | succ d ih =>
      obtain ⟨Z,n,before,price,f,z,wz,c',tr,old⟩:=ih (by omega)
      have w':Anchor.Witness sc u x k Z.aux name:=z.symm ▸ w
      rw [←z] at old
      obtain ⟨Y,p,now,fee,fy,zy,wy,c'',tr',last⟩:=cell_kept (σ:=σ) (C:=C) (I:=I) X a v r w'
        width sz wz f c' tr le old
      rw [z] at last
      exact ⟨Y,_,before.andThen now,by omega,fy,zy.trans z,wy,c'',tr',last⟩
  obtain ⟨Y,n,prior,cost,f,y,wy,c',tr,final⟩:=step (grand u) (Nat.le_refl _)
  have exit:passage C I σ prog pc 1 6 Y Y 10:=
    jump (e:=gap .terms .ti) X ⟨by decide,rfl⟩ (Freeze.test c'.toConst c'.funds tr) (by omega)
  exact ⟨Y,_,prior.andThen exit,by omega,f,y,wy,c',final⟩

theorem lowLight (L:Lines b pc light prog) (r:Realized sc u x k t)
    (z:Schur.Present S.main N x.pre.line x.book k name)
    (c:Arms S.env N k (grand u)) (off:atReg S.env .blocks g):
    ∃Y m,passage C I σ prog pc 0 3 S Y m ∧ m≤3000 ∧ Y.main=S.main ∧
      Y.aux=S.aux ∧ atReg Y.env .width N ∧ Lit Y.env u x k name g:=by
  let B:=setReg S .outer (name (entry x k))
  let J:=setReg B .tj (name (x.book.tip k))
  let Y:=setReg J .hit (entry x k)
  have a:=r.pre.state.mounted.st
  have mk:=r.sites.mem
  have pay:=r.sites.pay
  have cb:Const B.env:=⟨c.one,c.neg,c.space⟩
  have cj:Const J.env:=⟨c.one,c.neg,c.space⟩
  have mem:(Q).t∈(Q).ports:=Tiles.listed.mpr ⟨r.sites.lay.tip,.inl rfl⟩
  have row:Reads S.main S.env (Schur.named Schur.crown) (name (entry x k)):=
    Schur.field c.toConst 13 (by decide) (z.unpack c.toConst a mk pay).2.2.2 (z.fwd _ (gate_live r))
  have tip:Reads B.main B.env (Schur.named Schur.tipExpr) (name (x.book.tip k)):=
    Schur.field cb 13 (by decide) (z.unpack cb a mk pay).2.1 (z.fwd _ (physical r mem))
  have gate:Reads J.main J.env Schur.crown (entry x k):=(z.unpack cj a mk pay).2.2.2
  obtain ⟨n₁,u₁,v₁⟩:=row
  obtain ⟨n₂,u₂,v₂⟩:=tip
  obtain ⟨n₃,u₃,v₃⟩:=gate
  have α:passage C I σ prog pc 0 1 S B (n₁+2):=Shuttle.pass
    (op:=.compute false .outer (Schur.named Schur.crown)) L ⟨by decide,rfl⟩ (.compute u₁ u₁.fits)
  have β:passage C I σ prog pc 1 2 B J (n₂+2):=Shuttle.pass
    (op:=.compute false .tj (Schur.named Schur.tipExpr)) L ⟨by decide,rfl⟩ (.compute u₂ u₂.fits)
  have γ:passage C I σ prog pc 2 3 J Y (n₃+2):=Shuttle.pass
    (op:=.compute false .hit Schur.crown) L ⟨by decide,rfl⟩ (.compute u₃ u₃.fits)
  have ap:atReg B.env .outer (name (entry x k)):=one_bound
    (show Small b (name (entry x k)) from u₁.fits)
  have tp:atReg J.env .tj (name (x.book.tip k)):=one_bound
    (show Small b (name (x.book.tip k)) from u₂.fits)
  have gl:atReg Y.env .hit (entry x k):=one_bound
    (show Small b (entry x k) from u₃.fits)
  have bound:load (Schur.named Schur.crown)+load (Schur.named Schur.tipExpr)+load Schur.crown≤2994:=by decide
  exact ⟨Y,_,(α.andThen β).andThen γ,by omega,rfl,rfl,c.width,
    ⟨⟨⟨c.one,c.neg,c.space⟩,c.funds,off⟩,ap,tp,c.parent,gl⟩⟩


structure Hidden (h:Mem b) (N g l k:Nat):Prop where
  off:get h .gram 8 26 N=g
  size:get h .gram 8 26 (N+1)=l
  rem:get h .gram 8 26 (N+2)=k

def slide (h:Mem b) (N g l k:Nat):Mem b:=
  put (put (put h .gram 8 26 N g) .gram 8 26 (N+1) l) .gram 8 26 (N+2) k

def placeAt (d:Nat) (R:Reg):Cmd:=
  .store .gram (lit 8) (lit 26) (.add (.reg .width) (lit d)) (.reg R)
def storeAll:=Cmd.both (.both (placeAt 0 .blocks) (placeAt 1 .terms)) (placeAt 2 .dig)

theorem restored (y:Half M h N s name q₀ g) (sm:Small b 66) (j:Nat)
    (sj:Small b j) (hj:N≤j) (v:Nat) (sv:Small b v):
    Half M (put h .gram 8 26 j v) N s name q₀ g:=by
  have f:Chrono.Frame h (put h .gram 8 26 j v) 8 26:=Chrono.Frame.id.put _ _
  refine ⟨⟨?_⟩,?_,?_,?_⟩
  · intro i mi w ne
    rw [read_put _ _ _ (sm.down (by decide)) (sm.down (by decide)) (sj.down (by omega)) _ _ _
      (nat_fits sv),ite_eq_right (by simp [show i≠j by omega])]
    exact y.property _ mi w ne
  · intro i m n;rw [f.gr _ (sm.down (by decide)) _ small_zero (by decide)];exact y.key i m n
  · intro i m n;rw [f.gr _ (sm.down (by decide)) _ (sm.down (by decide)) (by decide)];exact y.pair i m n
  intro i m n;rw [f.gr _ (sm.down (by decide)) _ small_zero (by decide)];exact y.other i m n

theorem place {R:Reg} (c:Const ρ) (s:atReg ρ .width N) (u:atReg ρ R n)
    (l:d≤2) (sm:Small b (N+2)):
    Exec h ρ (placeAt d R) (put h .gram 8 26 (N+d) n) (75+2*d):=by
  have size:Small b (N+d):=sm.down (by omega)
  have a:Eval h ρ (.add (.reg .width) (lit d)) (N+d:Nat) (1+(1+2*d)+1):=by
    rw [Int.natCast_add]
    exact .add (var_read s) (c.literal _ (by omega)) (by rw [←Int.natCast_add];exact nat_fits size)
  rw [show 75+2*d=17+53+(1+(1+2*d)+1)+1+1 by omega]
  exact .store (c.literal _ (by decide)) (c.literal _ (by decide)) a (var_read u)

theorem stashed (c:Lit ρ u x k name g) (size:atReg ρ .width N) (sm:Small b (N+2))
    (y:Half M h N s name q₀ g) (f:Frame M h):
    let z:=slide h N g (grand u) k
    ∃n,Exec h ρ storeAll z n ∧ n≤236 ∧ Half M z N s name q₀ g ∧ Frame M z ∧
      Hidden z N g (grand u) k:=by
  intro z
  have s₈:Small b 8:=c.space.down (by decide)
  have s₀:Small b 26:=c.space.down (by decide)
  have s₁:Small b (N+1):=sm.down (by omega)
  have one:=restored y c.space N size.small (by omega) _ c.fee.small
  have two:=restored one c.space (N+1) s₁ (by omega) _ c.funds.small
  have three:=restored two c.space (N+2) sm (by omega) _ c.key.small
  refine ⟨_,.both (.both (place c.toConst size c.fee (d:=0) (by decide) sm)
    (place c.toConst size c.funds (d:=1) (by decide) sm))
    (place c.toConst size c.key (d:=2) (by decide) sm),by decide,three,?_,?_,?_,?_⟩
  · exact ((f.write (j:=26) (by decide) _ _).write (j:=26) (by decide) _ _).write (j:=26) (by decide) _ _
  · unfold z slide
    rw [read_put _ _ _ s₈ s₀ size.small _ _ _ (nat_fits c.key.small),ite_eq_right (by simp),
      read_put _ _ _ s₈ s₀ size.small _ _ _ (nat_fits c.funds.small),ite_eq_right (by simp)]
    exact WordRAM.written s₈ s₀ size.small (nat_fits c.fee.small)
  · unfold z slide
    rw [read_put _ _ _ s₈ s₀ s₁ _ _ _ (nat_fits c.key.small),ite_eq_right (by simp)]
    exact WordRAM.written s₈ s₀ s₁ (nat_fits c.funds.small)
  exact WordRAM.written s₈ s₀ sm (nat_fits c.key.small)
open WordRAM.FieldCPU.DonorScan.Deck (Site)

def issueMake (pc:Nat):List Code:=route pc++[.execute false children,.execute false (.both close storeAll)]

theorem archived (L:Lines b pc (issueMake pc) prog) (a:Aim S.main x.pre.line name N)
    (v:Pack S.main N u x k t name) (r:Realized sc u x k t) (w:Anchor.Witness sc u x k S.aux name)
    (size:atReg S.env .width N) (sm:Small b (N+2))
    (width:2*grand u≤N) (sz:Small b (g+grand u)) (c:Lit S.env u x k name g)
    (room:∀j∈t.children,Small b (g+(grand u+j)+1)):
    ∃Y n,passage C I σ prog pc 0 8 S Y n ∧ n≤940+735*grand u+4803*t.children.length ∧
      Frame S.main Y.main ∧ Y.aux=S.aux ∧ Lit Y.env u x k name g ∧
      Half S.main Y.main N x.pre.line name Q g ∧ Hidden Y.main N g (grand u) k:=by
  have site:Site prog b pc (route pc++[.execute false children,.execute false (.both close storeAll)]):=⟨L.cap,L.line⟩
  have loc:Lines b pc (route pc) prog:=⟨site.left.cap,site.left.line⟩
  obtain ⟨V,f₁,run,c₁,fr,aux,hold,lit,draft⟩:=walked (C:=C) (I:=I) (σ:=σ) loc a v r w size width sz c
  obtain ⟨M,f₂,kids,ft,full,c₂⟩:=collect_run lit.toBase a v r fr room draft
  let W:File b:={V with main:=M}
  have send:passage C I σ prog pc 6 7 V W (f₂+1):=
    Shuttle.pass (op:=.execute false children) L ⟨show 6<8 by decide,rfl⟩ (.execute kids)
  have all:=fr.trans ft
  have inside:Gets M V.env (pickLive (.reg .dig) false) (Q).t:=
    (Gets.link lit.toConst v.clock (Gets.register lit.key) r.sites.mem false).shift all
  have gate:Gets M V.env (.reg .hit) (Q).g:=Gets.register lit.gl
  obtain ⟨h,f₃,final,fg,half,c₃⟩:=finalize lit.toConst (a.shift all) S.aux r w
    (fun _ m=>physical r m) (gate_live r) full inside gate
  obtain ⟨f₄,push,pay,y,m,seen⟩:=stashed lit hold sm half (all.trans fg)
  let Y:File b:={W with main:=slide h N g (grand u) k}
  have tail:passage C I σ prog pc 7 8 W Y (f₃+f₄+1):=
    Shuttle.pass (op:=.execute false (.both close storeAll)) L ⟨show 7<8 by decide,rfl⟩ (.execute (.both final push))
  have lo:360+2*load (pickLive (.reg .dig) false)+2*load (.reg .hit)≤605:=by decide
  exact ⟨Y,_,(run.andThen send).andThen tail,by omega,m,aux,lit,y,seen⟩

open Chrono (tracks)
open Chrono.Tint (number)
def issueMatrix (pc:Nat):List Code:=gather pc++(light++issueMake (pc+11))

theorem staged {l:BoardCalendar.Log F P}
    (X:Lines b pc (issueMatrix pc) prog) (a:Aim S.main x.pre.line name N)
    (v:Pack S.main N u x k t name) (r:Realized sc u x k t) (w:Anchor.Witness sc u x k S.aux name)
    (sm:Small b (N+2)) (width:2*grand u≤N) (sz:Small b (l.offset+grand u)) (c:Arms S.env N k (grand u))
    (room:∀j∈t.children,Small b (l.offset+(grand u+j)+1))
    (z:Schur.Present S.main N x.pre.line x.book k name)
    (old:tracks S.main 0 N (number x.pre.line.desk)) (same:l.desk=x.pre.line.desk):
    ∃Y n,passage C I σ prog pc 0 19 S Y n ∧ n≤3952+60*N+735*grand u+4803*t.children.length ∧
      Frame S.main Y.main ∧ Y.aux=S.aux ∧ Lit Y.env u x k name l.offset ∧
      Half S.main Y.main N x.pre.line name Q l.offset ∧ Hidden Y.main N l.offset (grand u) k:=by
  have site:Site prog b pc (gather pc++(light++issueMake (pc+11))):=⟨X.cap,X.line⟩
  have gp:Lines b pc (gather pc) prog:=⟨site.left.cap,site.left.line⟩
  have lp:Lines b (pc+8) light prog:=⟨site.right.left.cap,site.right.left.line⟩
  have mp:Lines b (pc+11) (issueMake (pc+11)) prog:=⟨site.right.right.cap,site.right.right.line⟩
  obtain ⟨V,f₁,e₁,c₁,h₁,u₁,s₁,m₁⟩:=maxLoaded (C:=C) (I:=I) (σ:=σ) gp old c
  have off:peak (number x.pre.line.desk) N=l.offset:=by
    rw [←same];exact offset l (by rw [same];exact a.live)
  rw [off] at m₁
  obtain ⟨B,f₂,e₂,c₂,h₂,u₂,sz₂,s₂⟩:=lowLight (C:=C) (I:=I) (σ:=σ) lp r (name:=name)
    (by rw [h₁];exact z) s₁ m₁
  have main:=h₂.trans h₁
  have aux:=u₂.trans u₁
  obtain ⟨Y,f₃,e₃,c₃,h₃,u₃,s₃,m₃,r₃⟩:=archived (C:=C) (I:=I) (σ:=σ) mp
    (S:=B) (name:=name) (by rw [main];exact a) (by rw [main];exact v)
    r (by rw [aux];exact w) sz₂ sm width sz s₂ room
  rw [main] at m₃ h₃
  have run:passage C I σ prog pc 8 11 V B f₂:=e₂
  have tail:passage C I σ prog pc 11 19 B Y f₃:=e₃
  exact ⟨Y,_,(e₁.andThen run).andThen tail,by omega,h₃,u₃.trans aux,s₃,m₃,r₃⟩

#print axioms staged
end WordAudit.Pairs.Build

