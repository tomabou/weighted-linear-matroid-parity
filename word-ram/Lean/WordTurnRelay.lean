import WordTurnAccount
namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
open Cycle (loc)
open Lean.Grind ParityCode FieldCPU ForestLine.Executable PortChart.Exit PortChart.Exit.RoundState.Rotor
open PortController (grand)
open StencilPort (header)
open Pane (address)
open Shelf (height cells lbuf rbuf)
open WordClockMin (task)
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (Vacant)
open Alarm (ReadyClock)
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D N p n b f pc g h z i j k m R w K:Nat} {x:Sheet F P} {u:ParityCode.Input F P} {sc:Scalars P}
  {C:Codec F f} {I:InputROM b f} {prog:List Code} {σ τ υ δ:State b f} {H:File b}
  {name:Nat→Nat} {tab:TensorBlocks.Table}


open Low32
open WordRAM.FieldCPU.Repair.Reseat.SeedStage.Full.Preorder (LowNext capped)
variable {t:Slots} {B:File b} {γ:State b f}

open RollCode (Tape pack)
open Spot (Cabinet Receivers kind high)
open Arena (liftTape)
variable {X:RollCode.Tape F} {control:Ctrl F P} {A:Virtual.Feed.Map}

open StencilRelink (Buffer)
open Virtual.Feed (Quoted rows)
open Consult.Track.Live (Panel)
open WordAudit.Clock.Agenda (shift)
variable {dec:Coord→Option Nat} {V:Store} {M:Nat→Int} {L U:Nat→Nat} {S:FiveStore.Store F}
  {stage w:Nat} {β:State b f}

open Consult.Track.Flow.Grow (Posted)
open StencilStartup (directory)
open PortBill (physical)
open FieldCPU.Gift.Restore (highWidth highRows)
variable {top:Nat} {Q:WordRAM.Native.Consult.Roster.Slots} {D₀:Nat→Nat}

open Consult.Track (Roots Pointers)
open Consult (Display Stops)
open RollKernel (Recipe)
open FiveBound
open WordAudit.Clock.Agenda (population)
variable {recipe:Recipe .rect (2*k) (4*k+1)} {weights:Ix b→Word b}
  {ret out hit exit d:Nat} {lane:Bool} {Z:RollCode.Tape F} {stock:File b}

open Consult.Track.Flow.Grow (History digits)
open Consult.Cross (Weak)
open Chrono Chrono.Tint
open Bias.Pay.Cycle (Rooted)
open WordOrbit.Address (axes)
variable {meet rise quiet mid:Nat} {J Y:File b}

open FieldCPU.Repair.Reseat (At)


open Consult.Track.Flow (Flags)
open Consult.Track.Flow.Grow (Standing)
open Reentry (ReadyFile)
open WordBootAuxCPU (atPC)
open Selector (warm)


open FieldCPU.Gift.Restore (Open Keeps)
open Consult.Cross (FrameIn forkAt)
open Bias.Pay.Cycle (tailCode rawBill closeCount donor labelAtRow finish)
open WordOrbit (Contact)
open FieldCPU.Seal (slot)
open FieldCPU.ContactSeed
open Consult.Track.Flow.Grow (baseAt)
open Consult.Track (preFee)
variable {q W maxRows:Nat}

open Consult.Track (Names unpack unpackedWeak)
open Consult.Track.Flow (Directed arc routedWeak)
open Consult.Track.Flow.Grow (Across)
open Consult.Track.Flow.Fuse.Counter (Numbers)
open Low32.Salary.Roster.Journal.Meter (Supply Accounts)
open Low32.Salary.Roster.Journal.Meter.Large (fetchTag)
open WordOrbit WordRelative.Source WordAudit
open PortChart.Exit.Chronicle
open ParityGuard
variable {front:List Code} {ex:FieldCPU.Joined.Exits} {alt p₁ q:Nat}
variable {y last:Sheet F P} {s:Machine b f}

open Consult.Track.Flow (Woke Hot awakenAt wakeAt wakeLen awakeFee returnToLoop wakeSwap)
open RollCode (setI)
open Bias.Pay.Cycle (refreshFee addRows)
variable {D₁ E₅:PortLedger.Record} {ok:Ready sc u x}

open Consult.Track.Flow.Fuse.Stage (flushUnit guardPrice flatPrice unitCap wordCap fees)
open WordRelative (Safe)
open WordOrbit.Address (charge)
open Bias.Pay.Cycle (closeCount)
variable {c:PortChart.Exit.RoundState.Rotor.Cursor sc u} {ls:List (Invoice F P)}
  {now:Sheet F P} {ready:Ready sc u y} {D₂:PortLedger.Record}
  {bs:List Bill} {ts:List (WordAudit.Tick F P)} {card:Invoice F P} {cap:Nat}
  {extra:Invoice F P → Nat} {t:Machine b f} {v v₁:Nat}


open WordBootAuxCPU (jumpAt)
variable {buf:FiveStore.Store F} {newName:Nat→Nat} {V':Store} {M':Nat→Int}
  {limit newTop l:Nat}


open Consult.Track (preface prepareCache)
theorem copiedRelay (r:Remaining tab u sc x name S X H n top Q V M D₀ m K L U)
    (disp:Display C control X σ n)
    (bf:Buffer tab S (physical u.n) (FiveBound.width u.n) (directory tab u.n) X)
    (pins:Roots H x name X n (selected x))
    (hit:Contact x)
    (loc:At p (crossCode tab p q) prog)
    (pos:σ.pc.val=p) (space:Small b 66) (fitPC:p+46≤n)
    (wt:WordSize.Axis.Integers sc u W) (fit:WordSize.maxPrice u W≤K)
    (room:Linear.RoomFor b 2 1 K (highWidth u) 1 1) (sm:Small b maxRows)
    (free:m+closeCount x (physical u.n)≤maxRows)
    (start:Start prog u (pack control X p) n)
    (stamp:Small b (slot (directory tab u.n) (physical u.n)+1))
    (history:CopyMap.History H.main x.book (physical u.n))
    (routes:Chrono.Record.Data H.main (physical u.n) x):
    let N:=physical u.n
    let l:=m+closeCount x N
    ∃B t V' M' Q' D',Run C I prog ⟨σ,H⟩ (.step (atPC σ B (p+46))) t ∧
      t≤terminalFee u x maxRows+preFee u.n ∧
      (Ordinary.go σ (p+46)).pc.val=p+46 ∧
      Open tab C u sc x name S control X (Ordinary.go σ (p+46)) B n Q' V' M' D' l K ∧
      tracks B.main 0 N (Tint.number x.line.desk) ∧
      Start prog u (pack control X (p+46)) n ∧
      Display C control X (Ordinary.go σ (p+46)) n ∧
      (∀i<N,get B.main .gram 7 (N+1) i=(x.book.copied x.line.desk.vacant i:Int)+1) ∧
      CopyMap.History B.main x.book N ∧ Chrono.Record.Data B.main N x ∧ Relay.Table B.main:=by
  have lim:=r.post.dir.cap
  have cap:Small b (p+46):=lim.down fitPC
  unfold crossCode at loc
  obtain ⟨c,t⟩:=loc.split (closeLen ..)
  obtain ⟨D,i,V',M',ev,cost,fr,cfg,w⟩:=crossed (I:=I) r disp bf pins hit c pos space
    (cap.down (by omega)) wt fit room sm free
  have links:CopyMap.History D.main x.book (physical u.n):=
    ⟨fun j h=>(w 2 (space.down (by decide)) (by decide) _ _).trans (history.left j h),
     fun j h=>(w 2 (space.down (by decide)) (by decide) _ _).trans (history.right j h),history.bound⟩
  have active:Chrono.Record.Data D.main (physical u.n) x:=fun k hk i hi=>
    (w 15 (space.down (by decide)) (by decide) _ _).trans (routes k hk i hi)
  have tb:=fr.bank.store
  have a:=r.prices.room
  have bank:Mixed.Banks D (m+closeCount x (physical u.n)) (highRows u) (highWidth u) K 16 M' V':=
    ⟨tb.br,tb.bw,tb.aux,tb.main,tb.size,tb.norm,r.prices.max.down (by omega),space.down (by decide),
      ⟨a.digitSum.down (by omega),a.gramSum.down (by omega),a.quadSum.down (by omega)⟩⟩
  have d₁:Display C control X (Ordinary.go σ (p+38)) n:=⟨disp.fixed,disp.data,disp.out,disp.low⟩
  have hi:=fr.dir.hi
  have h:Small b (header tab):=lim.down (by unfold directory at hi;omega)
  have size:Small b (physical u.n+1):=lim.down (by unfold directory at hi;omega)
  have dim:index σ (header tab)=physical u.n:=
    (disp.fixed _ h (.inr (.inr (StencilQuiet.low tab)))).trans bf.live.dim
  have ts:=t.lines (Consult.Track.preface_length tab) cap
  obtain ⟨B,j,run,le,frm,_,live,d₂,aux,new⟩:=prepareCache (I:=I) fr (p:=p+38)
    ⟨ts.cap,ts.line⟩ (idx_eq (cap.down (show p+38≤p+46 by omega))) links bank active d₁ space dim size
  have next:Start prog u (pack control X (p+46)) n:=
    ⟨⟨fitPC,start.moves.2⟩,start.prog,start.rows,start.pairs,start.columns⟩
  exact ⟨B,_,V',M',donor D.main Q.origin,labelAtRow D.main 0,ev.append run,Nat.add_le_add cost le,
    idx_eq cap,frm.open d₂ next bf hit stamp,frm.rows,next,d₂,aux,new,live,frm.live.toTable⟩

theorem visitRelay (en:Weak recipe.tab u sc x name S X H n top Q V M D₀ m K)
    (cfg:ReadyFile H m) (roles:Flags H.main (physical u.n) x.line.desk)
    (mark:Marker.Stored H.main x.line) (live:Standing H sc u x V M m Q.origin)
    (hcap:Small b (header recipe.tab+5))
    (max:Small b (8*K)) (lim:Room b 8 1 16 (highWidth u))
    (size:Small b (rows (baseAt recipe.tab u.n) (physical u.n))) (lo:m≤baseAt recipe.tab u.n)
    (root:Rooted recipe.tab sc u x V M m H) (weights:Ix b→Word b)
    (d₀:Display C control X σ n)
    (bf:Buffer recipe.tab S (physical u.n) (FiveBound.width u.n) (directory recipe.tab u.n) X)
    (start:Start prog u (pack control X pc) n)
    (hi:directory recipe.tab u.n+120*physical u.n≤X.ix (header recipe.tab+1))
    (atlas:Shelf.Atlas σ (directory recipe.tab u.n) (physical u.n) (grand u))
    (pos:σ.pc.val=pc)
    (site:At pc (mounted recipe pc meet rise) prog)
    (fit:closedPc recipe (probePc recipe.tab pc)≤n) (yes:meet+46≤n) (no:rise≤n)
    (room:Small b (n+mountedMax recipe u x))
    (hit:Contact x) (loc:At meet (crossCode recipe.tab meet q) prog)
    (wt:WordSize.Axis.Integers sc u W) (bound:WordSize.maxPrice u W≤K)
    (pair:Linear.RoomFor b 2 1 K (highWidth u) 1 1) (sm:Small b maxRows)
    (free:m+closeCount x (physical u.n)≤maxRows)
    (stamp:Small b (slot (directory recipe.tab u.n) (physical u.n)+1))
    (history:CopyMap.History H.main x.book (physical u.n))
    (routes:Chrono.Record.Data H.main (physical u.n) x):
    let N:=physical u.n
    let l:=m+closeCount x N
    let dest:=meet+46
    ∃B t V' M' Q' D' Z z,
      Run C (env C u weights) prog ⟨σ,H⟩ (.step (FieldCPU.state C B (pack control Z dest))) t ∧
      t≤mountedCost recipe u x m+(terminalFee u x maxRows+preFee u.n) ∧
      n≤z ∧ z≤n+mountedMax recipe u x ∧
      Open recipe.tab C u sc x name S control Z (lower b C (pack control Z dest)) B z Q' V' M' D' l K ∧
      tracks B.main 0 N (Tint.number x.line.desk) ∧
      Start prog u (pack control Z dest) z ∧
      Display C control Z (lower b C (pack control Z dest)) z ∧
      (∀i<N,get B.main .gram 7 (N+1) i=(x.book.copied x.line.desk.vacant i:Int)+1) ∧
      CopyMap.History B.main x.book N ∧ Chrono.Record.Data B.main N x ∧
      Z.ix (header recipe.tab+1)=X.ix (header recipe.tab+1) ∧ Relay.Table B.main:=by
  have step:probePc recipe.tab pc≤n:=by
    rw [←driverLen _ _ meet rise] at fit
    omega
  obtain ⟨J,Z,j,z,L,U,run,cost,ge,le,buf,high,_,st,across,pin,_,display,r⟩:=
    probe en cfg roles mark live hcap max lim size lo root weights d₀ bf start hi atlas pos site step fit
      (by omega) no room
  have dest:readyPc x meet rise (closedPc recipe (probePc recipe.tab pc))=meet:=by
    obtain ⟨i,j,e⟩:=hit.2
    simp only [readyPc,e,Option.isSome_some,ite_true]
  rw [dest] at run st display
  have space:=cfg.constants.space
  have a:=across.other 2 (space.down (by decide)) (by decide) (by decide) (by decide) (by decide)
  have h:CopyMap.History J.main x.book (physical u.n):=
    ⟨fun j hj=>(a _ _).trans (history.left j hj),fun j hj=>(a _ _).trans (history.right j hj),history.bound⟩
  have e:=across.other 15 (space.down (by decide)) (by decide) (by decide) (by decide) (by decide)
  have rt:Chrono.Record.Data J.main (physical u.n) x:=fun k hk i hi=>(e _ _).trans (routes k hk i hi)
  have beg:(lower b C (pack control Z meet)).pc.val=meet:=idx_eq (en.dir.cap.down (show meet≤n by omega))
  obtain ⟨B,t,V',M',Q',D',ev,c,_,op,rows,post,out,copy,his,routes',table⟩:=
    copiedRelay (I:=env C u weights) r display buf pin hit loc beg space (yes.trans ge) wt bound pair sm free st stamp h rt
  have ht:49≤header recipe.tab:=by unfold header RollRowRoute.fence RollRowRoute.bank RollRoute.base;omega
  exact ⟨B,_,V',M',Q',D',Z,z,run.append ev,Nat.add_le_add cost c,ge,le,op,rows,post,out,copy,his,
    routes',high _ (by unfold surviving directory;omega),table⟩


def HandRelay (C:Codec F f) (prog:List Code) (tab:TensorBlocks.Table)
    (sc:Scalars P) (u:ParityCode.Input F P) (meet K:Nat)
    (x:Sheet F P) (o:Out b f) (z:Nat):Prop:=
  let N:=physical u.n
  let dest:=meet+46
  ∃control B Z name S Q V M D₀ l,
    o=.step (FieldCPU.state C B (pack control Z dest)) ∧
    Open tab C u sc x name S control Z (lower b C (pack control Z dest)) B z Q V M D₀ l K ∧
    tracks B.main 0 N (Tint.number x.line.desk) ∧
    Start prog u (pack control Z dest) z ∧
    Display C control Z (lower b C (pack control Z dest)) z ∧
    (∀i<N,get B.main .gram 7 (N+1) i=(x.book.copied x.line.desk.vacant i:Int)+1) ∧
    CopyMap.History B.main x.book N ∧ Chrono.Record.Data B.main N x ∧
    directory tab u.n+N*N≤Z.ix (header tab+1) ∧ control.result=[] ∧
    prog.length≤z ∧ l≤hardMax u ∧ Relay.Table B.main

theorem relayStep
    (plan:ProbePlan recipe prog pc meet rise q)
    (allow:Allow b recipe.tab u W K) (wt:WordSize.Axis.Integers sc u W)
    (enabled:Enabled recipe.tab sc u x) (hit:Contact x)
    (pkt:PresentAt C prog recipe.tab sc u pc K x s m n)
    (lo:m≤baseAt recipe.tab u.n) (free:m+closeCount x (physical u.n)≤hardMax u)
    (room:Small b (n+(mountedCost recipe u x m+(terminalFee u x (hardMax u)+preFee u.n)))):
    let budget:=mountedCost recipe u x m+(terminalFee u x (hardMax u)+preFee u.n)
    ∃o j z,Run C (env C u weights) prog s o j ∧
      HandRelay C prog recipe.tab sc u meet K x o z ∧ j≤budget ∧ z≤n+budget:=by
  obtain ⟨ctrl,H,X,name,S,Q,V,M,D₀,top,rfl,p⟩:=pkt
  obtain ⟨hi,stamp,hcap⟩:=p.bounds enabled
  have d₀:=Spot.lowered C p.start p.en.dir.cap pc
  have pos:(lower b C (pack ctrl X pc)).pc.val=pc:=
    idx_eq (p.en.dir.cap.down (show pc≤n from p.start.moves.1))
  have bound:WordSize.maxPrice u W≤K:=by have:=allow.primary;omega
  have fits:=p.fits
  have len:=plan.bound
  have lim:=maxCost recipe u x m
  obtain ⟨B,t,V',M',Q',D',Z,z,run,cost,le,sz,op,tracks,st,d,copy,hist,rt,e,table⟩:=
    visitRelay p.en p.cfg p.roles p.mark p.live hcap allow.max allow.wide allow.size lo p.root
      weights d₀ p.bf p.start hi p.atlas pos plan.site (by omega) (plan.yes.trans fits)
      (plan.no.trans fits) (room.down (by omega)) hit plan.hit wt bound allow.pair
      allow.hard free stamp p.history p.routes
  exact ⟨_,t,z,run,⟨ctrl,B,Z,name,S,Q',V',M',D',_,rfl,op,tracks,st,d,copy,hist,rt,
    by rw [e];exact p.baseHigh,p.blank,fits.trans le,free,table⟩,cost,by omega⟩

namespace High
variable {baseHi reserve service:Nat} {bank:Sheet F P→Nat}

theorem Fitted.executeRelay
    (a:Fitted recipe C weights prog sc u front ex exit alt pc meet rise q W K extra baseHi reserve service bank)
    (chain:Chain ready D₁ last D₂ bs ts ls)
    (tr:Tracked u y D₁)
    (state:LiveAt C prog recipe.tab sc u pc K y D₁ s m n v baseHi)
    (mem:Allocated u last ls m)
    (room:Small b (n+ceiling recipe u last ls extra+ls.length*(reserve+service)+bank y)):
    ∃o j z,Run C (env C u weights) prog s o j ∧ HandRelay C prog recipe.tab sc u meet K last o z ∧
      j+reward D₁*guardPrice recipe u.n≤disburse recipe u last ls extra+
        v*flushUnit recipe u.n+reward D₂*guardPrice recipe u.n+ls.length*service+bank y ∧
      z≤n+ceiling recipe u last ls extra+ls.length*(reserve+service)+bank y ∧ reward D₂≤12*grand u:=by
  induction chain generalizing s m n v with
  | @stop x ok D off hit=>
    have now:=state.on
    have en:Enabled recipe.tab sc u x:=by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,p⟩:=now
      exact p.en.en
    have h:=billEnd recipe mem en.legal
    have l:=Nat.le_trans (Nat.le_add_right _ _) (mem.bound en.legal recipe.tab).2
    simp only [ceiling,disburse,List.length_nil,List.map_nil,List.sum_nil,Nat.zero_mul,
      Nat.add_zero] at room ⊢
    obtain ⟨o,j,z,run,d,i,f⟩:=relayStep (weights:=weights) a.plan a.allow a.input en hit now l
      mem.close (room.down (by omega))
    obtain ⟨_,active⟩:=tr
    exact ⟨o,j,z,run,d,by omega,by omega,active.rewardBound⟩
  | @cons x ok D y z E G cost bs event ts pay ls price step debit issue active fee flux rest ih=>
    let inv:Invoice F P:=⟨pay,event,price⟩
    let head:=visit recipe u x+netFee recipe u x y (extra inv)
    have amount:disburse recipe u z (inv::ls) extra=head+disburse recipe u z ls extra:=by
      unfold disburse head netFee
      have eq:inv.tick.base=x:=issue.whereAt
      rw [billStep rest eq,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
    have size:ceiling recipe u z (inv::ls) extra=head+wordCap recipe u.n+ceiling recipe u z ls extra:=by
      unfold ceiling
      rw [amount,List.length_cons,Nat.succ_mul]
      omega
    rw [size,List.length_cons,Nat.succ_mul ls.length (reserve+service)] at room
    rw [amount,size,List.length_cons,Nat.succ_mul ls.length service,Nat.succ_mul ls.length (reserve+service)]
    have stable:=a.stable debit tr
    have lim:=mem.advanceAcross rest issue.whereAt (Nat.le_refl _)
    have legal:u.Legal:=by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,p⟩:=state.on
      exact p.en.en.legal
    have l:=Nat.le_trans (Nat.le_add_right _ _) (mem.bound legal recipe.tab).2
    obtain ⟨t,j,k,n',w,run,st,le,cap,bound⟩:=
      a.act tr step debit issue active fee flux state l lim.2
        (room.down (show n+head+(service+bank x-bank y)+wordCap recipe u.n+reserve≤_ by omega))
    rw [←Nat.add_assoc (visit recipe u x)] at cap bound
    change n'≤n+(head+(service+bank x-bank y))+wordCap recipe u.n+reserve at cap
    change j+w*flushUnit recipe u.n+reward D*guardPrice recipe u.n≤
      (head+(service+bank x-bank y))+v*flushUnit recipe u.n+reward E*guardPrice recipe u.n at bound
    obtain ⟨o,i,e,ev,d,q',cap',high⟩:=ih debit.next st
      (mem.advanceAcross rest issue.whereAt le).1 (room.down (by omega))
    exact ⟨o,_,e,run.append ev,d,by omega,by omega,high⟩

#print axioms Fitted.executeRelay
theorem Fitted.phaseRelay
    (a:Fitted recipe C weights prog sc u front ex exit alt pc meet rise q W K extra baseHi reserve service bank)
    (ph:Phase c ls) (state:Arrival C prog recipe.tab sc u pc K c.x s m n baseHi)
    (mem:m≤46*grand u+2)
    (room:Small b (n+ceiling recipe u (contactAt c).x ls extra+ls.length*(reserve+service)+bank c.x)):
    ∃o j z,Run C (env C u weights) prog s o j ∧
      HandRelay C prog recipe.tab sc u meet K (contactAt c).x o z ∧
      j≤invoice recipe u (contactAt c).x ls extra+ls.length*service+bank c.x ∧
      z≤n+ceiling recipe u (contactAt c).x ls extra+ls.length*(reserve+service)+bank c.x:=by
  obtain ⟨D,E,bs,ts,tr,chain⟩:=ph.trace
  obtain ⟨ctrl,H,X,name,S,Q,V,M,D₀,top,rfl,pkt,nums,lo,hi⟩:=state
  have legal:=pkt.en.en.legal
  obtain ⟨o,j,z,run,d,le,addr,high⟩:=
    a.executeRelay (m:=m) (v:=FiveStore.width S) chain tr
      ⟨ctrl,H,X,name,S,Q,V,M,D₀,top,rfl,pkt,nums,by unfold WordOrbit.Address.Room;omega,rfl,hi⟩
      (beginPhase ph legal mem) room
  refine ⟨o,j,z,run,d,?_,addr⟩
  have ⟨p,h,_⟩:=WordAudit.sizes legal
  unfold physical at h
  have hn:0<u.n:=by omega
  have sw:FiveStore.width S≤u.n:=by
    have q:=pkt.bf.small
    have hw:FiveBound.width u.n≤u.n:=FiveBound.width_iff.mpr (by
      rw [Nat.pow_two];exact Nat.le_mul_of_pos_left _ hn)
    omega
  obtain ⟨_,g,f⟩:=fees recipe hn
  have cad:=Nat.mul_le_mul sw f
  have price:=Nat.mul_le_mul (show reward E≤24*u.n by omega) g
  rw [Nat.mul_assoc 24] at price
  unfold invoice wordCap
  rw [Nat.mul_assoc 26]
  omega

#print axioms Fitted.phaseRelay
end High
end WordAudit.Clock.Agenda.Send
