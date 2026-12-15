import WordAuditBindMaster
import WordGrowDeckClose
import WordGaugeChildQueue
import WordGaugeChildFamily
-- WordAuditBindApply.lean
namespace WordAudit.Anchor.Primer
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
  {b k d i j l N:Nat} {name:Nat→Nat} {h:Mem b} {t:WordAudit.Tick F P} {δ:ParityPrice.Lex P}

open WordAudit.Pairs
open WordRAM.Native.Low32.Salary.Gather (desc)
open WordOrbit.Raw (Stable LowBank)
open Chrono
open Flat hiding axes
open PortChart.Exit.Reopen Reopen.Gauge Reopen.Gauge.Heritage
variable {N r w top m base K:Nat} {V:Store} {M:Nat→Int} {H Y:File b} {buf:Nat→Nat→Int}



variable (s:Master sc u z x buf k t H name top r w N base m V)
include s
theorem Master.finger :
    Switch.Finger H.main k (Foreign.Notify.entry x k) := by
  have mk:k∈x.book.cs:=s.real.sites.mem
  have plus:x.pre.line.desk.s.g.role (x.book.stalk k)=.plus:=
    (s.real.pre.state.mounted.st.flag s.real.sites.mem s.real.sites.pay).2
  have live:x.book.stalk k∈axes x.pre:=s.real.pre.state.mounted.st.armed.ready.live.live plus
  obtain ⟨left,right⟩:=s.tabs.sides _ mk
  refine ⟨_,_,x.pre.line.desk.s.g.block (x.book.stalk k)+1,s.aim.low.down left,
    s.aim.low.down right,?_,?_,?_,s.gates _ plus⟩
  · simpa [Ingest.dir] using s.tabs.all.first _ mk
  · simpa [Ingest.dir] using s.tabs.all.last _ mk
  have bit₁:=s.tabs.all.bits k mk _ left
  unfold Ingest.dir Ingest.bit at bit₁
  have get₁:=s.tracks _ (s.aim.live _ live)
  rw [Tint.number,ite_eq_left live] at get₁
  rw [bit₁]
  unfold Books.stalk at get₁ ⊢
  cases val:x.book.sets k (x.book.link k).1 <;> simpa [val] using get₁

theorem Master.switch :
    Switch.Evidence H.main k (name (Foreign.Notify.entry x k)):=by
  obtain ⟨i,j,v,si,sj,one,two,on,e⟩:=s.finger
  exact ⟨i,j,v,Foreign.Notify.entry x k,si,sj,one,two,on,e,
    s.input.forward _ (Stripe.identities s.real s.same).1⟩

theorem Master.tip (frame:Nest.Kept H.main Y.main) :
    Shuttle.Apex Y.main k (name (x.book.tip k)):=by
  have mk:k∈x.book.cs:=s.real.sites.mem
  obtain ⟨left,right⟩:=s.tabs.sides _ mk
  have yp:=s.tabs.transport s.aim.lit frame
  refine ⟨_,_,s.aim.low.down left,s.aim.low.down right,?_,?_,?_⟩
  · simpa [Ingest.dir] using yp.all.first _ mk
  · simpa [Ingest.dir] using yp.all.last _ mk
  have bit₁:=yp.all.bits k mk _ left
  unfold Ingest.dir Ingest.bit at bit₁
  rw [frame.block 8 (s.aim.lit.down (by decide)) 13 (s.aim.lit.down (by decide)) (by unfold Nest.safe; decide),
    bit₁,←s.input.forward _ (Stripe.identities s.real s.same).2]
  unfold Books.tip
  cases x.book.sets k (x.book.link k).1 <;> simp

theorem Master.loaded :
    Loaded H x.book k (Foreign.Notify.entry x k) base (grand u) r w V m (delta u x k):=by
  obtain ⟨_,bank⟩:=s.center
  obtain ⟨left,right,eq⟩:=doorRows s.orig s.low s.stable s.real.pre s.real.sites s.valid bank s.cover
  have mk:k∈x.book.cs:=s.real.sites.mem
  exact ⟨s.sr,s.sw,s.finger,s.tabs.all.first _ mk,s.tabs.all.last _ mk,
    s.tabs.all.bits _ mk _ (s.tabs.sides _ mk).1,s.input.anchor,s.capacity,left,right,
    s.table,s.pos,s.aim.low.down s.size,s.fit,eq,s.norm,fun i _=>(pulse s.real.pre s.real.sites).1 i⟩

theorem Master.carry (main:Y.main=H.main) (aux:Y.aux=H.aux) :
    Master sc u z x buf k t Y name top r w N base m V:=by
  exact ⟨s.real,s.same,s.auth,s.age,s.range,s.cap,s.size,s.cut,main ▸ s.aim,main ▸ s.tabs,main ▸ s.routes,
    main ▸ s.tracks,main ▸ s.gates,main ▸ s.input,s.orig,s.low,s.stable,s.valid,s.rev,s.cover,s.center,
    main ▸ s.sr,main ▸ s.sw,s.capacity,aux ▸ s.table,s.pos,s.fit,s.norm,s.safe⟩

#print axioms Master.loaded
#print axioms Master.switch
#print axioms Master.tip
end WordAudit.Anchor.Primer
-- WordAuditBindLine.lean
namespace WordAudit.Anchor.Primer
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open FieldCPU.Repair.Reseat (At)
open Probe (Lines index)
open Foreign.Exact.Pane (socket)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
variable {h pc b:Nat} {prog:List Code}

def stopAt (h pc:Nat):=pc+1205+(120+Foreign.Weave.width (socket h))
def line (h pc:Nat):List Code:=Foreign.Weave.Decking.primeAt h pc ++
  (issue (pc+1176) ++ (Foreign.Exact.Pane.Children.full h (pc+1205) (stopAt h pc) ++
    (Stripe.prepare ++ Foreign.Weave.Decking.finalAt (stopAt h pc+8))))
def width (h:Nat):=1340+Foreign.Weave.width (socket h)
def bill (N g r w c:Nat):=15000*(N+1)+Foreign.Exact.Pane.Children.total N g r w c

theorem issueLen (pc:Nat):(issue pc).length=29:=rfl
theorem prepLen:Stripe.prepare.length=8:=rfl

theorem lineSize (h pc:Nat):(line h pc).length=width h:=by
  simp only [line,List.length_append,Foreign.Weave.Decking.primeLen,issueLen,
    Foreign.Exact.Pane.Children.full_size,prepLen,Foreign.Weave.Decking.finalLen,width]
  omega

theorem decode (site:At pc (line h pc) prog) (limit:Small b (pc+width h)):
    At pc (Foreign.Weave.Decking.primeAt h pc) prog ∧
    Lines b (pc+1176) (issue (pc+1176)) prog ∧
    Lines b (pc+1205) (Foreign.Exact.Pane.Children.full h (pc+1205) (stopAt h pc)) prog ∧
    Lines b (stopAt h pc) Stripe.prepare prog ∧
    At (stopAt h pc+8) (Foreign.Weave.Decking.finalAt (stopAt h pc+8)) prog:=by
  unfold line at site
  obtain ⟨a,r⟩:=site.split (Foreign.Weave.Decking.primeLen _ _)
  obtain ⟨c,r⟩:=r.split (issueLen _)
  obtain ⟨d,r⟩:=r.split Foreign.Exact.Pane.Children.full_size
  obtain ⟨e,f⟩:=r.split prepLen
  exact ⟨a,c.lines (issueLen _) (limit.down (by unfold width;omega)),
    d.lines Foreign.Exact.Pane.Children.full_size (limit.down (by unfold width;omega)),
    e.lines prepLen (limit.down (by unfold width;omega)),f⟩

#print axioms decode
end WordAudit.Anchor.Primer
-- WordAuditBindCharged.lean
namespace WordAudit.Anchor.Primer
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
  {a : Ready sc u x} {ev : Bill} {D E : Record}
  {b k d i j l N:Nat} {name:Nat→Nat} {hh:Mem b} {t:WordAudit.Tick F P} {δ:ParityPrice.Lex P}

open WordAudit.Pairs
open WordRAM.Native.Low32.Salary.Gather (desc)
open WordOrbit.Raw (Stable LowBank)
open Chrono
open WordRAM.Ordinary
open Probe (Lines index)
open PortChart.Exit.Reopen Reopen.Gauge Reopen.Gauge.Heritage
variable {N r w top m base K:Nat} {V:Store} {M:Nat→Int} {H Y:File b} {buf:Nat→Nat→Int}




open FieldCPU.Repair.Reseat (At)
open WordBootAuxCPU (atPC)
open FieldCPU.Arena (Low)
open Foreign.Weave (Capped)
open Foreign.Exact.Pane (Setup Held fence)
open Foreign.Exact.Pane.Children (total)
variable {f₀ pc h addr n:Nat} {σ τ:State b f₀} {C:Codec F f₀} {I:InputROM b f₀} {prog:List Code}

structure Posted (sc:Scalars P) (u:Input F P) (x:Sheet F P) (k:Nat) (t:WordAudit.Tick F P)
    (H Y:File b) (name:Nat→Nat) (N m r w K:Nat) (V:Store) (M:Nat→Int):Prop where
  arms:Build.Arms Y.env N k (grand u)
  kept:Nest.Kept H.main Y.main
  replies:∀j∈t.children,WordRAM.get Y.main .gram 8 22 j=Nest.encode (response u x j k t name)
  backed:Stripe.Backed Y.aux V M m r w K (grand u)
  witness:Witness sc u x k Y.aux name

def mid (N g r w c:Nat):=409+303*g+total N g r w c+(172+74*g)

theorem middle (site:At pc (line h pc) prog) (limit:Small b (pc+width h))
    (s:Master sc u z x buf k t H name top r w N base m V)
    (track:Tracked u x D) (paid:Debit a D y E ev) (origin:Issued u x ev D E t)
    (key:t.key=some (k,δ)) (count:x.book.cs.length≤N)
    (lo:40<h) (hd:h≤addr) (cap:Small b (addr+63*N+1)) (floor:∀i,(M i).natAbs≤K)
    (low:Low σ n) (lit:Address.static (WordRAM.FieldCPU.erase prog)≤n)
    (start:σ.pc.val=pc+1176)
    (setup:Setup σ h addr N (grand u) k name (axes x))
    (entry:index σ 16=name (Foreign.Notify.entry x k)) (dim:index σ 19=N)
    (sz:Small b (n+mid N (grand u) r w t.children.length)):
    ∃τ Y q,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) q ∧ q≤mid N (grand u) r w t.children.length ∧
      τ.pc.val=stopAt h pc+8 ∧ Held σ τ addr N ∧ Clock.Agenda.Shelf.Atlas τ addr N (grand u) ∧
      index τ 19=N ∧ Posted sc u x k t H Y name N m r w K V M:=by
  obtain ⟨_,il,cl,sl,_⟩:=decode site limit
  have small:=s.aim.lit
  have gt:=setup.atlas.okay
  have thin:=setup.atlas.small
  have data:=s.loaded
  obtain ⟨B,q,beginning,rate,im⟩:=charged (C:=C) (I:=I) il small setup.count setup.key data
  have pt:atPC σ H (pc+1176)=⟨σ,H⟩:=by
    have p:idx b (pc+1176)=σ.pc:=Fin.ext ((idx_eq (limit.down (by unfold width;omega))).trans start.symm)
    simp only [atPC,go,p]
  rw [pt] at beginning
  let θ:=go σ (pc+1205)
  have atθ:θ.pc.val=pc+1205:=idx_eq (limit.down (by unfold width;omega))
  have fin:Small b (stopAt h pc+8):=limit.down (by unfold width stopAt;omega)
  have next:Setup θ h addr N (grand u) k name (axes x):=
    Foreign.Exact.Pane.Children.move setup ⟨fun _ _ _=>rfl,rfl,rfl⟩
      (setup.atlas.keep (fun _ _ _=>rfl)) (by omega) (by omega) cap
  have narrow:Small b (n+total N (grand u) r w t.children.length):=sz.down (by unfold mid;omega)
  obtain ⟨υ,A,p,loop,atY,price,held,up,keep,ans,aux,dimY⟩:=
    Foreign.Exact.Pane.Children.run (C:=C) (I:=I) track paid origin key cl atθ
      (by omega) (by omega) cap (fin.down (by omega)) small narrow (show Low θ n from low) lit
      next s.low s.stable s.orig (family s im) entry dim (im.main ▸ s.tabs) count
  have keep₀:Nest.Kept H.main A.main:=im.main ▸ keep
  have here:index υ 16=name (Foreign.Notify.entry x k):=
    (held.keep 16 (small.down (by decide)) (by unfold Foreign.Exact.Pane.fence Foreign.Exact.Pane.guard;omega)).trans entry
  have full (d:Nat)(hd:d<grand u):∃c,desc w (grand u) c=some d:=by
    obtain ⟨i,j,_,_,st,_⟩:=im.chart d hd
    exact ⟨_,st⟩
  obtain ⟨Z,j,path,fee,arms,same,back,wit⟩:=
    Stripe.actual (C:=C) (I:=I) (S:=A) s.real s.same s.age data.eq full sl atY small
      up.key dimY up.count here (s.tip keep₀) (aux.table im.table) s.norm floor
      (fun i hl=>(aux.coeff _ 6 0 (by decide) small_zero).trans (im.paid i hl))
  exact ⟨_,Z,_,(beginning.append loop).append path,by unfold mid;omega,idx_eq fin,
    ⟨held.keep,held.data,held.out⟩,up.atlas.keep (fun _ _ _=>rfl),dimY,
    ⟨arms,same ▸ keep₀,same ▸ ans,back,wit⟩⟩

#print axioms middle
end WordAudit.Anchor.Primer
-- WordAuditBindIssued.lean
namespace WordAudit.Anchor.Primer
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
  {a : Ready sc u x} {ev : Bill} {D E : Record}
  {b k d i j l N:Nat} {name:Nat→Nat} {hh:Mem b} {t:WordAudit.Tick F P} {δ:ParityPrice.Lex P}

open WordAudit.Pairs
open WordRAM.Native.Low32.Salary.Gather (desc)
open WordOrbit.Raw (Stable LowBank)
open Chrono
open WordRAM.Ordinary
open Probe (Lines index)
open PortChart.Exit.Reopen Reopen.Gauge Reopen.Gauge.Heritage
variable {N r w top m base K:Nat} {V:Store} {M:Nat→Int} {H Y:File b} {buf:Nat→Nat→Int}




open FieldCPU.Repair.Reseat (At)
open WordBootAuxCPU (atPC)
open FieldCPU.Arena (Low)
open Foreign.Weave (Capped)
open Foreign.Exact.Pane (Setup Held fence)
open Foreign.Exact.Pane.Children (total)
variable {f₀ pc h addr n:Nat} {σ τ:State b f₀} {C:Codec F f₀} {I:InputROM b f₀} {prog:List Code}

open StencilPort (header)
open Foreign.Weave (OnHeader)
open StencilRelink (Buffer)
open Clock.Agenda.Shelf (Atlas)
open FieldCPU.Arena (Shown)
open RollCode (Tape)
variable {B W:Nat} {S:FiveStore.Store F} {T:TensorBlocks.Table} {X:Tape F} {G:Ctrl F P}

theorem issued (C:Codec F f₀) (I:InputROM b f₀)
    (site:At pc (line (header T) pc) prog) (limit:Small b (pc+width (header T))) (start:σ.pc.val=pc)
    (s:Master sc u z x buf k t H name top r w N base m V)
    (track:Tracked u x D) (paid:Debit a D y E ev) (origin:Issued u x ev D E t)
    (key:t.key=some (k,δ)) (count:x.book.cs.length≤N) (len:(axes x).length≤6*grand u)
    (dir:Pane.Directory b B addr N X x.line name) (st:Clock.Bind.Primed C G T addr N u X n k σ)
    (cache:Buffer T S N W addr X) (atlas:Atlas σ addr N (grand u))
    (lo:40<header T) (hd:header T≤addr) (high:addr+64*N≤X.ix (header T+1))
    (floor:∀i,(M i).natAbs≤K) (lit:Address.static (FieldCPU.erase prog)≤n)
    (sz:Small b (n+bill N (grand u) r w t.children.length)):
    ∃τ Y q,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) q ∧ q≤bill N (grand u) r w t.children.length ∧
      τ.pc.val=pc+width (header T) ∧
      Shown C G T N addr X τ (n+bill N (grand u) r w t.children.length) ∧
      OnHeader τ X addr N ∧ Atlas τ addr N (grand u) ∧
      index τ 19=N ∧ index τ 26=addr+60*N ∧ Posted sc u x k t H Y name N m r w K V M:=by
  have thin:=atlas.small
  have gt:=atlas.okay
  obtain ⟨p,_,_,_,endAt⟩:=decode site limit
  have room:Small b (addr+63*N+1):=sz.down (by
    have baseBound:=st.shown.low (header T+5) (atlas.room.down (by omega))
    rw [st.shown.keep _ (atlas.room.down (by omega)) (by unfold FieldCPU.Arena.pinned;omega)] at baseBound
    have:=cache.ptr
    unfold bill;omega)
  have arithmetic:Foreign.Weave.Decking.primeFee N + mid N (grand u) r w t.children.length+7≤
      bill N (grand u) r w t.children.length:=by
    unfold Foreign.Weave.Decking.primeFee mid bill;omega
  obtain ⟨θ,J,j,first,pay,where₁,setup,capped,saved,en,dim,addr₀,kept,data,out,main,aux⟩:=
    Foreign.Weave.Decking.prime C I H p (limit.down (by unfold width;omega)) start
      s.auth s.auth.state.even s.age s.range len dir st cache atlas lo hd s.switch
      (s.input.live _ (Stripe.identities s.real s.same).1) (sz.down (by omega))
  have low:Low θ (n+Foreign.Weave.Decking.primeFee N):=by
    intro i
    have d:=capped i.val
    rw [index,show idx b i.val=i from Fin.ext (idx_eq i.isLt)] at d
    exact d
  have data₀:=s.carry (Y:=J) main aux
  have lit₀:=Nat.le_trans lit (Nat.le_add_right n (Foreign.Weave.Decking.primeFee N))
  obtain ⟨υ,Y,p₀,inside,fee,where₂,held,now,number,posted⟩:=
    middle (C:=C) (I:=I) site limit data₀ track paid origin key count lo hd room floor low lit₀
      where₁ setup en dim (sz.down (by omega))
  have low₂:=FieldCPU.Arena.bound (s:=⟨θ,J⟩) low lit₀ inside
  let o:=n+bill N (grand u) r w t.children.length-7
  have closed:o+7=n+bill N (grand u) r w t.children.length:=by unfold o;omega
  have control:Capped (index υ) o:=fun i=>(low₂ (idx b i)).trans (by unfold o;omega)
  obtain ⟨τ,j₀,finish,short,where₃,shown,look,current,v₀,v₁,_,_⟩:=
    Foreign.Weave.Decking.close C I Y endAt (limit.down (by unfold width stopAt;omega)) where₂
      st lo hd high saved addr₀ kept data out held now number control (by rw [closed];exact sz)
  rw [closed] at shown
  have ticket:Posted sc u x k t H Y name N m r w K V M:=
    ⟨posted.arms,main ▸ posted.kept,posted.replies,posted.backed,posted.witness⟩
  exact ⟨τ,Y,_,(first.append inside).append finish,by omega,
    by unfold width;unfold stopAt at where₃;omega,shown,look,current,v₀,v₁,ticket⟩

#print axioms issued
end WordAudit.Anchor.Primer
