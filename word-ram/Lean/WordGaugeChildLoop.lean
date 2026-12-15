import WordGaugeChildResident
import WordAuditBindPassage
import WordAuditPopStep

namespace WordAudit.Foreign.Exact.Pane.Children
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortEpoch.Physical.Sparse (bitReal)
open WordRAM Native Ordinary
open WordRAM.Native.Low32.Chrono
open Probe (Lines index)
open WordBootAuxCPU (atPC)
open WordBootGate (save ownEnv captureAt captured)
open WordBootWeightInit (litAt)
open WordOrbit.Address (axes)
open WordRAM.GaugeRelocated (computeAt)
open WordWide (lit)
open WordAudit.Foreign.Exact.Select
open WordRAM.Native.Low32 (Const)
open WordAudit.Clock.Agenda.Shelf (Atlas)
open WordRAM.FieldCPU.Arena (Low bound)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {x y z:Sheet F P}
  {b f pc m r w k j i a top N h D n stop g:Nat} {buf:Nat→Nat→Int}
  {name:Nat→Nat} {mapping:Coord→Option Nat}
  {σ τ υ:State b f} {H Y Z U:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}
  {V:Store} {xs:List Nat} {t:WordAudit.Tick F P}

def arm : List Code :=
  [.lit .labels 1,.lit .scale (-1),.capture .terms (.reg 1),.capture .dig (.reg 17),
   .compute false .blocks (.load .gram (lit 29) .zero .zero),
   .compute false .width (.load .gram (lit 29) .zero (lit 1))]

theorem armRun (L:Lines b pc arm prog)
    (sm:Small b 66) (size:index σ 1=N) (key:index σ 17=j)
    (rr:get H.main .gram 29 0 0=r) (ww:get H.main .gram 29 0 1=w):
    ∃Z q,Run C I prog (atPC σ H pc) (.step (atPC σ Z (pc+6))) q ∧ q≤146 ∧
    Z.main=H.main ∧ Z.aux=H.aux ∧ Spray.Ready Z.env N j ∧
    atReg Z.env .blocks r ∧ atReg Z.env .width w:=by
  have cap (i:Nat) (hi:i≤6):Small b (pc+i):=L.cap.down (by change pc+i≤pc+6;omega)
  have p:Fits b 1:=sm.down (by decide:1≤66)
  have n:Fits b (-1):=sm.down (by decide:1≤66)
  let A:=save H .labels 1
  let B:=save A .scale (-1)
  let D:=save B .terms (labelAt σ (.reg 1))
  let E:=save D .dig (labelAt σ (.reg 17))
  let G:=save E .blocks r
  let R:=save G .width w
  have u:=litAt (C:=C) (I:=I) (σ:=σ) (H:=H) (cap 0 (by decide)) (L.line 0 (by decide)) p
  have v:=litAt (C:=C) (I:=I) (σ:=σ) (H:=A) (cap 1 (by decide)) (L.line 1 (by decide)) n
  have s:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=B) (cap 2 (by decide)) (L.line 2 (by decide))
  have e:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=D) (cap 3 (by decide)) (L.line 3 (by decide))
  have c:Const E.env:=⟨ownEnv H .labels p,ownEnv A .scale n,sm⟩
  have d:Const G.env:=⟨c.one,c.neg,sm⟩
  have a:Eval H.main E.env (.load .gram (lit 29) .zero .zero) r 62:=by
    rw [←rr];exact .load (c.literal _ (by decide)) zero_read zero_read
  have l:Eval H.main G.env (.load .gram (lit 29) .zero (lit 1)) w 64:=by
    rw [←ww];exact .load (d.literal _ (by decide)) zero_read (d.literal _ (by decide))
  have t:=computeAt (C:=C) (I:=I) (σ:=σ) (J:=E) (cap 4 (by decide)) (L.line 4 (by decide)) a a.fits
  have o:=computeAt (C:=C) (I:=I) (σ:=σ) (J:=G) (cap 5 (by decide)) (L.line 5 (by decide)) l l.fits
  have num:atReg R.env .terms N:=by rw [←size];exact ownEnv B .terms (captured σ (.reg 1))
  have kid:atReg R.env .dig j:=by rw [←key];exact ownEnv D .dig (captured σ (.reg 17))
  exact ⟨R,_,.more u (.more v (.more s (.more e (.more t (.one o))))),by decide,rfl,rfl,
    ⟨⟨c.one,c.neg,sm⟩,num,kid⟩,ownEnv E .blocks a.fits,ownEnv G .width l.fits⟩

theorem chain (l:Held σ τ D N) (r:Held τ υ D N) : Held σ υ D N :=
  ⟨fun i si fi=>(r.keep i si fi).trans (l.keep i si fi),r.data.trans l.data,r.out.trans l.out⟩

theorem move (s:Setup σ h D N g k name xs) (f:Held σ τ D N) (atlas:Atlas τ D N g)
    (lo:34<h) (hi:h+5<D+42*N) (cap:Small b (D+63*N+1)):
    Setup τ h D N g k name xs:=by
  have held (i:Nat) (a:guard i) (q:i<D+42*N):index τ i=index σ i:=
    f.keep i (cap.down (by omega)) ⟨a,.inl q⟩
  have bounded (i:Nat) (a:guard i) (q:i≤34):index τ i=index σ i:=held i a (by omega)
  have start:=bounded 25 (by unfold guard;decide) (by decide)
  refine ⟨atlas,s.size,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [held (h+5) (by unfold guard;omega) hi];exact s.ptr
  · rw [held h (by unfold guard;omega) (by omega)];exact s.width
  · exact (bounded 1 (by unfold guard;decide) (by decide)).trans s.orig
  · exact (bounded 14 (by unfold guard;decide) (by decide)).trans s.key
  · exact (bounded 15 (by unfold guard;decide) (by decide)).trans s.count
  · exact (bounded 2 (by unfold guard;decide) (by decide)).trans s.lo
  · obtain ⟨z,m,u,v,p,o⟩:=s.dim
    exact ⟨z,m,(f.keep _ (cap.down (by omega)) (by unfold fence guard;omega)).trans u,
      (f.keep _ cap (by unfold fence guard;omega)).trans v,p,o⟩
  · rw [start];exact s.address
  · rw [start,bounded 24 (by unfold guard;decide) (by decide)];exact s.edge
  rw [start]
  intro d i e
  have l:=(List.getElem?_eq_some_iff.mp e).choose
  have q:Small b (index σ 24):=(σ.ix _).isLt
  have:=s.edge
  have:=s.address
  exact (f.keep _ (q.down (by omega)) (by unfold fence guard;omega)).trans (s.list _ _ e)

theorem afterPop (s:Setup σ h D N g k name xs) (p:Low32.Flat.Pop.Fixed σ τ)
    (lo:34<h) (hi:h+5<D+42*N) (cap:Small b (D+63*N+1)):
    Held σ τ D N ∧ Setup τ h D N g k name xs:=by
  have f:Held σ τ D N:=⟨fun _ sm a=>p.untouched _ sm (by unfold fence guard at a;omega),p.data,p.out⟩
  have at₁:=s.atlas
  have upper:=Clock.Agenda.Shelf.layout (D₀:=D) at₁.okay at₁.small
  have hiN:=at₁.small
  have pos:=at₁.okay
  refine ⟨f,move s f (at₁.keep ?_) lo hi cap⟩
  intro i l u
  unfold Clock.Agenda.Shelf.cells at l
  unfold Clock.Agenda.Shelf.links at u
  unfold Clock.Agenda.Shelf.rbuf Clock.Agenda.Shelf.lbuf Clock.Agenda.Shelf.mark Clock.Agenda.Shelf.links at upper
  exact p.untouched i (cap.down (by omega)) (by omega)

structure Aux (h t:Mem b) : Prop where
  matrix:∀v,v=.digit∨v=.gram→∀i j k,get t v i j k=get h v i j k
  labels:∀i y,y=2∨y=3→get t .label i y 0=get h .label i y 0
  coeff:∀i y z,(y=1∨y=3∨y=4∨y=6)→Small b z→get t .coeff i y z=get h .coeff i y z

theorem Aux.refl {h:Mem b}:Aux h h:=⟨fun _ _ _ _ _=>rfl,fun _ _ _=>rfl,fun _ _ _ _ _=>rfl⟩
theorem Aux.trans {h t s:Mem b} (p:Aux h t) (q:Aux t s):Aux h s:=
  ⟨fun v m i j k=>(q.matrix v m i j k).trans (p.matrix v m i j k),
   fun i y m=>(q.labels i y m).trans (p.labels i y m),
   fun i y z m l=>(q.coeff i y z m l).trans (p.coeff i y z m l)⟩

theorem Aux.table {h t:Mem b} (p:Aux h t) (m₀:Table h V m r w):Table t V m r w:=by
  constructor
  · intro i a j u k c;rw [p.matrix _ (.inl rfl)];exact m₀.digits _ a _ u _ c
  intro i a j u k c;rw [p.matrix _ (.inr rfl)];exact m₀.matrix _ a _ u _ c

theorem auxStep (sm:Small b 66) (t:Stamp.Frame H U j) (q:Keep U.aux Z.aux):
    Aux H.aux Z.aux:=by
  constructor
  · intro v c i j k
    rw [q v i j k (by grind)]
    unfold WordRAM.get
    rw [t.other _ (by grind) (by grind)]
  · intro i y l
    have sy:Small b y:=sm.down (by omega)
    rw [q _ i y 0 (.inr (.inr ⟨.inl rfl,sy,by omega⟩)),
        t.label i y 0 sy small_zero (by omega) (by omega)]
  intro i y z l sz
  have sy:Small b y:=sm.down (by omega)
  rw [q _ i y z (.inr (.inr ⟨.inr rfl,sy,by omega⟩)),t.coeff i y z sy sz (by omega)]

theorem pass (v:Stamp.Data sc u z x buf k j H name mapping top r w N a m V)
    (sm:Small b 66) (ids:∀i∈x.book.cs,Small b i) (fr:Nest.Kept H.main Y.main)
    (ax:Aux H.aux Y.aux): Stamp.Data sc u z x buf k j Y name mapping top r w N a m V:=by
  have cell (i:Nat) (l:i≤66):Small b i:=sm.down l
  have supply:Spray.InputAt Y.main (axes x) name N a:=by
    refine ⟨?_,?_,v.input.inside,v.input.live,v.input.injective,?_,v.input.capacity,v.input.wide⟩
    · intro i li
      rw [fr.block _ (cell _ (by decide)) _ (cell _ (by decide)) (by unfold Nest.safe;decide)]
      exact v.input.present _ li
    · intro i li
      rw [fr.block _ (cell _ (by decide)) _ (cell _ (by decide)) (by unfold Nest.safe;decide)]
      exact v.input.forward _ li
    rw [fr.block _ (cell _ (by decide)) _ small_zero (by unfold Nest.safe;decide)]
    exact v.input.anchor
  have idx:Low32.Chrono.Index Y.main N x.book:=by
    constructor
    · intro i li
      rw [fr.block _ (cell _ (by decide)) _ (ids i li) (.inl (by decide))]
      exact v.idx.first i li
    · intro i li
      rw [fr.block _ (cell _ (by decide)) _ (ids i li) (.inl (by decide))]
      exact v.idx.last i li
    intro i li d ld
    rw [fr.block _ (cell _ (by decide)) _ (ids i li) (.inl (by decide))]
    exact v.idx.bits _ li _ ld
  have rec₀:Low32.Chrono.Record.Data Y.main N x:=by
    intro i li d ld
    unfold Low32.Chrono.Record.Cell
    rw [fr.block _ (cell _ (by decide)) _ (ids i li) (.inl (by decide))]
    exact v.record _ li _ ld
  refine ⟨supply,idx,rec₀,v.ages,v.bound,v.limit,v.rank,v.first,v.head,v.gate,v.size,
    v.small,v.safe,v.ordered,v.bounded,ax.table v.matrix,v.labels,?_,?_,?_,?_⟩
  · intro d ld;rw [ax.coeff _ _ _ (by decide) small_zero];exact v.orientation _ ld
  · intro d ld;rw [ax.coeff _ _ _ (by decide) v.small];exact v.active _ ld
  · intro d ld;rw [ax.coeff _ _ _ (by decide) v.small];exact v.real _ ld
  intro d ld
  obtain ⟨i,t,j,p,o,l,e⟩:=v.place _ ld
  exact ⟨i,t,j,p,o,(ax.labels _ _ (.inl rfl)).trans l,(ax.labels _ _ (.inr rfl)).trans e⟩

structure Family (sc:Scalars P) (u:Input F P) (z x:Sheet F P) (buf:Nat→Nat→Int)
    (k:Nat) (t:WordAudit.Tick F P) (H:File b) (name:Nat→Nat) (mapping:Coord→Option Nat)
    (top r w N a m:Nat) (V:Store):Prop where
  data:∀j∈t.children,Stamp.Data sc u z x buf k j H name mapping top r w N a m V
  ids:∀i∈x.book.cs,Small b i
  size:∀j∈t.children,j<N
  rows:get H.main .gram 29 0 0=r
  width:get H.main .gram 29 0 1=w

theorem Family.next (s:Family sc u z x buf k t H name mapping top r w N a m V)
    (sm:Small b 66) (fr:Nest.Kept H.main Y.main)
    (ax:Aux H.aux Y.aux):Family sc u z x buf k t Y name mapping top r w N a m V:=by
  have e:=fr.block 29 (sm.down (by decide)) 0 small_zero (.inl (by decide))
  exact ⟨fun j mj=>pass (s.data j mj) sm s.ids fr ax,s.ids,s.size,
     (e 0).trans s.rows,(e 1).trans s.width⟩

def code (h pc stop:Nat):List Code:=
  Nest.pop pc stop ++ (arm ++ (Stamp.code (pc+16) ++ stage h (pc+34) pc))

theorem code_size:(code h pc stop).length=34+(Weave.width (socket h)+81):=by
  simp only [code,List.length_append,Stamp.length,stage_len]
  change 10+(6+(18+_))=_
  omega

def item (N g r w:Nat) := 730+513*N+visitPrice N g r w
def fee (N g r w cnt:Nat) := 75+cnt*item N g r w

variable {A:Ready sc u x} {D₀ E:PortLedger.Record} {bill:Bill} {δ:ParityPrice.Lex P}

theorem single
    (track:Tracked u x D₀) (paid:Debit A D₀ y E bill) (issue:Issued u x bill D₀ E t)
    (mj:j∈t.children) (key:t.key=some (k,δ))
    (L:Lines b pc (code h pc stop) prog) (atPc:σ.pc.val=pc)
    (lo:34<h) (hi:h+5<D+42*N) (cap:Small b (D+63*N+1))
    (space:Small b 66) (sz:Small b (n+item N (grand u) r w))
    (low:Low σ n) (lit:Address.static (WordRAM.FieldCPU.erase prog)≤n)
    (s:Setup σ h D N (grand u) k name (axes x))
    (bank:WordOrbit.Raw.LowBank sc (grand u) z.book buf) (pin:WordOrbit.Raw.Stable z.book x)
    (orig:Ready sc u z)
    (fa:Family sc u z x buf k t H name mapping top r w N a m V)
    (entry:index σ 16=name (Notify.entry x k))
    (out:Nest.Output H.main (j::xs).reverse):
    ∃τ Y q,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) q ∧
      τ.pc.val=pc ∧ q≤item N (grand u) r w ∧ Held σ τ D N ∧
      Setup τ h D N (grand u) k name (axes x) ∧ Weave.Reply H.main Y.main u x k t name [j] ∧
      Aux H.aux Y.aux ∧ Nest.Output Y.main xs.reverse ∧ index τ 19=N:=by
  obtain ⟨pops,l⟩:=Notify.segments L
  obtain ⟨load,l⟩:=Notify.segments l
  obtain ⟨stamp,vis⟩:=Notify.segments l
  obtain ⟨τ,Y,pop,at₁,f,child,fr,ax,rest,last,old⟩:=
    Nest.popStep (C:=C) (I:=I) (S:=H) pops atPc space out
  obtain ⟨held,prep⟩:=afterPop s f lo hi cap
  have e₀:Aux H.aux Y.aux:=by rw [ax];exact .refl
  have fam:=fa.next (Y:=Y) space fr e₀
  obtain ⟨U,lq,loadRun,lcost,main,aux,reg,hs,ws⟩:=
    armRun (C:=C) (I:=I) (H:=Y) load space prep.orig child fam.rows fam.width
  have eq:go τ (pc+10)=τ:=(Merge.stepEq (σ:=τ) (pos:=pc+10) at₁ rfl rfl rfl).symm
  have same:Nest.Kept H.main U.main:=by rw [main];exact fr
  have axy:Aux H.aux U.aux:=by rw [aux];exact e₀
  obtain ⟨Z,q,run,cost,cover,res⟩:=Stamp.native (C:=C) (I:=I) (σ:=τ) stamp
    ((fa.next (Y:=U) space same axy).data j mj) reg hs ws
  have begin:Run C I prog ⟨σ,H⟩ (.step ⟨go τ (pc+34),Z⟩) (358+13*j+(lq+q)):=by
    refine pop.append ?_
    have turn:=loadRun.append run
    change Run C I prog ⟨go τ (pc+10),Y⟩ _ _ at turn
    rw [eq] at turn
    exact turn
  have lm:=fa.size j mj
  have lo' :=bound low lit begin
  have lpos:Small b (pc+34):=stamp.cap
  have sx:Setup (go τ (pc+34)) h D N (grand u) k name (axes x):=
    move prep ⟨fun _ _ _=>rfl,rfl,rfl⟩ (prep.atlas.keep (fun _ _ _ =>rfl)) lo hi cap
  have kept16:=held.keep 16 (space.down (by decide)) (by unfold fence guard;omega)
  rw [←main,←cover.main] at rest last
  obtain ⟨υ,B,t',next,pos,charge,hold,atlas,proof,keep,smaller,n19⟩:=
    stageRun (C:=C) (I:=I) (n:=n+(358+13*j+(lq+q))) track paid issue mj key
    vis (idx_eq lpos) lo (cap.down (by omega)) (lpos.down (by omega)) space
    (sz.down (by unfold item;omega)) lo' (Nat.le_trans lit (Nat.le_add_right _ _)) sx
    bank pin orig res (kept16.trans entry) rest last
  have hold':Held τ υ D N:=⟨hold.keep,hold.data,hold.out⟩
  have mem:Nest.Kept H.main Z.main:=by rw [cover.main];exact same
  refine ⟨υ,B,_,begin.append next,pos,by unfold item;omega,chain held hold',
    move sx hold atlas lo hi cap,⟨mem.trans proof.toKept,?_,?_⟩,
    axy.trans (auxStep space cover keep),smaller,n19⟩
  · intro i mi
    have e:i=j:=List.mem_singleton.mp mi
    rw [e];exact proof.now
  intro i si ne
  rw [proof.prior _ si (by simpa using ne),cover.main,main,old]

theorem native
    (track:Tracked u x D₀) (paid:Debit A D₀ y E bill) (issue:Issued u x bill D₀ E t)
    (key:t.key=some (k,δ))
    (L:Lines b pc (code h pc stop) prog) (atPc:σ.pc.val=pc)
    (lo:34<h) (hi:h+5<D+42*N) (cap:Small b (D+63*N+1)) (fin:Small b stop)
    (space:Small b 66) (sz:Small b (n+fee N (grand u) r w xs.length))
    (low:Low σ n) (lit:Address.static (WordRAM.FieldCPU.erase prog)≤n)
    (s:Setup σ h D N (grand u) k name (axes x))
    (bank:WordOrbit.Raw.LowBank sc (grand u) z.book buf) (pin:WordOrbit.Raw.Stable z.book x)
    (orig:Ready sc u z)
    (fa:Family sc u z x buf k t H name mapping top r w N a m V)
    (entry:index σ 16=name (Notify.entry x k)) (dim:index σ 19=N)
    (sub:xs⊆t.children) (out:Nest.Output H.main xs.reverse):
    ∃τ Y q,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) q ∧
      τ.pc.val=stop ∧ q≤fee N (grand u) r w xs.length ∧ Held σ τ D N ∧
      Setup τ h D N (grand u) k name (axes x) ∧ Weave.Reply H.main Y.main u x k t name xs ∧
      Aux H.aux Y.aux ∧ index τ 19=N:=by
  induction xs generalizing σ H n with
  | nil =>
    obtain ⟨pops,_⟩:=Notify.segments L
    obtain ⟨first,_⟩:=Notify.segments pops
    obtain ⟨Z,run,main,aux⟩:=Nest.drained (C:=C) (I:=I) (S:=H) first atPc space out
    have hold:Held σ (go σ stop) D N:=⟨fun _ _ _=>rfl,rfl,rfl⟩
    refine ⟨_,_,_,run,idx_eq fin,by simp [fee],hold,
      move s hold (s.atlas.keep (fun _ _ _=>rfl)) lo hi cap,?_,?_,dim⟩
    · rw [main];exact .nil
    rw [aux];exact .refl
  | cons j xs ih =>
    have amount:fee N (grand u) r w (j::xs).length=
        item N (grand u) r w+fee N (grand u) r w xs.length:=by
      simp only [fee,List.length_cons,Nat.succ_mul];omega
    rw [amount] at sz ⊢
    have mj:j∈t.children:=sub (by simp)
    obtain ⟨τ,Y,q,run,pos,bill,hold,setup,reply,cov,stack,n19⟩:=
      single (C:=C) (I:=I) track paid issue mj key L atPc lo hi cap space
        (sz.down (by omega)) low lit s bank pin orig fa entry out
    have bound₁:Low τ (n+q):=bound (s:=⟨σ,H⟩) (t:=⟨τ,Y⟩) low lit run
    have entry₁: index τ 16=name (Notify.entry x k):=
      (hold.keep 16 (space.down (by decide)) (by unfold fence guard;omega)).trans entry
    obtain ⟨υ,Z,cost,go,loc,fee₀,kept,ready,replies,stable,num⟩:=
      ih (H:=Y) (n:=n+q) pos (sz.down (by omega)) bound₁ (Nat.le_trans lit (Nat.le_add_right _ _))
        setup (fa.next space reply.toKept cov) entry₁ n19
        (fun _ h=>sub (List.mem_cons_of_mem _ h)) stack
    exact ⟨υ,Z,_,run.append go,loc,by omega,chain hold kept,ready,
       reply.cons (Y:=Z) replies (fa.ids _ (fa.data j mj).rank),cov.trans stable,num⟩

#print axioms native
end WordAudit.Foreign.Exact.Pane.Children

