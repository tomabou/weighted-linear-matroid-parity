import WordAuditBindFast
import WordClockPrimerWarm
import WordAuditFacade
import WordFieldRange
import WordAuditResult
import WordCPUMixed
import WordBootAuxCPU
import WordAuditLane
import WordBasisLaunch
import WordSalaryGather
-- WordAuditBindAperture.lean
namespace WordAudit.Foreign.Exact.Pane
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open WordAudit.Clock.Agenda
open WordAudit.Clock.Agenda.Shelf (cells span lbuf rbuf height links mark Atlas)
open Probe (index Lines)
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
variable {b f pc n D N g h i j k d p q m z:Nat} {s t:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}

def park:=copy 8 25 ⋈ₛ copy 9 24 ⋈ₛ copy 19 1 ⋈ₛ copy 20 1 ⋈ₛ copy 27 14 ⋈ₛ copy 28 15 ⋈ₛ copy 29 16 ⋈ₛ copy 32 17 ⋈ₛ copy 33 24 ⋈ₛ copy 34 25

theorem park_ok (s:Slots):
    ∃t,Paint park s t 10 ∧ t 8=s 25 ∧ t 9=s 24 ∧ t 19=s 1 ∧ t 20=s 1 ∧ t 27=s 14 ∧ t 28=s 15 ∧ t 29=s 16 ∧ t 32=s 17 ∧ t 33=s 24 ∧ t 34=s 25 ∧
      ∀i,i≠8→i≠9→i≠19→i≠20→i≠27→i≠28→i≠29→i≠32→i≠33→i≠34→t i=s i:=by
  refine ⟨_,⟨_,(Draw.join (Draw.op _ (.mov (.reg 8) (.reg 25))) (Draw.join (Draw.op _ (.mov (.reg 9) (.reg 24))) (Draw.join (Draw.op _ (.mov (.reg 19) (.reg 1))) (Draw.join (Draw.op _ (.mov (.reg 20) (.reg 1))) (Draw.join (Draw.op _ (.mov (.reg 27) (.reg 14))) (Draw.join (Draw.op _ (.mov (.reg 28) (.reg 15))) (Draw.join (Draw.op _ (.mov (.reg 29) (.reg 16))) (Draw.join (Draw.op _ (.mov (.reg 32) (.reg 17))) (Draw.join (Draw.op _ (.mov (.reg 33) (.reg 24))) (Draw.op _ (.mov (.reg 34) (.reg 25)))))))))))),by decide⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro i n8 n9 n19 n20 n27 n28 n29 n32 n33 n34
  simp [action,WordAudit.Foreign.Weave.target,port,write,n8,n9,n19,n20,n27,n28,n29,n32,n33,n34]

def claim:=copy 9 7 ⋈ₛ copy 17 14 ⋈ₛ copy 14 27 ⋈ₛ copy 15 28 ⋈ₛ copy 16 29 ⋈ₛ copy 18 32 ⋈ₛ copy 24 33 ⋈ₛ copy 25 34

theorem claim_ok (s:Slots):
    ∃t,Paint claim s t 8 ∧ t 9=s 7 ∧ t 17=s 14 ∧ t 14=s 27 ∧ t 15=s 28 ∧ t 16=s 29 ∧ t 18=s 32 ∧ t 24=s 33 ∧ t 25=s 34 ∧
      ∀i,i≠9→i≠17→i≠14→i≠15→i≠16→i≠18→i≠24→i≠25→t i=s i:=by
  refine ⟨_,⟨_,(Draw.join (Draw.op _ (.mov (.reg 9) (.reg 7))) (Draw.join (Draw.op _ (.mov (.reg 17) (.reg 14))) (Draw.join (Draw.op _ (.mov (.reg 14) (.reg 27))) (Draw.join (Draw.op _ (.mov (.reg 15) (.reg 28))) (Draw.join (Draw.op _ (.mov (.reg 16) (.reg 29))) (Draw.join (Draw.op _ (.mov (.reg 18) (.reg 32))) (Draw.join (Draw.op _ (.mov (.reg 24) (.reg 33))) (Draw.op _ (.mov (.reg 25) (.reg 34)))))))))),by decide⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro i n9 n17 n14 n15 n16 n18 n24 n25
  simp [action,WordAudit.Foreign.Weave.target,port,write,n9,n17,n14,n15,n16,n18,n24,n25]


def socket (h:Nat):=park ⋈ₛ Primer.script h ⋈ₛ claim
def expense (N:Nat):=10+(Primer.expense N+8)
def guard (i:Nat):=i≤2 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=24 ∨ i=25 ∨ i=30 ∨ i=31 ∨ 34<i

structure Loaded (s t:Slots) (D N g:Nat):Prop where
  head:t 6=s 25
  tail:t 9=s 24
  zero:t 2=0
  base:t 11=Shelf.cells D N
  stop:t 12=Shelf.cells D N+(5*span g-5)
  active:t 8=WordAudit.Foreign.Exact.Agenda.seed (height g) (lbuf D N g) (rbuf D N g)
  left:t 13=rbuf D N g
  right:t 17=rbuf D N g+span g
  start:t 21=t 8
  endAt:t 22=t 8+span g
  cut:t 18=s 17
  num:t 19=N
  frame:∀i,guard i→t i=s i

theorem swapSeed (d p q:Nat):
    WordAudit.Foreign.Exact.Agenda.seed d p q=WordAudit.Clock.Agenda.seed d p q:=by
  induction d generalizing p q with
  | zero=>rfl
  | succ d ih=>exact ih q p

theorem fit (hi:34<h):peak (socket h)≤h+5:=by
  have u:=Primer.upper h (by omega)
  change max (peak park) (max (peak (Primer.script h)) (peak claim))≤h+5
  have a:peak park≤34:=by decide
  have d:peak claim≤34:=by decide
  omega

theorem prep (hi:34<h) (dock:s (h+5)+N=D) (width:s h=N)
    (lo:34<D+63*N) (g0:s (D+63*N)=z) (g1:s (D+63*N+1)=z+m)
    (small:m≤N) (eqg:z+m+2*m=g) (pos:0<g) (thin:32*g≤N) (zero:s 2=0) (num:s 1=N):
    ∃t,Paint (socket h) s t (expense N) ∧ Loaded s t D N g:=by
  obtain ⟨u,a,h8,h9,h19,h20,h27,h28,h29,h32,h33,h34,kept⟩:=park_ok s
  have away (i:Nat) (l:i≤2 ∨ i=30 ∨ i=31 ∨ 34<i) :u i=s i:=
    kept i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  obtain ⟨v,p,r⟩:=Primer.arrange (h:=h) (p:=0) (s:=u) (by omega)
    (by rw [away _ (by omega),dock]) ((away _ (by omega)).trans width) (h19.trans num)
    (by omega) ((away _ (by omega)).trans g0) ((away _ (by omega)).trans g1) small eqg pos thin
    ((away _ (by omega)).trans zero) (by rw [h20,num,Nat.zero_add]) (by omega)
  obtain ⟨t,c,v9,v17,v14,v15,v16,v18,v24,v25,z'⟩:=claim_ok v
  have e (i:Nat) (n:i≠9 ∧ i≠17 ∧ i≠14 ∧ i≠15 ∧ i≠16 ∧ i≠18 ∧ i≠24 ∧ i≠25):t i=v i:=
    z' i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hi' (i:Nat) (j:26<i):v i=u i:=r.unchanged _ (.inl (.inr (.inr j)))
  refine ⟨t,a.join (p.join c),?_,?_,?_,?_,?_,?_,?_,v17.trans r.rEnd,?_,?_,?_,?_,?_⟩
  · rw [e _ (by decide),r.first,h8]
  · rw [v9,r.last,h9]
  · rw [e _ (by decide),r.zero]
  · rw [e _ (by decide),r.base]
  · rw [e _ (by decide),r.stop]
  · rw [e _ (by decide),r.active,swapSeed]
  · rw [e _ (by decide),r.r]
  · rw [e _ (by decide),e 8 (by decide),r.begin]
  · rw [e _ (by decide),e 8 (by decide),r.edge]
  · rw [v18,hi' _ (by decide),h32]
  · rw [e _ (by decide),r.unchanged _ (.inl (by unfold Primer.safe;decide)),h19,num]
  intro i ok
  rcases ok with l|rfl|rfl|rfl|rfl|rfl|l
  · rw [e _ (by omega),r.unchanged _ (.inl (.inl l)),away _ (by omega)]
  · rw [v14,hi' _ (by decide),h27]
  · rw [v15,hi' _ (by decide),h28]
  · rw [v16,hi' _ (by decide),h29]
  · rw [v24,hi' _ (by decide),h33]
  · rw [v25,hi' _ (by decide),h34]
  rw [e _ (by omega),hi' _ (by omega),away _ (by omega)]

#print axioms prep
end WordAudit.Foreign.Exact.Pane
-- WordAuditBindLanding.lean
namespace WordAudit.Foreign.Exact.Pane
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open WordAudit.Clock.Agenda
open WordAudit.Clock.Agenda.Shelf (cells span lbuf rbuf height links mark Atlas)
open Probe (index Lines)
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
variable {b f pc n D N g h i j k d p q m z:Nat} {s t:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}


variable {xs:List Nat} {name:Nat→Nat} {a:Nat}
structure Setup (σ:State b f) (h D N g k:Nat) (name:Nat→Nat) (xs:List Nat) :Prop where
  atlas:Atlas σ D N g
  size:xs.length≤6*g
  ptr:index σ (h+5)+N=D
  width:index σ h=N
  orig:index σ 1=N
  key:index σ 14=k
  count:index σ 15=g
  lo:index σ 2=0
  dim:∃z m,index σ (D+63*N)=z ∧ index σ (D+63*N+1)=z+m ∧ m≤N ∧ z+m+2*m=g
  address:D+48*N≤index σ 25
  edge:index σ 25+xs.length=index σ 24
  list:Merge.Loaded σ (index σ 25) name xs

structure Board (σ:State b f) (D N g k:Nat) (name:Nat→Nat) (xs:List Nat) :Prop where
  shape:Select.ShapeD σ (Shelf.cells D N) (lbuf D N g) (rbuf D N g) 0 k g (height g) (span g)
  deck:Merge.Deck σ 6 name xs xs.length
  hi:Small b (index σ 8+xs.length)
  low:22<index σ 8
  pos:index σ 21=index σ 8
  last:index σ 22=index σ 8+span g

def fence (D N i:Nat):=guard i ∧ (i<D+42*N ∨ D+48*N≤i)
structure Held (σ τ:State b f) (D N:Nat) :Prop where
  keep:∀i,Small b i→fence D N i→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem pattern (d p q n:Nat):WordAudit.Foreign.Exact.Agenda.agenda d p q n=
    WordAudit.Clock.Agenda.agenda d p q n:=by
  induction d generalizing p q n with
  | zero=>rfl
  | succ d ih=>rw [WordAudit.Foreign.Exact.Agenda.agenda,WordAudit.Clock.Agenda.agenda];rw [ih,ih];rfl

theorem moved (st:Setup σ h D N g k name xs) (e:Loaded (index σ) t D N g)
    (same:∀i,Small b i→index τ i=t i):Board τ D N g k name xs:=by
  have at₁:=st.atlas
  have ss:=Shelf.small g at₁.okay
  have nr:=at₁.small
  have cp:=at₁.room
  have ub:=Shelf.layout (D₀:=D) at₁.okay nr
  have low:34<Shelf.cells D N:=by unfold Shelf.cells;omega
  have lp:Shelf.cells D N<lbuf D N g:=by unfold lbuf mark Shelf.links;omega
  have lq:lbuf D N g≤rbuf D N g:=by unfold rbuf;omega
  have limit:Small b 34:=cp.down (by omega)
  have atSmall (i:Nat) (hi:i≤34):index τ i=t i:=same i (limit.down hi)
  let P:=lbuf D N g
  let Q:=rbuf D N g
  let b₀:=Shelf.cells D N
  let seq:=WordAudit.Foreign.Exact.Agenda.agenda (height g) P Q (span g)
  have view:seq=WordAudit.Clock.Agenda.agenda (height g) P Q (span g):=pattern _ _ _ _
  have size:seq.length=5*span g-5:=by
    rw [view]
    have q:=WordAudit.Clock.Agenda.agenda_size (height g) P Q (span g)
    unfold Shelf.span at *
    omega
  have lam:b₀+seq.length≤P:=by
    unfold P b₀ lbuf mark Shelf.links;omega
  have src:index τ 8=WordAudit.Foreign.Exact.Agenda.seed (height g) P Q:=
    (atSmall _ (by decide)).trans e.active
  have alt:index τ 8=P ∨ index τ 8=Q:=by rw [src];exact Select.eitherD _ _ _
  change Q+span g≤D+48*N at ub
  change 34<b₀ at low
  change b₀<P at lp
  change P≤Q at lq
  have first:index τ 6=index σ 25:=(atSmall _ (by decide)).trans e.head
  have edge:index τ 6+xs.length=index τ 9:=by rw [first,st.edge,atSmall 9 (by decide),e.tail]
  have xlen:=st.size
  have base:=st.address
  refine ⟨⟨⟨by change 12<b₀;omega,cp.down (by change b₀+seq.length≤D+48*N;omega),(atSmall 11 (by decide)).trans e.base,?_⟩,
    ?_,⟨lam,by change b₀+seq.length≤Q;omega,cp.down (by change P+Shelf.span g≤D+48*N;omega),cp.down ub,.inl (Nat.le_refl _)⟩,
    (atSmall 13 (by decide)).trans e.left,(atSmall 17 (by decide)).trans e.right,
    (atSmall 14 (by decide)).trans ((e.frame _ (by unfold guard;decide)).trans st.key),
    (atSmall 15 (by decide)).trans ((e.frame _ (by unfold guard;decide)).trans st.count),
    src,by omega,by omega⟩,⟨by omega,edge,.inr (by omega),?_⟩,
    cp.down (by omega),by omega,?_,?_⟩
  · intro j i hit
    change seq[j]?=some i at hit
    have jl:=(List.getElem?_eq_some_iff.mp hit).choose
    rw [view] at hit
    change index τ (b₀+j)=i
    rw [same _ (cp.down (by omega)),e.frame _ (by unfold guard;omega)]
    exact at₁.data _ _ hit
  · change index τ 12=b₀+seq.length
    rw [size,atSmall 12 (by decide),e.stop]
  · intro j i hit
    have jl:=(List.getElem?_eq_some_iff.mp hit).choose
    have sm:Small b (index σ 24):=(σ.ix _).isLt
    have endAt:=st.edge
    rw [first,same _ (sm.down (by omega)),e.frame _ (by unfold guard;omega)]
    exact st.list _ _ hit
  · rw [atSmall 21 (by decide),atSmall 8 (by decide),e.start]
  rw [atSmall 22 (by decide),atSmall 8 (by decide),e.endAt]

#print axioms moved
end WordAudit.Foreign.Exact.Pane
-- WordAuditBindGate.lean
namespace WordAudit.Foreign.Exact.Pane
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open WordAudit.Clock.Agenda
open WordAudit.Clock.Agenda.Shelf (cells span lbuf rbuf height links mark Atlas)
open Probe (index Lines)
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
variable {b f pc n D N g h i j k d p q m z:Nat} {s t:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}


variable {xs:List Nat} {name:Nat→Nat} {a:Nat}

theorem Setup.socketAt (pre:Setup σ h D N g k name xs)
    (wide:34<h) (room:Small b (h+5)) (L:Lines b pc (emit (socket h) pc) prog)
    (atPc:σ.pc.val=pc) (bound:Capped (index σ) n) (sm:Small b (n+expense N)):
    ∃τ j,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) j ∧ j≤expense N ∧
      τ.pc.val=pc+WordAudit.Foreign.Weave.width (socket h) ∧ Board τ D N g k name xs ∧
      (∀i,Small b i→guard i→index τ i=index σ i) ∧
      index τ 18=index σ 17 ∧ index τ 19=N ∧ τ.data=σ.data ∧ τ.out=σ.out:=by
  obtain ⟨z,m,e,f,hi,shape⟩:=pre.dim
  have thin:=pre.atlas.small
  have pos:=pre.atlas.okay
  obtain ⟨t,ev,post⟩:=prep wide pre.ptr pre.width (by omega) e f hi shape pos thin pre.lo pre.orig
  obtain ⟨τ,j,run,pay,pc',same,matrix,out⟩:=realize (C:=C) (I:=I) (H:=H) ev L
    (room.down (fit wide)) atPc bound sm
  exact ⟨τ,j,run,pay,pc',moved pre post same,fun i si ok=>(same i si).trans (post.frame _ ok),
    (same _ (room.down (by omega))).trans post.cut,(same _ (room.down (by omega))).trans post.num,
    matrix,out⟩

theorem Held.compose (e:Held σ τ D N) (t:Held τ υ D N):Held σ υ D N:=
  ⟨fun i si j=>(t.keep i si j).trans (e.keep i si j),t.data.trans e.data,t.out.trans e.out⟩

theorem Held.under (e:Held σ τ D N) (thin:32*g≤N) (pos:0<g) (si:Small b 34)
    (i:Nat) (l:i≤34) (u:guard i):index τ i=index σ i:=
  e.keep i (si.down l) ⟨u,.inl (by omega)⟩

theorem Held.restart (pre:Setup σ h D N g k name xs) (wide:34<h)
    (isLow:h+5<D+42*N) (room:Small b (D+63*N+1))
    (between:Held σ τ D N) (atlas:Atlas τ D N g) : Setup τ h D N g k name xs:=by
  obtain ⟨z,m,u,v,hi,sz⟩:=pre.dim
  have thin:=atlas.small
  have pos:=atlas.okay
  have q:=between.under thin pos (room.down (by omega))
  refine ⟨atlas,pre.size,?_,?_,(q _ (by decide) (by unfold guard;decide)).trans pre.orig,
    (q _ (by decide) (by unfold guard;decide)).trans pre.key,
    (q _ (by decide) (by unfold guard;decide)).trans pre.count,
    (q _ (by decide) (by unfold guard;decide)).trans pre.lo,⟨z,m,?_,?_,hi,sz⟩,?_,?_,?_⟩
  · rw [between.keep _ (room.down (by omega)) (by unfold fence guard;omega),pre.ptr]
  · rw [between.keep _ (room.down (by omega)) (by unfold fence guard;omega),pre.width]
  · exact (between.keep _ (room.down (by omega)) (by unfold fence guard;omega)).trans u
  · exact (between.keep _ room (by unfold fence guard;omega)).trans v
  · rw [q _ (by decide) (by unfold guard;decide)];exact pre.address
  · rw [q _ (by decide) (by unfold guard;decide),q 24 (by decide) (by unfold guard;decide),pre.edge]
  · rw [q _ (by decide) (by unfold guard;decide)]
    intro i j hit
    have edge:=pre.edge
    have a:=pre.address
    have s:= (List.getElem?_eq_some_iff.mp hit).choose
    have e:Small b (index σ 24):=(σ.ix _).isLt
    rw [between.keep _ (e.down (by omega)) (by unfold fence guard;omega)]
    exact pre.list _ _ hit

theorem continued (a:Atlas σ D N g)
    (same:∀i,Small b i→guard i→index τ i=index σ i)
    (data:τ.data=σ.data) (out:τ.out=σ.out)
    (fin:WordAudit.Foreign.Exact.Agenda.Frame τ υ (lbuf D N g) (rbuf D N g) (span g)):
    Held σ υ D N ∧ Atlas υ D N g ∧ index υ 18=index τ 18 ∧ index υ 19=index τ 19:=by
  have thin:=a.small
  have pos:=a.okay
  have cap:=a.room
  have top:=Shelf.layout (D₀:=D) pos thin
  have lo:D+42*N≤lbuf D N g:=by unfold lbuf mark Shelf.links Shelf.cells;omega
  have hi:lbuf D N g≤rbuf D N g:=by unfold rbuf;omega
  have ll:lbuf D N g+span g=rbuf D N g:=rfl
  refine ⟨⟨?_,fin.data.trans data,fin.out.trans out⟩,a.keep ?_,
    fin.keep 18 (cap.down (by omega)) (by decide) (by omega) (by omega),
    fin.keep 19 (cap.down (by omega)) (by decide) (by omega) (by omega)⟩
  · intro i si ok
    unfold fence guard at ok
    rw [fin.keep _ si (by omega) (by omega) (by omega),same i si ok.1]
  intro i first last
  have v:Shelf.links D N g≤lbuf D N g:=by unfold lbuf mark;omega
  have q:Small b i:=cap.down (by omega)
  unfold Shelf.cells at first
  rw [fin.keep _ q (by omega) (by omega) (by omega),same _ q (by unfold guard;omega)]

#print axioms continued
#print axioms Setup.socketAt
end WordAudit.Foreign.Exact.Pane
-- WordAuditBindPrize.lean
namespace WordAudit.Nest
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open Reopen (tip)
open Reopen.Gauge (Docket)
open WordRAM WordRAM.Native WordRAM.Native.Low32
open Ingest (dir bit)
open WordWide (lit)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 4000
variable {P:Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
    [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {w:Books P} {i j k l n b m d p q r N:Nat} {xs ys:List Nat}
    {ρ:Env b} {h a y s t:Mem b} {z:Int}


open Ordinary Flat.Freeze
open Probe (index Lines)
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {f pc src:Nat} {C:Codec F f}
    {I:InputROM b f} {S:File b} {σ:Ordinary.State b f} {prog:List Code}



variable {stop:Nat}


def emitAt (flag:Bool) (stop:Nat):List Code:=[.lit .labels 1,.lit .scale (-1),.capture .ti (.reg 6),
  .execute false (flush flag),.ordinary (.jump stop)]
variable {flag:Bool} {r₀:Option Nat}
theorem emitAtPrep (L:Lines b pc (emitAt flag stop) prog) (atPc:σ.pc.val=pc) (space:Small b 66) :
    ∃B,Run C I prog ⟨σ,S⟩ (.step ⟨go σ (pc+2),B⟩) 2 ∧ Const B.env ∧ B.main=S.main ∧ B.aux=S.aux:=by
  let A:=setReg S .labels 1
  let B:=setReg A .scale (-1)
  have on:passage C I σ prog pc 0 1 S A 1:=
    Flat.Shuttle.pass (op:=.lit .labels 1) L ⟨by simp [emitAt],rfl⟩ (Do.lit _ (space.down (by decide:1≤66)))
  have off:passage C I σ prog pc 1 2 A B 1:=
    Flat.Shuttle.pass (op:=.lit .scale (-1)) L ⟨by simp [emitAt],rfl⟩ (Do.lit _ (space.down (by decide:1≤66)))
  have unit:atReg A.env .labels (1:Nat):=one_bound (space.down (by decide))
  have neg:atReg B.env .scale (-1):=by
    have f:Fits b (-1):=space.down (by decide:1≤66)
    simp [B,setReg,WordRAM.bind,atReg,decode f]
  have path:=on.andThen off
  have pos:go σ (pc+0)=σ:=(WordAudit.Foreign.Merge.stepEq (σ:=σ) (pos:=pc) atPc rfl rfl rfl).symm
  unfold passage at path
  rw [pos] at path
  exact ⟨_,path,⟨unit,neg,space⟩,rfl,rfl⟩


theorem emitAt_ok (L:Lines b pc (emitAt r₀.isSome stop) prog)
    (atPc:σ.pc.val=pc) (space:Small b 66)
    (out:Output S.main xs) (last:get S.main .gram 8 23 xs.length=j)
    (amount:∀i,r₀=some i→index σ 6=i) (small:Small b (encode r₀)) :
    ∃Y q,Run C I prog ⟨σ,S⟩ (.step ⟨go σ stop,Y⟩) q ∧ q≤206 ∧
      Result S.main Y.main j r₀ ∧ Y.aux=S.aux ∧ Output Y.main xs:=by
  obtain ⟨B,init,c,main,aux⟩:=emitAtPrep (C:=C) (I:=I) (S:=S) L atPc space
  rw [←main] at out last
  let D:=setReg B .ti (index σ 6)
  have read:passage C I σ prog pc 2 3 B D 3:=
    Flat.Shuttle.grab (reg:=.ti) L ⟨by simp [emitAt],rfl⟩ rfl
  have c':Const D.env:=⟨c.one,c.neg,c.space⟩
  have logged (i:Nat) (hit:r₀=some i) : atReg D.env .ti i:=by
    rw [←amount i hit]
    exact one_bound (σ.ix (idx b 6)).isLt
  obtain ⟨a,q,write,bound,frame,rest⟩:=flush_ok out last c' logged small
  let E:File b:={D with main:=a}
  have step:passage C I σ prog pc 3 4 D E (q+1):=
    Flat.Shuttle.pass (op:=.execute false (flush r₀.isSome)) L ⟨by simp [emitAt],rfl⟩ (Do.execute write)
  have cap:Small b (pc+5):=L.cap
  have jump:Native.Tick C I prog ⟨go σ (pc+4),E⟩ (.step ⟨go σ stop,E⟩) 1:=
    L.issue (i:=4) (op:=.jump stop) (show 4<5 by decide) (idx_eq (cap.down (by omega))) rfl rfl
  rw [main] at frame
  exact ⟨_,_,(init.append (read.andThen step)).append (.one jump),by omega,frame,aux,rest⟩

#print axioms emitAt_ok
end WordAudit.Nest

namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Exact.Pane
open WordAudit.Foreign.Exact.Select
open WordAudit.Foreign.Exact.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


open WordOrbit.Address (axes)

open WordAudit.Anchor (Pinned matrix bid)
open WordOrbit.Raw (LowBank)
open PortChart.Exit.Doorway (Sites)
open FiveIndexCost (depth)
variable {buf:Nat→Nat→Int} {Y:File b} {cursor p miss front:Nat}



open WordRAM.FieldCPU.Arena (Low bound)
open WordAudit.Clock.Agenda.Shelf (Atlas height span)
open WordAudit.Foreign.Weave (response emit width)
variable {N h u0 per:Nat}

def stage (h pc stop:Nat):List Code:=
  let p:=pc+width (socket h)
  emit (socket h) pc ++ (paddedD p (p+71) (p+76) ++ (Nest.emitAt true stop ++ Nest.emitAt false stop))

def visitPrice (N g r w:Nat):=expense N+
  (186*g+1+(4*span g+1)+Notify.priceD g r w (height g) (span g))+206

theorem stage_len:(stage h pc stop).length=width (socket h)+81:=by
  unfold stage
  simp only [List.length_append,WordAudit.Foreign.Weave.span]
  rfl

def heads (o:Option Nat) (pc:Nat):=if o.isSome then pc+71 else pc+76

theorem choosen {o:Option Nat} (L:Lines b (pc+71) (Nest.emitAt true stop ++ Nest.emitAt false stop) prog)
    (a:Notify.Answer σ (pc+71) (pc+76) o):
    Lines b (heads o pc) (Nest.emitAt o.isSome stop) prog ∧ σ.pc.val=heads o pc ∧
      ∀i,o=some i→index σ 6=i:=by
  obtain ⟨l,r⟩:=Notify.segments L
  cases o with
  | none=>exact ⟨r,a,by simp⟩
  | some i=>exact ⟨l,a.1,fun x e=>(Option.some.inj e) ▸ a.2⟩

theorem stageRun {bill:Bill} {t:WordAudit.Tick F P}
    (track:Tracked u x D) (paid:Debit a D y E bill) (issue:Issued u x bill D E t)
    (mj:j∈t.children) (key:t.key=some (k,δ))
    (L:Lines b pc (stage h pc stop) prog) (atPc:σ.pc.val=pc)
    (lo:34<h) (room:Small b (h+5)) (fin:Small b stop)
    (space:Small b 66) (sz:Small b (n+visitPrice N (grand u) r w))
    (low:Low σ n) (lit:Address.static (WordRAM.FieldCPU.erase prog)≤n)
    (s:Setup σ h u0 N (grand u) k name (axes x))
    (bank:LowBank sc (grand u) z.book buf) (pin:WordOrbit.Raw.Stable z.book x)
    (orig:Ready sc u z)
    (resident:Resident sc u z x buf k j H name mapping c k top r w)
    (entry:index σ 16=name (Notify.entry x k))
    (out:Nest.Output H.main xs) (last:WordRAM.get H.main .gram 8 23 xs.length=j):
    ∃τ Y q,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) q ∧
      τ.pc.val=stop ∧ q≤visitPrice N (grand u) r w ∧ Held σ τ u0 N ∧
      Atlas τ u0 N (grand u) ∧ Nest.Result H.main Y.main j (response u x j k t name) ∧
      Keep H.aux Y.aux ∧ Nest.Output Y.main xs ∧ index τ 19=N :=by
  unfold stage at L
  obtain ⟨head,rest⟩:=Notify.segments L
  obtain ⟨call,tags⟩:=Notify.segments rest
  rw [WordAudit.Foreign.Weave.span] at call tags
  let p:=pc+width (socket h)
  have cap:Small b (p+71+10):=tags.cap
  have dims:6*grand u≤span (grand u):=Nat.le_of_lt (Clock.Agenda.Shelf.small _ s.atlas.okay).1
  obtain ⟨mid,q,beginning,pay,loc,setup,keep,_,num,data,ending⟩:=
    s.socketAt (C:=C) (I:=I) (H:=H) lo room head atPc (n:=n) (fun _=>low _)
      (sz.down (by unfold visitPrice;omega))
  obtain ⟨g,δ',yes,body⟩:=Weave.kept_issue (C:=C) (I:=I) (H:=H) (mapping:=mapping)
    (c:=c) (r:=r) (w:=w) (top:=top) (d:=height (grand u))
    track paid issue mj dims call loc (cap.down (by omega)) (cap.down (by omega))
    setup.deck setup.hi bank pin orig setup.low setup.pos setup.last setup.shape
  cases Option.some.inj (yes.symm.trans key)
  obtain ⟨τ,Y,cost,run,ans,frame,file,budget⟩:=body resident
    ((keep _ (space.down (by decide)) (by unfold guard;decide)).trans entry)
  obtain ⟨kept,atlas,_,last19⟩:=continued s.atlas keep data ending frame
  have act:Notify.Answer τ (p+71) (p+76) (response u x j k t name):=ans
  obtain ⟨code,here,found⟩:=choosen tags act
  have valid:Small b (Nest.encode (response u x j k t name)):=by
    cases e:response u x j k t name with
    | none=>exact small_zero
    | some i=>
      have lim:index τ 6≤n+(q+cost):=bound (s:=⟨σ,H⟩) low lit (beginning.append run) _
      rw [found i e] at lim
      exact sz.down (by change i+1≤n+visitPrice N (grand u) r w;unfold visitPrice Clock.Agenda.Shelf.span;omega)
  rw [←file.1] at out last
  obtain ⟨Z,q',tail,fee,done,aux,visible⟩:=Nest.emitAt_ok (C:=C) (I:=I) (S:=Y)
    code here space out last found valid
  rw [file.1] at done
  refine ⟨go τ stop,Z,_,(beginning.append run).append tail,idx_eq fin,?_,
    ⟨kept.keep,kept.data,kept.out⟩,?_,done,aux.symm ▸ file.2.1,visible,last19.trans num⟩
  · unfold visitPrice Clock.Agenda.Shelf.span;omega
  exact atlas.keep (fun _ _ _=>rfl)
#print axioms stageRun
end Foreign.Exact.Pane
end WordAudit
-- WordAuditBindStripe.lean
namespace WordAudit.Anchor.Stripe
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open WordWide (lit)
open WordBootAuxCPU (atPC)
set_option maxHeartbeats 1000000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
variable {b d k n R w m K:Nat} {V:Store} {M:Nat→Int} {f:Nat→Int}
  {h old y:Mem b} {ρ:Env b} {H:File b}

def two : Expr := .add (.reg .ti) (.reg .ti)
def adjacent : Expr := .add two (.reg .labels)
def signal : Expr := .test (.load .coeff (.reg .ti) (lit 6) .zero) .zero (.reg .labels)
def plate:Cmd:=.both (.store .coeff (.reg .ti) (lit 3) (.reg .dig) signal)
  (.both (.store .coeff two (lit 4) (.reg .dig) signal)
    (.store .coeff adjacent (lit 4) (.reg .dig) signal))
def painting:Cmd:=.loop .ti (.reg .terms) plate

def active (z:Int):Int:=if z=0 then 0 else 1
def marked (h:Mem b) (d k:Nat) (z:Int):=
  put (put (put h .coeff d 3 k (active z)) .coeff (2*d) 4 k (active z))
    .coeff (2*d+1) 4 k (active z)
def Frame (h y:Mem b):Prop:=∀A i j p, (A≠.coeff ∨ (j.val≠3 ∧ j.val≠4))→
   y A i j p=h A i j p

theorem Frame.delta (fr:Frame h y) (wide:Small b 6):
    WordRAM.get y .coeff d 6 0=WordRAM.get h .coeff d 6 0:=by
  unfold WordRAM.get
  rw [fr _ _ _ _ (.inr (by rw [idx_eq wide];decide))]

theorem Frame.mark (fr:Frame old h) (d k:Nat) (z:Int):Frame old (marked h d k z):=by
  intro A i j p ok
  rw [←fr _ _ _ _ ok]
  unfold marked put
  split_ifs <;>grind

theorem emits {z:Int} (c:Const ρ) (ix:atReg ρ .ti d) (read:WordRAM.get h .coeff d 6 0=z):
    Eval h ρ signal (active z) 18:=by
  have q:Eval h ρ (lit 6) (6:Nat) 13:=c.literal 6 (by decide)
  have row:=Eval.load (a:=.coeff) (var_read ix) q zero_read
  rw [read] at row
  unfold active
  split
  next e=>rw [e] at row;exact .yes row .zero
  next e=>exact .no row e (var_read c.one)

theorem placed {z:Int} (c:Const ρ) (ix:atReg ρ .ti d) (parent:atReg ρ .dig k)
    (read:WordRAM.get h .coeff d 6 0=z) (lim:Small b (2*d+1)):
    Exec h ρ plate (marked h d k z) 94:=by
  let h₁:=put h .coeff d 3 k (active z)
  let h₂:=put h₁ .coeff (2*d) 4 k (active z)
  have q:Small b 6:=c.space.down (by decide)
  have r₁:WordRAM.get h₁ .coeff d 6 0=z:=by simp [h₁,WordRAM.get,put,idx_eq q,←read]
  have r₂:WordRAM.get h₂ .coeff d 6 0=z:=by simp [h₂,WordRAM.get,put,idx_eq q,←r₁]
  have dbl:Eval h₁ ρ two (2*d:Nat) 3:=by
    have eq:((2*d:Nat):Int)=(d:Int)+d:=by omega
    have room:=nat_fits (lim.down (show 2*d≤2*d+1 by omega))
    rw [eq] at room ⊢
    exact .add (var_read ix) (var_read ix) room
  have adj:Eval h₂ ρ adjacent (2*d+1:Nat) 5:=by
    have eq:((2*d+1:Nat):Int)=((d:Int)+d)+1:=by omega
    have room:=nat_fits lim
    rw [eq] at room ⊢
    exact .add (.add (var_read ix) (var_read ix)
      (show Fits b ((d:Int)+d) by have:=nat_fits lim; unfold Fits at *; omega)) (var_read c.one) room
  exact .both (.store (var_read ix) (c.literal 3 (by decide)) (var_read parent) (emits c ix read))
    (.both (.store dbl (c.literal 4 (by decide)) (var_read parent) (emits c ix r₁))
       (.store adj (c.literal 4 (by decide)) (var_read parent) (emits c ix r₂)))

def View (h:Mem b) (k n:Nat) (f:Nat→Int):Prop:=∀d<n,
  WordRAM.get h .coeff d 3 k=active (f d) ∧ WordRAM.get h .coeff (2*d) 4 k=active (f d) ∧
  WordRAM.get h .coeff (2*d+1) 4 k=active (f d)

theorem View.more (v:View h k d f) (room:Small b (2*d+1)) (wide:Small b 66) (sk:Small b k):
    View (marked h d k (f d)) k (d+1) f:=by
  intro i hi
  have bit:Fits b (active (f d)):=wide.down (by unfold active;split<;>decide)
  have i₀:Small b i:=room.down (by omega)
  have i₁:Small b (2*i):=room.down (by omega)
  have i₂:Small b (2*i+1):=room.down (by omega)
  unfold marked
  simp only [read_put _ _ _ i₀ (wide.down (show 3≤66 by decide)) sk _ _ _ bit,
    read_put _ _ _ i₁ (wide.down (show 4≤66 by decide)) sk _ _ _ bit,
    read_put _ _ _ i₂ (wide.down (show 4≤66 by decide)) sk _ _ _ bit]
  by_cases eq:i=d
  · subst i; simp
  · obtain ⟨a,b,c⟩:=v i (by omega)
    simp [eq,show 2*i≠2*d by omega,show 2*i≠2*d+1 by omega,show 2*i+1≠2*d by omega,a,b,c]

theorem sweep (c:Const ρ) (parent:atReg ρ .dig k) (lim:Small b (2*n))
    (read:∀d<n,WordRAM.get h .coeff d 6 0=f d) (atMost:d≤n):
    ∃y,Steps h ρ .ti plate d y (1+97*d) ∧ Frame h y ∧ View y k d f:=by
  induction d with
  | zero=>exact ⟨_,.start,fun _ _ _ _ _=>rfl,fun _ q=>False.elim (Nat.not_lt_zero _ q)⟩
  | succ d ih=>
    obtain ⟨y,ev,frame,view⟩:=ih (by omega)
    have index:Small b d:=lim.down (by omega)
    have c':Const (bind ρ .ti d):=⟨by simpa [atReg,WordRAM.bind] using c.one,
      by simpa [atReg,WordRAM.bind] using c.neg,c.space⟩
    have ee:atReg (bind ρ .ti d) .dig k:=by simpa [atReg,WordRAM.bind] using parent
    have ii:atReg (bind ρ .ti d) .ti d:=by simp [atReg,WordRAM.bind,decode (nat_fits index)]
    rw [show 1+97*(d+1)=(1+97*d)+94+3 by omega]
    have rd: WordRAM.get y .coeff d 6 0=f d:=(frame.delta (c.space.down (by decide))).trans (read d (by omega))
    exact ⟨_,.step ev index (placed c' ii ee rd (lim.down (by omega))),frame.mark _ _ _,
      view.more (lim.down (by omega)) c.space parent.small⟩

theorem run (c:Const ρ) (count:atReg ρ .terms n) (parent:atReg ρ .dig k)
    (lim:Small b (2*n)) (read:∀d<n,WordRAM.get h .coeff d 6 0=f d):
    ∃y,Exec h ρ painting y (4+97*n) ∧ Frame h y ∧ View y k n f:=by
  obtain ⟨y,ev,frame,view⟩:=sweep c parent lim read (Nat.le_refl _)
  rw [show 4+97*n=1+(1+97*n)+2 by omega]
  exact ⟨y,.loop (var_read count) ev,frame,view⟩

#print axioms run
end WordAudit.Anchor.Stripe
