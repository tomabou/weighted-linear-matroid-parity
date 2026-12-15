import WordClockCarouselTicket
import WordClockShift
import WordClockWireEnd
import WordClockRawDisplay
namespace WordAudit.Clock.Agenda.Carousel
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 2400000
set_option maxRecDepth 4400
variable {b f pc n D N i j k:Nat} {s t:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}
    {up lane:Bool} {a d:Nat}



open Shelf (height span lbuf rbuf mark links cells)
open WordAudit.Foreign.Agenda (seed)
open WordAudit.Clock.Template (plusBy addBy)
variable {g h z m p q:Nat}
set_option linter.unusedSectionVars false


open Primer (moved tick zeroed)
variable {xLen:Nat}

def entered:=copy 8 27 ⋈ₛ copy 9 32 ⋈ₛ copy 19 1 ⋈ₛ copy 20 33
def adjust (stride tag:Nat):=plusBy 18 18 34 stride ⋈ₛ clear 15 ⋈ₛ Selector.many 15 tag

theorem restore (e:Ticket s D N p g xLen) (num:s 1=N):
    ∃t,Paint entered s t 4 ∧ t 8=D+15*N ∧ t 9=D+15*N+xLen ∧ t 19=N ∧
      t 20=p+N ∧ ∀i,i<3 ∨ 26<i→t i=s i:=by
  refine ⟨_,⟨_,Draw.join (Draw.op _ (.mov (.reg 8) (.reg 27))) (Draw.join (Draw.op _ (.mov (.reg 9) (.reg 32))) (Draw.join (Draw.op _ (.mov (.reg 19) (.reg 1))) (Draw.op _ (.mov (.reg 20) (.reg 33))))),by decide⟩,e.begin,e.stop,num,e.atEnd,?_⟩
  intro i r
  simp [action,Foreign.Weave.target,port,write,show i≠8 by omega,show i≠9 by omega,
    show i≠19 by omega,show i≠20 by omega]

theorem adjusted (s:Slots) (v:s 34=g) (k t:Nat) (small:k≤54) (lo:t≤4):
    ∃u,Paint (adjust k t) s u (216*g+116) ∧ u 18=s 18+k*g ∧ u 15=t ∧
      ∀i,i≠9→i≠18→i≠15→u i=s i:=by
  obtain ⟨a,r,x,b⟩:=addBy s 18 18 34 k (by decide) (by decide) (by decide)
  obtain ⟨d,c,e,w⟩:=zeroed a 15
  obtain ⟨u,f,y,z⟩:=Selector.repeats d 15 t
  rw [v] at r x
  have:=Nat.mul_le_mul_right (4*g+2) small
  refine ⟨u,(r.join (c.join f)).le (by omega),?_,by omega,?_⟩
  · rw [z _ (by decide),w _ (by decide),x]
  intro i a b1 c1
  rw [z _ c1,w _ c1,b _ b1 a]

def setup (h k t:Nat):=entered ⋈ₛ Primer.script h ⋈ₛ adjust k t
def budget (N:Nat):=Primer.expense N+(216*N+120)
structure Initialized (s t:Slots) (D N p g xLen k tag:Nat):Prop where
  start:t 6=D+15*N
  stop:t 7=D+15*N+xLen
  tagAt:t 15=tag
  zero:t 2=0
  begin:t 11=Shelf.cells D N
  endAt:t 12=Shelf.cells D N+(5*span g-5)
  seedAt:t 8=seed (height g) (lbuf D N g) (rbuf D N g)
  active:t 13=rbuf D N g
  finish:t 14=rbuf D N g+span g
  alpha:t 21=t 8
  beta:t 22=t 8+span g
  bank:t 17=D+57*N
  line:t 18=D+53*N+k*g
  aliasStart:t 24=p
  backup:t 25=D+56*N
  aliasEnd:t 26=p+N
  same:∀i,i<3 ∨ 26<i→t i=s i

theorem laneSetup (e:Ticket s D N p g xLen) (num:s 1=N)
    (lo:34<h) (start:s (h+5)+N=D) (size:s h=N) (low:34<D+11*N)
    (first:s (D+63*N)=z) (last:s (D+63*N+1)=z+m)
    (small:m≤N) (eqg:z+m+2*m=g) (pos:0<g) (smallg:32*g≤N)
    (zero:s 2=0) (maxp:p≤52*N) (k tag:Nat) (lt:k≤54) (tg:tag≤4):
    ∃t,Paint (setup h k tag) s t (budget N) ∧ Initialized s t D N p g xLen k tag:=by
  obtain ⟨u,a,b,c,d,f,y⟩:=restore e num
  obtain ⟨v,r,x⟩:=Primer.arrange (h:=h) (by omega) 
    (show u (h+5)+N=D by rw [y _ (by omega),start]) ((y _ (by omega)).trans size)
    d (by omega) ((y _ (by omega)).trans first) ((y _ (by omega)).trans last)
    small eqg pos smallg ((y _ (by decide)).trans zero) f maxp
  have n (i:Nat) (q:i<3 ∨ 26<i):v i=s i:=
    (x.unchanged _ (by unfold Primer.safe;omega)).trans (y i q)
  obtain ⟨t,w,l,o,m⟩:=adjusted v ((n _ (by decide)).trans e.size) k tag lt tg
  have j (i:Nat) (a:i≠9 ∧ i≠18 ∧ i≠15):t i=v i:=m i a.1 a.2.1 a.2.2
  refine ⟨t,(a.join (r.join w)).le (by unfold budget;omega),
    (j _ (by decide)).trans (x.first.trans b),(j _ (by decide)).trans (x.last.trans c),
    o,(j _ (by decide)).trans x.zero,(j _ (by decide)).trans x.base,
    (j _ (by decide)).trans x.stop,(j _ (by decide)).trans x.active,
    (j _ (by decide)).trans x.r,(j _ (by decide)).trans x.rEnd,?_,?_,
    (j _ (by decide)).trans x.bank,by rw [l,x.line],
    (j _ (by decide)).trans x.aliasStart,(j _ (by decide)).trans x.backup,
    (j _ (by decide)).trans x.aliasEnd,fun i a=>(j _ (by omega)).trans (n i a)⟩
  · rw [j _ (by decide),j _ (by decide),x.begin]
  rw [j _ (by decide),j _ (by decide),x.edge]
#print axioms laneSetup
end WordAudit.Clock.Agenda.Carousel
namespace WordAudit.Clock.Agenda.Carousel
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 2400000
set_option maxRecDepth 4400
variable {b f pc n D N i j k:Nat} {s t:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}
    {up lane:Bool} {a d:Nat}



open Shelf (height span lbuf rbuf mark links cells)
open WordAudit.Foreign.Agenda (seed)
open WordAudit.Clock.Template (plusBy addBy)
variable {g h z m p q:Nat}
set_option linter.unusedSectionVars false


open Primer (moved tick zeroed)
variable {xLen:Nat}

theorem setup_peak (lo:34<h) (k tag:Nat):peak (setup h k tag)≤h+5:=by
  have a:=Primer.upper h (by omega)
  have b:peak entered≤34:=by decide
  have c:peak (plusBy 18 18 34 k)≤34:=by
    have y:peak (times 18 34 k)≤34:=by
      induction k with
      | zero=>decide
      | succ k ih=>change max (peak (add 18 34)) (peak (times 18 34 k))≤34;exact Nat.max_le.mpr ⟨by decide,ih⟩
    exact Nat.max_le.mpr ⟨show peak (copy 18 18)≤34 by decide,y⟩
  have d:peak (Selector.many 15 tag)≤34:=by
    induction tag with
    | zero=>decide
    | succ k ih=>change max (peak (inc 15)) (peak (Selector.many 15 k))≤34;exact Nat.max_le.mpr ⟨by decide,ih⟩
  have e:peak (adjust k tag)≤34:=
    Nat.max_le.mpr ⟨c,Nat.max_le.mpr ⟨show peak (clear 15)≤34 by decide,d⟩⟩
  exact Nat.max_le.mpr ⟨Nat.le_trans b (by omega),Nat.max_le.mpr ⟨a,Nat.le_trans e (by omega)⟩⟩

structure Matrix (s:Slots) (h D N g p:Nat):Prop where
  high:34<h
  low:34<D+11*N
  origin:h≤D
  ptr:s (h+5)+N=D
  size:s h=N
  num:s 1=N
  zero:s 2=0
  scale:∃ z m,s (D+63*N)=z ∧ s (D+63*N+1)=z+m ∧ m≤N ∧ z+m+2*m=g
  pos:0<g
  narrow:32*g≤N
  maxp:p≤52*N

structure Opened (σ τ:State b f) (D N g p xLen k tag:Nat):Prop where
  plan:Shelf.Ports τ (Shelf.cells D N) (height g) (lbuf D N g) (rbuf D N g)
  handle:Handle τ D N p (D+53*N+k*g) (D+56*N)
  first:index τ 6=D+15*N
  last:index τ 7=D+15*N+xLen
  mark:index τ 15=tag
  same:∀i,Small b i→i<3 ∨ 26<i→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem openLane (e:Ticket (index σ) D N p g xLen) (mat:Matrix (index σ) h D N g p)
    (k tag:Nat) (lt:k≤54) (tg:tag≤4) (L:Lines b pc (emit (setup h k tag) pc) prog)
    (here:σ.pc.val=pc) (low:Capped (index σ) n) (cap:Small b (h+5))
    (sm:Small b (n+budget N)):
    ∃τ fee,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) fee ∧ fee≤budget N ∧
      τ.pc.val=pc+width (setup h k tag) ∧ Opened σ τ D N g p xLen k tag:=by
  obtain ⟨z,m,w,q,c,g₁⟩:=mat.scale
  obtain ⟨s,body,a⟩:=laneSetup e mat.num mat.high mat.ptr mat.size mat.low w q c g₁
    mat.pos mat.narrow mat.zero mat.maxp k tag lt tg
  obtain ⟨τ,j,ev,fee,y,r,d,o⟩:=realize (C:=C) (I:=I) (H:=H) body L
    (cap.down (setup_peak mat.high k tag)) here low sm
  have hi:=mat.high
  have l(i:Nat)(small:i≤26):index τ i=s i:=r _ (cap.down (by omega))
  refine ⟨τ,j,ev,fee,y,⟨(l _ (by decide)).trans a.begin,(l _ (by decide)).trans a.endAt,
    (l _ (by decide)).trans a.zero,(l _ (by decide)).trans a.seedAt,(l _ (by decide)).trans a.active,
    (l _ (by decide)).trans a.finish,?_,?_⟩,
    ⟨(l _ (by decide)).trans a.bank,(l _ (by decide)).trans a.line,(l _ (by decide)).trans a.aliasStart,
      (l _ (by decide)).trans a.backup,(l _ (by decide)).trans a.aliasEnd⟩,
    (l _ (by decide)).trans a.start,(l _ (by decide)).trans a.stop,(l _ (by decide)).trans a.tagAt,
    fun i si v=>(r _ si).trans (a.same i v),d,o⟩
  · rw [l _ (by decide),l _ (by decide),a.alpha]
  rw [l _ (by decide),l _ (by decide),a.beta];rfl
#print axioms openLane
end WordAudit.Clock.Agenda.Carousel
namespace WordAudit.Clock.Agenda.Carousel
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 2400000
set_option maxRecDepth 4400
variable {b f pc n D N i j k:Nat} {s t:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}
    {up lane:Bool} {a d:Nat}



open Shelf (height span lbuf rbuf mark links cells)
open WordAudit.Foreign.Agenda (seed)
open WordAudit.Clock.Template (plusBy addBy)
variable {g h z m p q:Nat}
set_option linter.unusedSectionVars false


open Primer (moved tick zeroed)
variable {xLen:Nat}

def record (i:Nat):= plusBy 25 27 1 87 ⋈ₛ Selector.many 25 i ⋈ₛ emitAt 25 23
def site (D N i:Nat):=D+102*N+i
def price (N:Nat):=348*N+182
theorem recorded (e:Ticket s D N p g xLen) (sz:s 1=N) (_lo:34<D+11*N)
    (i:Nat) (k:i<4):
    ∃t,Paint (record i) s t (price N) ∧ t (site D N i)=s 23 ∧
       ∀j,j≠9 → j≠25 → j≠site D N i → t j=s j:=by
  obtain ⟨u,r,a,f⟩:=addBy s 25 27 1 87 (by decide) (by decide) (by decide)
  rw [sz] at r a
  rw [e.begin] at a
  obtain ⟨v,b,c,d⟩:=Selector.repeats u 25 i
  have l:v 25=site D N i:=by unfold site;omega
  let t:=write v (v 25) (v 23)
  have tail:Paint (emitAt 25 23) v t 1:=.act _ _
  refine ⟨t,(r.join (b.join tail)).le (by unfold price;omega),?_,?_⟩
  · simp [t,write,l,d 23 (by decide),f 23 (by decide) (by decide)]
  intro j a b c
  simp [t,write,l,c,d _ b,f _ b a]

theorem useEnd (L:Lines b pc (emit (record i) pc) prog) (pos:σ.pc.val=pc)
    (e:Ticket (index σ) D N p g xLen) (sz:index σ 1=N) (lo:34<D+11*N)
    (lt:i<4) (cap:Small b (D+103*N)) (big:4≤N)
    (bound:Capped (index σ) n) (sm:Small b (n+price N)):
    ∃τ j,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) j ∧ j≤price N ∧
      τ.pc.val=pc+width (record i) ∧ index τ (site D N i)=index σ 23 ∧
      (∀j,Small b j → j≠9 → j≠25 → j≠site D N i → index τ j=index σ j) ∧
      τ.data=σ.data ∧ τ.out=σ.out:=by
  obtain ⟨s,a,z,v⟩:=recorded e sz lo i lt
  have peakAt:peak (record i)≤27:=by
    have q:peak (Selector.many 25 i)≤27:=by
      clear lt L a z v
      induction i with
      | zero=>decide
      | succ j ih=>
        change max (peak (inc 25)) (peak (Selector.many 25 j))≤27
        exact Nat.max_le.mpr ⟨by decide,ih⟩
    exact Nat.max_le.mpr ⟨show peak (plusBy 25 27 1 87)≤27 by decide,
      Nat.max_le.mpr ⟨q,show peak (emitAt 25 23)≤27 by decide⟩⟩
  obtain ⟨τ,j,ev,c,y,h,d,o⟩:=realize (C:=C) (I:=I) (H:=H) a L
    (cap.down (by omega)) pos bound sm
  exact ⟨τ,j,ev,c,y,(h _ (cap.down (by unfold site;omega))).trans z,
    fun j sj x y u=>(h j sj).trans (v j x y u),d,o⟩
#print axioms useEnd
end WordAudit.Clock.Agenda.Carousel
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

namespace Clock.Agenda
open WordAudit.Clock.Merge
open WordRAM.Native WordRAM.Ordinary
open WordRAM.Native.Alarm
variable {M : Nat→Int} {K : Nat} {lane sideBit : Bool}
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}

variable {ns:List Nat} {p:Nat}

open WordClockMin (task)

open WordRAM.FieldCPU
open WordAudit.Foreign.Weave (emit width)

open WordRAM.FieldCPU.Repair.Reseat
open Cycle (loc)
open Pane (address)
variable {υ:State b f} {D₀ N shift line backup src:Nat} {X:RollCode.Tape F}



namespace Carousel
open WordAudit.Foreign.Weave (Slots Capped)
open Shelf (height lbuf rbuf)
open Repair.Reseat.SeedStage.Full.Preorder (Vacant)
variable {ch h id stepIndex:Nat} {J:Nat→Nat}


def band (D N i:Nat):Prop:=D+11*N≤i ∧ i<D+16*N ∨ D+57*N≤i ∧ i<D+60*N

theorem moveCard (a:Card σ D₀ N p x name)
    (e:∀i,band D₀ N i→index τ i=index σ i):Card τ D₀ N p x name:=by
  refine ⟨a.low,a.cap,a.size,a.pos,a.bound,a.inject,?_,?_⟩
  · intro j i m
    have h:=(List.getElem?_eq_some_iff.mp m).choose
    have:=a.size
    exact (e _ (by unfold band;omega)).trans (a.addr _ _ m)
  intro i m
  have:=a.bound i m
  rw [e _ (by unfold band address;omega),e _ (by unfold band address;omega),
      e _ (by unfold band;omega),e _ (by unfold band;omega),e _ (by unfold band address;omega)]
  exact a.slot _ m

structure World (σ:State b f) (x:Sheet F P) (name:Nat→Nat) (h D N g p:Nat):Prop where
  card:Card σ D N p x name
  view:Shelf.Atlas σ D N g
  ready:Matrix (index σ) h D N g p
  tagged:Ticket (index σ) D N p g (task x).xs.length
  room:Small b (D+103*N)
  which:p=Agenda.shift D N
  low:3*N≤D
  size:(task x).xs.length≤6*g

def follows (D N g i:Nat):Prop:=(i<3 ∨ 26<i) ∧ (i<lbuf D N g ∨ D+57*N≤i) ∧ i<D+102*N

theorem World.next (v:World σ x name h D₀ N g p)
    (e:∀i,follows D₀ N g i→index τ i=index σ i):
    World τ x name h D₀ N g p:=by
  have top:=v.ready.high;have large:=v.ready.low
  have a:=v.ready.origin
  have num:=v.ready.narrow;have big:=v.ready.pos
  have lo:D₀+42*N≤lbuf D₀ N g:=by unfold lbuf Shelf.mark Shelf.links Shelf.cells;omega
  have small (i:Nat) (k:i<3 ∨ 26<i) (r:i<D₀+42*N):index τ i=index σ i:=
    e i (by unfold follows;omega)
  obtain ⟨z,m,y1,y2,y3,y4⟩:=v.ready.scale
  refine ⟨moveCard v.card ?_,v.view.keep ?_,⟨top,large,a,?_,?_,?_,?_,?_,big,num,v.ready.maxp⟩,
     ⟨?_,?_,?_,?_⟩,v.room,v.which,v.low,v.size⟩
  · intro i h;unfold band at h;exact e _ (by unfold follows;omega)
  · intro i l r;unfold Shelf.cells at l
    have bound:Shelf.links D₀ N g≤lbuf D₀ N g:=by unfold lbuf Shelf.mark;omega
    have top:=Shelf.layout (D₀:=D₀) big num
    unfold rbuf at top
    exact e i (by unfold follows;omega)
  · rw [small _ (by omega) (by omega),v.ready.ptr]
  · exact (small _ (by omega) (by omega)).trans v.ready.size
  · exact (small _ (by decide) (by omega)).trans v.ready.num
  · exact (small _ (by decide) (by omega)).trans v.ready.zero
  · exact ⟨z,m,(e _ (by unfold follows;omega)).trans y1,(e _ (by unfold follows;omega)).trans y2,y3,y4⟩
  · exact (small _ (by decide) (by omega)).trans v.tagged.begin
  · exact (small _ (by decide) (by omega)).trans v.tagged.stop
  · exact (small _ (by decide) (by omega)).trans v.tagged.atEnd
  exact (small _ (by decide) (by omega)).trans v.tagged.size

def track (D N g i:Nat):=D+53*N+i*18*g
def outside (D N g j i:Nat):Prop:=(i<3 ∨ 26<i) ∧ (i<lbuf D N g ∨ D+48*N≤i) ∧
    (i<track D N g j ∨ track D N g (j+1)≤i) ∧ (i<D+56*N ∨ D+57*N≤i) ∧ i≠site D N j

structure Segment (σ τ:State b f) (D N g j:Nat):Prop where
  reg:∀i,Small b i → outside D N g j i→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem bounds (_pos:0<g) (n:32*g≤N) (D:Nat) (endAt:id≤4):
    D+53*N≤track D N g id ∧ track D N g id≤D+56*N:=by
  have h:=Nat.mul_le_mul_right g (Nat.mul_le_mul_right 18 endAt)
  unfold track;omega

theorem Segment.next (r:Segment σ τ D₀ N g id)
    (v:World σ x name h D₀ N g p) (lt:id<4):World τ x name h D₀ N g p:=by
  have lo:=v.ready.low;have pos:=v.ready.pos;have num:=v.ready.narrow
  have a:=Shelf.layout (D₀:=D₀) pos num
  unfold rbuf at a
  have b:=bounds pos num D₀ (show id+1≤4 from lt)
  have c:=bounds pos num D₀ (show id≤4 by omega)
  apply v.next
  intro i m;unfold follows at m
  exact r.reg i (v.room.down (by omega)) (by unfold outside site;omega)

structure Finished (τ:State b f) (x:Sheet F P) (name:Nat→Nat) (D N g j:Nat) (a y:Bool):Prop where
  small:(current x a y).length≤6*g
  recorded:index τ (site D N j)=loc (track D N g j) (current x a y).length
  actual:∃J,Cycle.Array τ (track D N g j) (current x a y) x.line.desk.s.g.block J (pointer D N name) ∧
    WordClockJump.Good (current x a y) x.line.desk.s.g.block J

#print axioms Segment.next
end Carousel
end Clock.Agenda
end WordAudit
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

namespace Clock.Agenda
open WordAudit.Clock.Merge
open WordRAM.Native WordRAM.Ordinary
open WordRAM.Native.Alarm
variable {M : Nat→Int} {K : Nat} {lane sideBit : Bool}
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}

variable {ns:List Nat} {p:Nat}

open WordClockMin (task)

open WordRAM.FieldCPU
open WordAudit.Foreign.Weave (emit width)

open WordRAM.FieldCPU.Repair.Reseat
open Cycle (loc)
open Pane (address)
variable {υ:State b f} {D₀ N shift line backup src:Nat} {X:RollCode.Tape F}



namespace Carousel
open WordAudit.Foreign.Weave (Slots Capped)
open Shelf (height lbuf rbuf)
open Repair.Reseat.SeedStage.Full.Preorder (Vacant)
variable {ch h id stepIndex:Nat} {J:Nat→Nat}


theorem succ (D N g i:Nat):track D N g (i+1)=track D N g i+18*g:=by
  unfold track
  simp only [Nat.add_mul,Nat.one_mul];omega

theorem mono (D N g:Nat) (v:i≤j):track D N g i≤track D N g j:=
  Nat.add_le_add_left (Nat.mul_le_mul_right g (Nat.mul_le_mul_right 18 v)) _

theorem copyCells {color:Nat→Nat} (a:Cycle.Array σ line xs color J name)
    (off:∀i,line≤i→i<loc line xs.length→index τ i=index σ i):
    Cycle.Array τ line xs color J name:=by
  refine ⟨a.lo,a.hi,?_⟩
  intro j i v
  have:=(List.getElem?_eq_some_iff.mp v).choose
  rw [off _ (by unfold loc;omega) (by unfold loc;omega),off _ (by unfold loc;omega) (by unfold loc;omega),
    off _ (by unfold loc;omega) (by unfold loc;omega)]
  exact a.cells _ _ v

theorem Finished.move (a:Finished σ x name D₀ N g id lane sideBit)
    (off:∀i,track D₀ N g id≤i→i<track D₀ N g (id+1)→index τ i=index σ i)
    (r:index τ (site D₀ N id)=index σ (site D₀ N id)):
    Finished τ x name D₀ N g id lane sideBit:=by
  obtain ⟨J,valid,good⟩:=a.actual
  refine ⟨a.small,r.trans a.recorded,J,copyCells valid ?_,good⟩
  intro i l u
  have:=a.small
  unfold loc at u;exact off _ l (by rw [succ];omega)

theorem Finished.next (a:Finished σ x name D₀ N g id lane sideBit)
    (v:World σ x name h D₀ N g p)
    (s:Segment σ τ D₀ N g j) (lt:j<4) (less:id<j):
    Finished τ x name D₀ N g id lane sideBit:=by
  have lo:=v.ready.low;have pos:=v.ready.pos;have num:=v.ready.narrow
  have r:=bounds pos num D₀ (show id+1≤4 by omega)
  have k:=bounds pos num D₀ (show id≤4 by omega)
  have z:=mono D₀ N g (show id+1≤j from less)
  apply a.move
  · intro i l u
    exact s.reg i (v.room.down (by omega)) (by unfold outside site;omega)
  have b:=bounds pos num D₀ (show j+1≤4 by omega)
  exact s.reg _ (v.room.down (by unfold site;omega)) (by unfold outside site;omega)

theorem World.setup (e:World σ x name h D₀ N g p)
    (same:∀i,Small b i→i<3 ∨ 26<i→index τ i=index σ i):
    World τ x name h D₀ N g p:=by
  apply e.next
  intro i h
  exact same _ (e.room.down (by unfold follows at h;omega)) h.1

theorem World.advance (e:World σ x name h D₀ N g p)
    (lt:id<4)
    (same:Kept σ τ D₀ N (lbuf D₀ N g) (track D₀ N g id) k)
    (bound:k≤6*g): World τ x name h D₀ N g p:=by
  have lo:=e.ready.low;have pos:=e.ready.pos;have num:=e.ready.narrow
  have a:=Shelf.layout (D₀:=D₀) pos num
  unfold rbuf at a
  have r:=bounds pos num D₀ (show id+1≤4 by omega)
  have k0:=bounds pos num D₀ (show id≤4 by omega)
  rw [succ] at r
  apply e.next
  intro i h
  unfold follows at h
  exact same.ix _ (e.room.down (by omega)) (by unfold hush;omega) (by unfold far loc;omega)

#print axioms Finished.next
end Carousel
end Clock.Agenda
end WordAudit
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

namespace Clock.Agenda
open WordAudit.Clock.Merge
open WordRAM.Native WordRAM.Ordinary
open WordRAM.Native.Alarm
variable {M : Nat→Int} {K : Nat} {lane sideBit : Bool}
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}

variable {ns:List Nat} {p:Nat}

open WordClockMin (task)

open WordRAM.FieldCPU
open WordAudit.Foreign.Weave (emit width)

open WordRAM.FieldCPU.Repair.Reseat
open Cycle (loc)
open Pane (address)
variable {υ:State b f} {D₀ N shift line backup src:Nat} {X:RollCode.Tape F}



namespace Carousel
open WordAudit.Foreign.Weave (Slots Capped)
open Shelf (height lbuf rbuf)
open Repair.Reseat.SeedStage.Full.Preorder (Vacant)
variable {ch h id stepIndex:Nat} {J:Nat→Nat}


set_option linter.unusedSectionVars false
theorem Matrix.keep {s t:Slots} (e:Matrix s h D₀ N g p)
    (held:∀i,reserve i→t i=s i):Matrix t h D₀ N g p:=by
  have v:=e.high
  have lo:=e.low
  obtain ⟨z,m,l,r,w,y⟩:=e.scale
  exact ⟨v,lo,e.origin,by rw [held _ (by unfold reserve;omega),e.ptr],
    (held _ (by unfold reserve;omega)).trans e.size,
    (held _ (by unfold reserve;decide)).trans e.num,
    (held _ (by unfold reserve;decide)).trans e.zero,
    ⟨z,m,(held _ (by unfold reserve;omega)).trans l,(held _ (by unfold reserve;omega)).trans r,w,y⟩,
    e.pos,e.narrow,e.maxp⟩

theorem launch (L:Lines b pc (emit (bootstrap h) pc) prog) (here:σ.pc.val=pc)
    (bids:ReadyClock sc u x) (card:Card σ D₀ N p x name)
    (vac:Vacant σ x name D₀ N)
    (atlas:Shelf.Atlas σ D₀ N g)
    (mat:Matrix (index σ) h D₀ N g p)
    (room:Small b (D₀+103*N)) (which:p=Agenda.shift D₀ N)
    (lo:3*N≤D₀) (size:(task x).xs.length≤6*g)
    (aliasEnd:index σ 20=p+N) (low:Capped (index σ) n) (sm:Small b (n+(378*N+352))):
    ∃τ j,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) j ∧ j≤378*N+352 ∧
      τ.pc.val=pc+width (bootstrap h) ∧ World τ x name h D₀ N g p ∧
      (∀i,Small b i→ reserve i→index τ i=index σ i) ∧ τ.data=σ.data ∧ τ.out=σ.out:=by
  have uniq:(task x).xs.Nodup:=bids.1.state.mounted.st.armed.ready.live.sparse.1
  have uniq':((task x).xs.map name).Nodup:=uniq.map_on card.inject
  have fit (i:Nat) (m:i∈(task x).xs.map name):i<N:=by
    obtain ⟨k,e,rfl⟩:=List.mem_map.mp m;exact card.bound _ e
  obtain ⟨z,m,w,q,c,t⟩:=mat.scale
  obtain ⟨s,bod,r,keep⟩:=written mat.high mat.ptr mat.size mat.num mat.low
    w q c t aliasEnd _ uniq' fit (by rw [List.length_map];exact card.size) (Raw.cardTags card vac)
  have y:=mat.low;have a:=mat.origin;have := mat.pos;have := mat.narrow
  have cap:=room.down (Nat.le_trans (bootstrap_peak mat.high) (by omega))
  obtain ⟨τ,j,ev,pay,pos,eq,dat,out⟩:=WordAudit.Foreign.Weave.realize (C:=C) (I:=I) (H:=H)
    bod L cap here low sm
  rw [List.length_map] at r
  have same(i:Nat)(si:Small b i)(b:reserve i):index τ i=index σ i:=(eq _ si).trans (keep _ b)
  have hl (i:Nat) (hi:i≤D₀+103*N) (b:reserve i):index τ i=index σ i:=same i (room.down hi) b
  have posG:=mat.pos;have sz:=mat.narrow
  have g0:=Shelf.small _ posG
  have lt:=mat.high
  refine ⟨τ,j,ev,pay,pos,⟨moveCard card ?_,atlas.keep ?_,?_,⟨?_,?_,?_,?_⟩,room,which,lo,size⟩,
    same,dat,out⟩
  · intro i h;unfold band at h;exact hl _ (by omega) (by unfold reserve;omega)
  · intro i l k;unfold Shelf.cells at l;unfold Shelf.links Shelf.cells at k
    exact hl _ (by omega) (by unfold reserve;omega)
  · exact ⟨lt,y,a,by rw [hl _ (by omega) (by unfold reserve;omega),mat.ptr],
      (hl _ (by omega) (by unfold reserve;omega)).trans mat.size,
      (hl _ (by omega) (by unfold reserve;decide)).trans mat.num,
      (hl _ (by omega) (by unfold reserve;decide)).trans mat.zero,
      ⟨z,m,(hl _ (by omega) (by unfold reserve;omega)).trans w,
        (hl _ (by omega) (by unfold reserve;omega)).trans q,c,t⟩,posG,sz,mat.maxp⟩
  · exact (eq _ (room.down (by omega))).trans r.begin
  · exact (eq _ (room.down (by omega))).trans r.stop
  · exact (eq _ (room.down (by omega))).trans r.atEnd
  exact (eq _ (room.down (by omega))).trans r.size
#print axioms launch
end Carousel
end Clock.Agenda
end WordAudit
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

namespace Clock.Agenda
open WordAudit.Clock.Merge
open WordRAM.Native WordRAM.Ordinary
open WordRAM.Native.Alarm
variable {M : Nat→Int} {K : Nat} {lane sideBit : Bool}
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}

variable {ns:List Nat} {p:Nat}

open WordClockMin (task)

open WordRAM.FieldCPU
open WordAudit.Foreign.Weave (emit width)

open WordRAM.FieldCPU.Repair.Reseat
open Cycle (loc)
open Pane (address)
variable {υ:State b f} {D₀ N shift line backup src:Nat} {X:RollCode.Tape F}



namespace Carousel
open WordAudit.Foreign.Weave (Slots Capped)
open Shelf (height lbuf rbuf)
open Repair.Reseat.SeedStage.Full.Preorder (Vacant)
variable {ch h id stepIndex:Nat} {J:Nat→Nat}


def enter (h i:Nat) (l y:Bool):=setup h (i*18) (codeFlag l y)
def second (pc h i:Nat) (l y:Bool):=pc+width (enter h i l y)
def third (pc h i:Nat) (l y:Bool):=settledPc (second pc h i l y)
def finalPc (pc h i:Nat) (l y:Bool):=third pc h i l y+width (record i)
def source (pc h i:Nat) (l y:Bool):=emit (enter h i l y) pc ++
  (image (second pc h i l y) ++ emit (record i) (third pc h i l y))

theorem imageEnd (pc:Nat):pc+(image pc).length=settledPc pc:=by
  simp only [image,LabelMap.code,List.length_append,sizeLane,WordAudit.Foreign.Weave.span]
  rw [show (Strip.code (LabelMap.loadPc (tunedPc pc)) (LabelMap.finishPc (tunedPc pc))).length=25 from rfl]
  unfold settledPc LabelMap.nextPc LabelMap.finishPc LabelMap.loadPc tunedPc
    exitPc squeezePc controlPc agendaPc gatePc
  omega

theorem sizeSource (pc h i:Nat) (l y:Bool):pc+(source pc h i l y).length=finalPc pc h i l y:=by
  have:=imageEnd (second pc h i l y)
  simp only [source,List.length_append,WordAudit.Foreign.Weave.span]
  unfold finalPc third
  dsimp only [second] at *
  omega

theorem stages (place:At pc (source pc h id lane sideBit) prog)
    (cap:Small b (finalPc pc h id lane sideBit)):
    Lines b pc (emit (enter h id lane sideBit) pc) prog ∧
    At (second pc h id lane sideBit) (image (second pc h id lane sideBit)) prog ∧
    Small b (third pc h id lane sideBit) ∧
    Lines b (third pc h id lane sideBit) (emit (record id) (third pc h id lane sideBit)) prog:=by
  let nxt:=second pc h id lane sideBit
  let dst:=third pc h id lane sideBit
  have t:Small b dst:=cap.down (Nat.le_add_right ..)
  have e:nxt+(image nxt).length=dst:=imageEnd _
  have u:Small b nxt:=t.down (by omega)
  unfold source at place
  obtain ⟨a,c⟩:=place.split (WordAudit.Foreign.Weave.span ..)
  obtain ⟨s,w⟩:=c.split (n:=(image nxt).length) rfl
  change At (nxt+(image nxt).length) _ _ at w
  rw [e] at w
  exact ⟨a.lines (WordAudit.Foreign.Weave.span ..) u,s,t,w.lines (WordAudit.Foreign.Weave.span ..) cap⟩
#print axioms stages
end Carousel
end Clock.Agenda
end WordAudit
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

namespace Clock.Agenda
open WordAudit.Clock.Merge
open WordRAM.Native WordRAM.Ordinary
open WordRAM.Native.Alarm
variable {M : Nat→Int} {K : Nat} {lane sideBit : Bool}
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}

variable {ns:List Nat} {p:Nat}

open WordClockMin (task)

open WordRAM.FieldCPU
open WordAudit.Foreign.Weave (emit width)

open WordRAM.FieldCPU.Repair.Reseat
open Cycle (loc)
open Pane (address)
variable {υ:State b f} {D₀ N shift line backup src:Nat} {X:RollCode.Tape F}



namespace Carousel
open WordAudit.Foreign.Weave (Slots Capped)
open Shelf (height lbuf rbuf)
open Repair.Reseat.SeedStage.Full.Preorder (Vacant)
variable {ch h id stepIndex:Nat} {J:Nat→Nat}


variable {γ:State b f} {H' H₀:File b} {A:Virtual.Feed.Map} {L₀ R₀:Nat→Nat}
open Virtual (vector prices)
open Virtual.Feed (Quoted rows)

theorem finishLane
    (v:World σ x name h D₀ N g p)
    (lt:id<4)
    (openAt:Opened σ τ D₀ N g p (task x).xs.length (id*18) (codeFlag lane sideBit))
    (kept:Kept τ υ D₀ N (lbuf D₀ N g) (track D₀ N g id) (current x lane sideBit).length)
    (arr:Cycle.Array υ (track D₀ N g id) (current x lane sideBit) x.line.desk.s.g.block J (pointer D₀ N name))
    (jump:WordClockJump.Good (current x lane sideBit) x.line.desk.s.g.block J)
    (tail:index υ 23=loc (track D₀ N g id) (current x lane sideBit).length)
    (length:(current x lane sideBit).length≤6*g)
    (L:Lines b pc (emit (record id) pc) prog)
    (here:υ.pc.val=pc) (low:Arena.Low υ n) (sm:Small b (n+price N)):
    ∃δ j,Run C I prog ⟨υ,H⟩ (.step ⟨δ,H⟩) j ∧ j≤price N ∧ δ.pc.val=pc+width (record id) ∧
      Segment σ δ D₀ N g id ∧ Finished δ x name D₀ N g id lane sideBit:=by
  have size:=v.ready.narrow;have pos:=v.ready.pos;have tr:=v.ready.low
  have w:World υ x name h D₀ N g p:=(v.setup openAt.same).advance lt kept length
  obtain ⟨δ,j,r,fee,eq,rec,z,dat,out⟩:=useEnd (C:=C) (I:=I) (H:=H) L here w.tagged w.ready.num tr lt
    v.room (by omega) (fun i=>low (idx b i)) sm
  have a:=bounds pos size D₀ lt
  have c:=bounds pos size D₀ (show id≤4 by omega)
  rw [succ] at a
  have k:loc (track D₀ N g id) (current x lane sideBit).length≤track D₀ N g id+18*g:=by
    unfold loc;omega
  refine ⟨δ,j,r,fee,eq,⟨?_,dat.trans (kept.data.trans openAt.data),
    out.trans (kept.out.trans openAt.out)⟩,
    ⟨length,rec.trans tail,J,copyCells arr ?_,jump⟩⟩
  · intro i sm e
    unfold outside at e
    rw [succ] at e
    rw [z i sm (by omega) (by omega) e.2.2.2.2,kept.ix _ sm (by unfold hush;omega)
      (by unfold far;omega),openAt.same i sm e.1]
  intro i l u
  exact z _ (arr.hi.down (by omega)) (by omega) (by omega) (by unfold site;omega)

def bill (x:Sheet F P) (r w g N:Nat) (l y:Bool):=
    budget N+fee x r w (height g) N (current x l y).length+price N

theorem single
    (bids:ReadyClock sc u x)
    (v:World σ x A.name h D₀ N (grand u) p)
    (lt:id<4) (L:At pc (source pc h id lane sideBit) prog) (sm:Small b (finalPc pc h id lane sideBit))
    (book:Quoted sc u x A H₀ mapping m r w K p N V M L₀ R₀)
    (live:Virtual.StateOf H V M m r w K L₀ R₀ (rows p N))
    (here:σ.pc.val=pc) (low:Arena.Low σ n) (lit:Address.static (erase prog)≤n)
    (cap:Small b (n+bill x r w (grand u) N lane sideBit)):
    ∃δ H' j,Run C I prog ⟨σ,H⟩ (.step ⟨δ,H'⟩) j ∧ j≤bill x r w (grand u) N lane sideBit ∧
      δ.pc.val=finalPc pc h id lane sideBit ∧ Segment σ δ D₀ N (grand u) id ∧
      Finished δ x A.name D₀ N (grand u) id lane sideBit ∧ Scratch.Washed H H':=by
  obtain ⟨beginAt,wireAt,sm',recAt⟩:=stages L sm
  have h0:=v.ready.high;have pos:=v.ready.pos;have num:=v.ready.narrow;have k:=v.ready.origin
  obtain ⟨τ,x1,u1,t1,f1,init⟩:=openLane (C:=C) (I:=I) (H:=H) v.tagged v.ready (id*18)
    (codeFlag lane sideBit) (by omega) (by cases lane<;>cases sideBit<;>decide)
    beginAt here (fun i=>low (idx b i)) (v.room.down (by omega))
    (cap.down (by unfold bill;omega))
  have a:=v.setup init.same
  have bound:track D₀ N (grand u) id+N≤D₀+56*N:=by
    have z:=Nat.mul_le_mul_right (grand u) (show id*18≤54 by omega)
    unfold track;omega
  have e:Split D₀ N p (lbuf D₀ N (grand u)) (rbuf D₀ N (grand u))
      (height (grand u)) (track D₀ N (grand u) id) (D₀+56*N):=by
    rw [v.which];exact Agenda.split _ pos num v.low (by unfold track;omega) bound
  have eq:=book.equipped lane sideBit
  have sz:=Shelf.small _ pos
  have size:=v.size
  obtain ⟨υ,Y,y,J,u2,f2,arr,jump,kept,tail,wash,later,t2⟩:=
    wireEnd (C:=C) (I:=I) (H:=H) (lane:=lane) (sideBit:=sideBit)
      (mapping:=mapping) (m:=rows p N) (r:=r) (w:=w) (K:=K)
      (V:=vector V L₀ R₀) (M:=prices M L₀ R₀)
      bids wireAt sm' a.card e (by unfold rbuf;omega) init.handle init.first init.last init.mark
      (by omega) (by change _≤Shelf.span (grand u);omega)
      (Shelf.pattern a.view init.plan)
      ⟨live.table,eq.stored,eq.order,eq.covers,eq.size,eq.room⟩
      f1 (Arena.bound low lit u1) (Nat.le_trans lit (Nat.le_add_right _ _))
      (cap.down (by unfold bill;omega))
  have y0:=Nat.le_trans (members bids lane sideBit).2 size
  obtain ⟨δ,j,u3,t3,f3,s,h⟩:=finishLane (C:=C) (I:=I) (H:=Y) v lt init kept arr jump tail
      y0 recAt f2 later (cap.down (by unfold bill;omega))
  exact ⟨δ,Y,_,(u1.append u2).append u3,by unfold bill;omega,f3,s,h,wash⟩
#print axioms single
end Carousel
end Clock.Agenda
end WordAudit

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

namespace Clock.Agenda
open WordAudit.Clock.Merge
open WordRAM.Native WordRAM.Ordinary
open WordRAM.Native.Alarm
variable {M : Nat→Int} {K : Nat} {lane sideBit : Bool}
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}

variable {ns:List Nat} {p:Nat}

open WordClockMin (task)

open WordRAM.FieldCPU
open WordAudit.Foreign.Weave (emit width)

open WordRAM.FieldCPU.Repair.Reseat
open Cycle (loc)
open Pane (address)
variable {υ:State b f} {D₀ N shift line backup src:Nat} {X:RollCode.Tape F}



namespace Carousel
open WordAudit.Foreign.Weave (Slots Capped)
open Shelf (height lbuf rbuf)
open Repair.Reseat.SeedStage.Full.Preorder (Vacant)
variable {ch h id stepIndex:Nat} {J:Nat→Nat}


variable {γ:State b f} {H' H₀:File b} {A:Virtual.Feed.Map} {L₀ R₀:Nat→Nat}
open Virtual (vector prices)
open Virtual.Feed (Quoted rows)

def arm (i:Nat):=decide (i<2)
def hand (i:Nat):=decide (i%2=0)
def rank (l y:Bool):=(if l then 0 else 2)+(if y then 0 else 1)
theorem spec (l y:Bool):rank l y<4 ∧ arm (rank l y)=l ∧ hand (rank l y)=y:=by
  cases l <;>cases y<;>decide

def nextPc (pc h:Nat):Nat→Nat
  | 0=>pc+width (bootstrap h)
  | i+1=>finalPc (nextPc pc h i) h i (arm i) (hand i)
def tape (pc h:Nat):Nat→List Code
  | 0=>emit (bootstrap h) pc
  | i+1=>tape pc h i ++ source (nextPc pc h i) h i (arm i) (hand i)
def credit (x:Sheet F P) (r w g N:Nat):Nat→Nat
  | 0=>378*N+352
  | i+1=>credit x r w g N i+bill x r w g N (arm i) (hand i)

theorem endpoint (pc h i:Nat):pc+(tape pc h i).length=nextPc pc h i:=by
  induction i with
  | zero=>simp only [nextPc,tape,WordAudit.Foreign.Weave.span]
  | succ i ih=>
    rw [tape,nextPc,List.length_append,←Nat.add_assoc,ih,sizeSource]

def farOut (D N i:Nat):Prop:=reserve i ∧
    (i<D+42*N ∨ D+48*N≤i) ∧ (i<D+53*N ∨ D+57*N≤i) ∧
    (i<D+102*N ∨ D+103*N≤i)
structure Partial (σ τ:State b f) (x:Sheet F P) (name:Nat→Nat) (h D N g p i:Nat):Prop where
  world:World τ x name h D N g p
  arrays:∀j<i,Finished τ x name D N g j (arm j) (hand j)
  frame:∀k,Small b k→farOut D N k→index τ k=index σ k
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem Partial.add (a:Partial σ τ x name h D₀ N g p id) (lt:id<4)
    (v:Segment τ υ D₀ N g id) (f:Finished υ x name D₀ N g id (arm id) (hand id)):
    Partial σ υ x name h D₀ N g p (id+1):=by
  refine ⟨v.next a.world lt,?_,?_,v.data.trans a.data,v.out.trans a.out⟩
  · intro j less
    by_cases z:j=id
    · exact z.symm ▸ f
    have l:j<id:=by omega
    exact (a.arrays j l).next a.world v lt l
  intro j sm off
  have pos:=a.world.ready.pos
  have k:=a.world.ready.narrow
  have lo:=bounds pos k D₀ (show id+1≤4 from lt)
  have hi:=bounds pos k D₀ (show id≤4 by omega)
  have s:D₀+42*N≤lbuf D₀ N g:=by unfold lbuf Shelf.mark Shelf.links Shelf.cells;omega
  apply Eq.trans _ (a.frame _ sm off)
  exact v.reg _ sm (by unfold farOut reserve at off;unfold outside site;omega)

theorem Partial.completed (a:Partial σ τ x name h D₀ N g p 4) (l y:Bool):
    Finished τ x name D₀ N g (rank l y) l y:=by
  obtain ⟨lt,s,k⟩:=spec l y
  have x:=a.arrays _ lt
  rw [s,k] at x
  exact x

theorem sweep (L:At pc (tape pc h id) prog) (here:σ.pc.val=pc)
    (bids:ReadyClock sc u x) (card:Card σ D₀ N p x A.name)
    (vac:Vacant σ x A.name D₀ N)
    (atlas:Shelf.Atlas σ D₀ N (grand u))
    (mat:Matrix (index σ) h D₀ N (grand u) p)
    (room:Small b (D₀+103*N)) (which:p=Agenda.shift D₀ N)
    (lo:3*N≤D₀) (size:(task x).xs.length≤6*grand u)
    (aliasEnd:index σ 20=p+N)
    (book:Quoted sc u x A H₀ mapping m r w K p N V M L₀ R₀)
    (live:Virtual.StateOf H V M m r w K L₀ R₀ (rows p N))
    (low:Arena.Low σ n) (lit:Address.static (erase prog)≤n)
    (le:id≤4) (sm:Small b (nextPc pc h id))
    (cap:Small b (n+credit x r w (grand u) N id)):
    ∃τ H' j,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H'⟩) j ∧ j≤credit x r w (grand u) N id ∧
       τ.pc.val=nextPc pc h id ∧ Partial σ τ x A.name h D₀ N (grand u) p id ∧
       Scratch.Washed H H':=by
  induction id with
  | zero=>
    rw [tape] at L;rw [nextPc] at sm
    obtain ⟨τ,j,ev,pay,f,v,q,t,y⟩:=launch (C:=C) (I:=I) (H:=H)
      (L.lines (WordAudit.Foreign.Weave.span ..) sm) here bids card vac atlas mat room which
      lo size aliasEnd (fun i=>low (idx b i)) cap
    exact ⟨τ,H,j,ev,pay,f,⟨v,fun _ l=>False.elim (by omega),fun k sk w=>q k sk w.1,t,y⟩,
      Scratch.Washed.of_clean (Scratch.Clean.same _)⟩
  | succ i ih=>
    rw [tape] at L
    rw [credit] at cap
    obtain ⟨a,b₁⟩:=L.split (n:=(tape pc h i).length) rfl
    rw [endpoint] at b₁
    have before:nextPc pc h i≤nextPc pc h (i+1):=by
      rw [←endpoint pc h (i+1),tape,List.length_append,←Nat.add_assoc,endpoint];omega
    obtain ⟨τ,J,j,v,pay,f,a₀,k⟩:=ih a (by omega) (sm.down before) (cap.down (by omega))
    have low':=Arena.bound low lit v
    have:=mat.low
    obtain ⟨υ,Y,d,o,bill,done,g,did,r₁⟩:=single (C:=C) (I:=I) bids a₀.world le b₁ sm book
      (k.stateOf live (room.down (by omega))) f low' (Nat.le_trans lit (Nat.le_add_right _ _))
      (cap.down (by omega))
    exact ⟨υ,Y,_,v.append o,by rw [credit];omega,done,a₀.add le g did,k.trans r₁⟩
#print axioms sweep
end Carousel
end Clock.Agenda
end WordAudit
