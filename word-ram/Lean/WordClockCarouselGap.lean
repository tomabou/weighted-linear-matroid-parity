import WordClockCarouselProof
import WordClockGapQuote
import WordClockGapRank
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

namespace Desk
def stable (i:Nat):=i<3 ∨ 26<i
def bounded (i:Nat):=i<4
def laneRegs (i j:Nat):=plusBy 8 27 1 38 ⋈ₛ plusBy 11 8 34 (j*18) ⋈ₛ plusBy 8 8 34 (i*18) ⋈ₛ plusBy 12 27 1 87 ⋈ₛ plusBy 17 33 1 1 ⋈ₛ inc 8 ⋈ₛ inc 8

theorem readyRegs (u0:Slots) (e:Ticket u0 D N p g xLen) (size:u0 1=N) (narrow:32*g≤N)
    (i j:Nat) (l:i<4) (r:j<4):
    ∃t,Paint (laneRegs i j) u0 t (540*N+500) ∧
      t 8=track D N g i+2 ∧ t 11=track D N g j ∧ t 12=D+102*N ∧ t 17=p+2*N ∧
      ∀i,stable i→t i=u0 i:=by
  have left:=Nat.mul_le_mul_right (4*g+2) (show i*18≤54 by omega)
  have right:=Nat.mul_le_mul_right (4*g+2) (show j*18≤54 by omega)
  obtain ⟨u1,p1,e1,r1⟩:=addBy u0 8 27 1 38 (by decide) (by decide) (by decide)
  rw [size] at p1 e1
  rw [e.begin] at e1
  obtain ⟨u2,p2,e2,r2⟩:=addBy u1 11 8 34 (j*18) (by decide) (by decide) (by decide)
  rw [r1 34 (by decide) (by decide),e.size] at p2 e2
  rw [e1] at e2
  obtain ⟨u3,p3,e3,r3⟩:=addBy u2 8 8 34 (i*18) (by decide) (by decide) (by decide)
  rw [r2 34 (by decide) (by decide),r1 34 (by decide) (by decide),e.size] at p3 e3
  rw [r2 8 (by decide) (by decide),e1] at e3
  obtain ⟨u4,p4,e4,r4⟩:=addBy u3 12 27 1 87 (by decide) (by decide) (by decide)
  rw [r3 1 (by decide) (by decide),r2 1 (by decide) (by decide),r1 1 (by decide) (by decide),size] at p4 e4
  rw [r3 27 (by decide) (by decide),r2 27 (by decide) (by decide),r1 27 (by decide) (by decide),e.begin] at e4
  obtain ⟨u5,p5,e5,r5⟩:=addBy u4 17 33 1 1 (by decide) (by decide) (by decide)
  rw [r4 1 (by decide) (by decide),r3 1 (by decide) (by decide),r2 1 (by decide) (by decide),r1 1 (by decide) (by decide),size] at p5 e5
  rw [r4 33 (by decide) (by decide),r3 33 (by decide) (by decide),r2 33 (by decide) (by decide),r1 33 (by decide) (by decide),e.atEnd] at e5
  obtain ⟨u6,p6,e6,r6⟩:=tick u5 8
  rw [r5 8 (by decide) (by decide),r4 8 (by decide) (by decide),e3] at e6
  obtain ⟨u7,p7,e7,r7⟩:=tick u6 8
  rw [e6] at e7
  refine ⟨u7,(p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p7))))))).le (by omega),?_,?_,?_,?_,?_⟩
  · rw [e7];unfold track;omega
  · rw [r7 11 (by decide),r6 11 (by decide),r5 11 (by decide) (by decide),r4 11 (by decide) (by decide),r3 11 (by decide) (by decide),e2];unfold track;omega
  · rw [r7 12 (by decide),r6 12 (by decide),r5 12 (by decide) (by decide),e4];omega
  · rw [r7 17 (by decide),r6 17 (by decide),e5];omega
  intro i m0;unfold stable at m0
  rw [r7 _ (by omega),r6 _ (by omega),r5 _ (by omega) (by omega),r4 _ (by omega) (by omega),r3 _ (by omega) (by omega),r2 _ (by omega) (by omega),r1 _ (by omega) (by omega)]

def readEnd:=read 10 13 ⋈ₛ read 9 12 ⋈ₛ inc 9 ⋈ₛ inc 9
def grab (i j:Nat):=copy 13 12 ⋈ₛ Selector.many 12 i ⋈ₛ Selector.many 13 j ⋈ₛ readEnd
theorem pull (s:Slots) (x:s 12=site D N i) (y:s 13=site D N j)
    (lo:34<D+11*N):
    ∃u,Paint readEnd s u 4 ∧ u 9=s (site D N i)+2 ∧ u 10=s (site D N j) ∧
      ∀k,k≠9→k≠10→u k=s k:=by
  refine ⟨_,⟨_,Draw.join (Draw.op _ (.mov (.reg 10) (.ptr 13))) (Draw.join (Draw.op _ (.mov (.reg 9) (.ptr 12))) (Draw.join (Draw.op _ (.inc 9)) (Draw.op _ (.inc 9)))),by decide⟩,?_,?_,?_⟩
  · simp [action,result,port,Foreign.Weave.target,write,x,show site D N i≠10 by unfold site;omega]
  · simp [action,result,port,Foreign.Weave.target,write,y]
  intro k r w;simp [action,port,Foreign.Weave.target,write,r,w]

def slab (i j:Nat):=laneRegs i j ⋈ₛ grab i j
theorem filled (e:Ticket s D N p g xLen) (size:s 1=N) (narrow:32*g≤N)
    (i j:Nat) (l:i<4) (r:j<4) (lo:34<D+11*N):
    ∃t,Paint (slab i j) s t (540*N+514) ∧
      t 8=track D N g i+2 ∧ t 11=track D N g j ∧ t 17=p+2*N ∧
      t 9=s (site D N i)+2 ∧ t 10=s (site D N j) ∧ ∀i,stable i→t i=s i:=by
  obtain ⟨u,q,head,line,ptr,orig,m⟩:=readyRegs s e size narrow i j l r
  obtain ⟨a,q1,w1,b⟩:=moved u 13 12
  obtain ⟨v,q2,w2,c⟩:=Selector.repeats a 12 i
  obtain ⟨z,q3,w3,d⟩:=Selector.repeats v 13 j
  have x:z 12=site D N i:=by rw [d _ (by decide),w2,b _ (by decide),ptr];rfl
  have y:z 13=site D N j:=by rw [w3,c _ (by decide),w1,ptr];rfl
  obtain ⟨t,h,rx,ry,keep⟩:=pull z x y lo
  have back (k:Nat) (r:k≠12) (w:k≠13):z k=u k:=by rw [d _ w,c _ r,b _ w]
  have siteAt (k:Nat):z (site D N k)=s (site D N k):=
    (back _ (by unfold site;omega) (by unfold site;omega)).trans (m _ (by unfold stable site;omega))
  refine ⟨t,(q.join (q1.join (q2.join (q3.join h)))).le (by omega),
    (keep _ (by decide) (by decide)).trans ((back _ (by decide) (by decide)).trans head),
    (keep _ (by decide) (by decide)).trans ((back _ (by decide) (by decide)).trans line),
    (keep _ (by decide) (by decide)).trans ((back _ (by decide) (by decide)).trans orig),
    by rw [rx,siteAt],by rw [ry,siteAt],?_⟩
  intro k f;rw [keep _ (by unfold stable at f;omega) (by unfold stable at f;omega),
    back _ (by unfold stable at f;omega) (by unfold stable at f;omega),m _ f]
#print axioms filled
end Desk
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

namespace Desk
def probe (w:Nat):=plusBy 22 27 1 42 ⋈ₛ plusBy 23 27 1 44 ⋈ₛ plusBy 24 27 1 w ⋈ₛ copy 25 33

theorem formed (u0:Slots) (e:Ticket u0 D N p g xLen) (num:u0 1=N)
    (w:Nat) (max:w≤81):
    ∃t,Paint (probe w) u0 t (668*N+345) ∧
      t 22=D+57*N ∧ t 23=D+59*N ∧ t 24=D+15*N+w*N ∧ t 25=p+N ∧
      ∀i,stable i→t i=u0 i:=by
  have top:=Nat.mul_le_mul_right (4*N+2) max
  obtain ⟨u1,p1,e1,r1⟩:=addBy u0 22 27 1 42 (by decide) (by decide) (by decide)
  rw [num] at p1 e1
  rw [e.begin] at e1
  obtain ⟨u2,p2,e2,r2⟩:=addBy u1 23 27 1 44 (by decide) (by decide) (by decide)
  rw [r1 1 (by decide) (by decide),num] at p2 e2
  rw [r1 27 (by decide) (by decide),e.begin] at e2
  obtain ⟨u3,p3,e3,r3⟩:=addBy u2 24 27 1 w (by decide) (by decide) (by decide)
  rw [r2 1 (by decide) (by decide),r1 1 (by decide) (by decide),num] at p3 e3
  rw [r2 27 (by decide) (by decide),r1 27 (by decide) (by decide),e.begin] at e3
  obtain ⟨u4,p4,e4,r4⟩:=moved u3 25 33
  rw [r3 33 (by decide) (by decide),r2 33 (by decide) (by decide),r1 33 (by decide) (by decide),e.atEnd] at e4
  refine ⟨u4,(p1.join (p2.join (p3.join (p4)))).le (by omega),?_,?_,?_,?_,?_⟩
  · rw [r4 22 (by decide),r3 22 (by decide) (by decide),r2 22 (by decide) (by decide),e1];omega
  · rw [r4 23 (by decide),r3 23 (by decide) (by decide),e2];omega
  · rw [r4 24 (by decide),e3]
  · rw [e4]
  intro i m0;unfold stable at m0
  rw [r4 _ (by omega),r3 _ (by omega) (by omega),r2 _ (by omega) (by omega),r1 _ (by omega) (by omega)]

def unload (h:Nat):=plusBy 22 27 1 42 ⋈ₛ plusBy 23 27 1 44 ⋈ₛ plusBy 24 (h+5) 1 12

theorem endRegs (u0:Slots) (e:Ticket u0 D N p g xLen) (num:u0 1=N)
    (h:Nat) (hi:34<h) (start:u0 (h+5)+N=D):
    ∃t,Paint (unload h) u0 t (392*N+204) ∧
      t 22=D+57*N ∧ t 23=D+59*N ∧ t 24=D+11*N ∧
      ∀i,stable i→t i=u0 i:=by
  obtain ⟨u1,p1,e1,r1⟩:=addBy u0 22 27 1 42 (by decide) (by decide) (by decide)
  rw [num] at p1 e1
  rw [e.begin] at e1
  obtain ⟨u2,p2,e2,r2⟩:=addBy u1 23 27 1 44 (by decide) (by decide) (by decide)
  rw [r1 1 (by decide) (by decide),num] at p2 e2
  rw [r1 27 (by decide) (by decide),e.begin] at e2
  obtain ⟨u3,p3,e3,r3⟩:=addBy u2 24 (h+5) 1 12 (by omega) (by omega) (by omega)
  rw [r2 1 (by decide) (by decide),r1 1 (by decide) (by decide),num] at p3 e3
  rw [r2 (h+5) (by omega) (by omega),r1 (h+5) (by omega) (by omega)] at e3
  refine ⟨u3,(p1.join (p2.join (p3))).le (by omega),?_,?_,?_,?_⟩
  · rw [r3 22 (by decide) (by decide),r2 22 (by decide) (by decide),e1];omega
  · rw [r3 23 (by decide) (by decide),e2];omega
  · rw [e3];omega
  intro i m0;unfold stable at m0
  rw [r3 _ (by omega) (by omega),r2 _ (by omega) (by omega),r1 _ (by omega) (by omega)]

def address:=copy 22 27 ⋈ₛ copy 23 32 ⋈ₛ plusBy 24 27 1 86

theorem rankRegs (u0:Slots) (e:Ticket u0 D N p g xLen) (num:u0 1=N):
    ∃t,Paint address u0 t (344*N+176) ∧
      t 22=D+15*N ∧ t 23=D+15*N+xLen ∧ t 24=D+101*N ∧
      ∀i,stable i→t i=u0 i:=by
  obtain ⟨u1,p1,e1,r1⟩:=moved u0 22 27
  rw [e.begin] at e1
  obtain ⟨u2,p2,e2,r2⟩:=moved u1 23 32
  rw [r1 32 (by decide),e.stop] at e2
  obtain ⟨u3,p3,e3,r3⟩:=addBy u2 24 27 1 86 (by decide) (by decide) (by decide)
  rw [r2 1 (by decide),r1 1 (by decide),num] at p3 e3
  rw [r2 27 (by decide),r1 27 (by decide),e.begin] at e3
  refine ⟨u3,(p1.join (p2.join (p3))).le (by omega),?_,?_,?_,?_⟩
  · rw [r3 22 (by decide) (by decide),r2 22 (by decide),e1]
  · rw [r3 23 (by decide) (by decide),e2]
  · rw [e3];omega
  intro i m0;unfold stable at m0
  rw [r3 _ (by omega) (by omega),r2 _ (by omega),r1 _ (by omega)]

#print axioms endRegs
end Desk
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

namespace Desk

theorem amount (a b c i : Nat) (s:a≤34) (t:b≤34) (v:c≤34):
    peak (plusBy a b c i)≤34:=by
  have e:peak (times a c i)≤34:=by
    induction i with
    | zero=>simpa [times,peak,copy,limit,bound] using s
    | succ k ih=>
      change max (peak (add a c)) (peak (times a c k))≤34
      exact Nat.max_le.mpr ⟨by simp [peak,add,inc,clear,count,limit,s,v],ih⟩
  exact Nat.max_le.mpr ⟨show peak (copy a b)≤34 by simp [peak,copy,limit,bound,s,t],e⟩

theorem many (a i:Nat) (s:a≤34):peak (Selector.many a i)≤34:=by
  induction i with
  | zero=>simpa [Selector.many,peak,copy,limit,bound] using s
  | succ k ih=>exact Nat.max_le.mpr ⟨show peak (inc a)≤34 from s,ih⟩

theorem slab_peak (i j:Nat):peak (slab i j)≤34:=by
  have u:peak (laneRegs i j)≤34:=
    Nat.max_le.mpr ⟨amount 8 27 1 38 (by decide) (by decide) (by decide),Nat.max_le.mpr
      ⟨amount 11 8 34 (j*18) (by decide) (by decide) (by decide),Nat.max_le.mpr
      ⟨amount 8 8 34 (i*18) (by decide) (by decide) (by decide),Nat.max_le.mpr
      ⟨amount 12 27 1 87 (by decide) (by decide) (by decide),Nat.max_le.mpr
      ⟨amount 17 33 1 1 (by decide) (by decide) (by decide),by decide⟩⟩⟩⟩⟩
  have v:peak (grab i j)≤34:=
    Nat.max_le.mpr ⟨show peak (copy 13 12)≤34 by decide,Nat.max_le.mpr ⟨many 12 i (by decide),
      Nat.max_le.mpr ⟨many 13 j (by decide),show peak readEnd≤34 by decide⟩⟩⟩
  exact Nat.max_le.mpr ⟨u,v⟩

theorem unload_peak (h:Nat) (v:34<h):peak (unload h)≤h+5:=by
  have r:peak (times 24 1 12)≤34:=by decide
  exact Nat.max_le.mpr ⟨Nat.le_trans (show peak (plusBy 22 27 1 42)≤34 by decide) (by omega),
    Nat.max_le.mpr ⟨Nat.le_trans (show peak (plusBy 23 27 1 44)≤34 by decide) (by omega),
      Nat.max_le.mpr ⟨show peak (copy 24 (h+5))≤h+5 from Nat.max_le.mpr ⟨show 24≤h+5 by omega,le_rfl⟩,Nat.le_trans r (by omega)⟩⟩⟩
#print axioms slab_peak
end Desk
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


variable {γ:State b f} {H' H₀:File b} {A:Virtual.Feed.Map} {L₀ R₀:Nat→Nat}
open Virtual (vector prices)
open Virtual.Feed (Quoted rows)

open Gap (cache offset Loaded)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter.Large (receipt)
variable {up:Bool}

/-- Allow only the even words in descriptor cells and the cache workspace to change. -/
def secure (D N i:Nat):Prop:=Desk.stable i ∧ (i<D+96*N ∨ D+102*N≤i) ∧
    ∀k<N,i≠D+57*N+2*k

structure Guard (σ τ:State b f) (D N:Nat):Prop where
  reg:∀j,Small b j→secure D N j→index τ j=index σ j
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem Guard.trans (a:Guard σ τ D₀ N) (v:Guard τ υ D₀ N):Guard σ υ D₀ N:=
  ⟨fun i sm eq=>(v.reg i sm eq).trans (a.reg i sm eq),v.data.trans a.data,v.out.trans a.out⟩

theorem Guard.cap (a:Guard σ τ D₀ N) (sz:Small b (D₀+103*N)) (lo:34<D₀+11*N)
    (key:WordRAM.Native.Low32.Salary.Roster.Journal.Meter.Large.receipt sc u x σ mapping m V M):
    WordRAM.Native.Low32.Salary.Roster.Journal.Meter.Large.receipt sc u x τ mapping m V M:=by
  refine key.keep (sz.down (by omega)) ?_
  intro i sm v w
  exact a.reg i sm ⟨by unfold Desk.stable;omega,by omega,by intros;omega⟩

theorem Guard.finished (a:Guard σ τ D₀ N) (mat:Matrix (index σ) h D₀ N g p)
    (sz:Small b (D₀+103*N))
    (e:Finished σ x name D₀ N g (rank lane sideBit) lane sideBit):
    Finished τ x name D₀ N g (rank lane sideBit) lane sideBit:=by
  have m:=mat.pos;have n:=mat.narrow;have l:=mat.low
  have z:=(spec lane sideBit).1
  have left:=bounds m n D₀ (show rank lane sideBit≤4 by omega)
  have right:=bounds m n D₀ (show rank lane sideBit+1≤4 from z)
  apply e.move
  · intro j f k
    exact a.reg j (sz.down (by omega)) ⟨by unfold Desk.stable;omega,by omega,by intros;omega⟩
  exact a.reg _ (sz.down (by unfold site;omega))
    ⟨by unfold Desk.stable site;omega,by unfold site;omega,by unfold site;intros;omega⟩

theorem Guard.tagged (a:Guard σ τ D₀ N) (v:World σ x name h D₀ N g p):
    Ticket (index τ) D₀ N p g (task x).xs.length:=by
  have l:=v.ready.low
  have k (j:Nat) (w:27≤j) (u:j≤34):index τ j=index σ j:=
    a.reg _ (v.room.down (by omega)) ⟨by unfold Desk.stable;omega,by omega,by intros;omega⟩
  exact ⟨(k _ (by decide) (by decide)).trans v.tagged.begin,
    (k _ (by decide) (by decide)).trans v.tagged.stop,
    (k _ (by decide) (by decide)).trans v.tagged.atEnd,
    (k _ (by decide) (by decide)).trans v.tagged.size⟩

theorem Guard.num (a:Guard σ τ D₀ N) (v:World σ x name h D₀ N g p):
    index τ 1=N ∧ index τ 2=0 ∧ index τ (h+5)+N=D₀:=by
  have l:=v.ready.low;have lt:=v.ready.high;have low:=v.ready.origin
  have m:=v.ready.pos;have n:=v.ready.narrow
  have k (j:Nat) (w:Desk.stable j) (u:j<D₀+11*N):index τ j=index σ j:=
    a.reg _ (v.room.down (by omega)) ⟨w,by omega,by intros;omega⟩
  exact ⟨(k _ (by unfold Desk.stable;omega) (by omega)).trans v.ready.num,
    (k _ (by unfold Desk.stable;omega) (by omega)).trans v.ready.zero,
    by rw [k _ (by unfold Desk.stable;omega) (by omega),v.ready.ptr]⟩

theorem Guard.restored (a:Guard σ τ D₀ N) (v:World σ x name h D₀ N g p)
    (r:∀i<N,index τ (D₀+57*N+2*i)=D₀+11*N+3*i):
    Card τ D₀ N p x name:=by
  have l:=v.ready.low
  have same (j:Nat) (lo:D₀+11*N≤j) (hi:j<D₀+16*N):index τ j=index σ j:=
    a.reg _ (v.room.down (by omega)) ⟨by unfold Desk.stable;omega,by omega,by intros;omega⟩
  have c:=v.card
  refine ⟨c.low,c.cap,c.size,c.pos,c.bound,c.inject,?_,?_⟩
  · intro j i mj
    have:=(List.getElem?_eq_some_iff.mp mj).choose
    have:=c.size
    exact (same _ (by omega) (by omega)).trans (c.addr _ _ mj)
  intro i mi
  have b:=c.bound i mi
  have wire:=a.reg (D₀+57*N+2*name i+1) (v.room.down (by omega))
    ⟨by unfold Desk.stable;omega,by omega,by intros;omega⟩
  obtain ⟨f,g₁,_,g₂,g₃⟩:=c.slot i mi
  rw [same _ (by unfold address;omega) (by unfold address;omega),
    same _ (by unfold address;omega) (by unfold address;omega),wire,
    same (address D₀ N (name i)) (by unfold address;omega) (by unfold address;omega)]
  exact ⟨f,g₁,r _ b,g₂,g₃⟩

theorem direction (bids:ReadyClock sc u x) :
    i∈current x true sideBit ↔ i∈(task x).xs ∧ (task x).g.pos i=sideBit ∧ WordClockMin.role x i=.plus:=by
  unfold current
  rw [stableAxis bids,List.mem_mergeSort,Alarm.raw,List.mem_filter]
  change _ ↔ _ ∧ _ ∧ (task x).g.role i=.plus
  have eq:WordClockMin.role x i=(task x).g.role i:=rfl
  simp [Alarm.admitted,FiveScan.high,eq]
  all_goals grind

def laneAt (D N g:Nat) (r s:Bool):=track D N g (rank r s)

def turn (r s up:Bool):=rank r s*2+(if up then 1 else 0)

def Targets (σ:State b f) (x:Sheet F P) (name:Nat→Nat) (D N g j:Nat):Prop:=
  ∀r s up,turn r s up<j→∀i∈current x true s,
    index σ (cache D N name i+offset r up)=loc (laneAt D N g r (!s)) (Cuts.gap x i r (!s) up)

structure Active (σ τ:State b f) (x:Sheet F P) (name:Nat→Nat) (D N g p j:Nat):Prop where
  guard:Guard σ τ D N
  mem:Loaded τ D N p
  targets:Targets τ x name D N g j

theorem afterRegs (a:Active σ τ x name D₀ N g p j) (v:World σ x name h D₀ N g p)
    (s:∀i,Small b i→Desk.stable i→index υ i=index τ i)
    (dat:υ.data=τ.data) (out:υ.out=τ.out) (bids:ReadyClock sc u x):
    Active σ υ x name D₀ N g p j:=by
  have l:=v.ready.low
  have guard:Guard τ υ D₀ N:=⟨fun i sm k=>s i sm k.1,dat,out⟩
  refine ⟨a.guard.trans guard,⟨a.mem.low,?_,?_,?_⟩,?_⟩
  · intro i hi;exact (s _ (v.room.down (by omega)) (by unfold Desk.stable;omega)).trans (a.mem.pair _ hi)
  · intro i hi;exact (s _ (v.room.down (by omega)) (by unfold Desk.stable;omega)).trans (a.mem.tags _ hi)
  · intro i hi;exact (s _ (v.room.down (by omega)) (by unfold Desk.stable;omega)).trans (a.mem.mix _ hi)
  intro r y up k i mi
  have:=v.card.bound _ ((direction bids).mp mi).1
  have:offset r up≤4:=by cases r<;>cases up<;>decide
  exact (s _ (v.room.down (by unfold cache;omega)) (by unfold Desk.stable cache;omega)).trans
    (a.targets r y up k i mi)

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

open Gap (cache offset Loaded)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter.Large (receipt)
variable {up:Bool}

theorem distinctOffset {e e' b b':Bool} (d:offset e b=offset e' b'):e=e' ∧ b=b':=by
  cases e<;>cases e'<;>cases b<;>cases b'<;>revert d<;>decide

theorem tiny (v w:Bool):1≤offset v w ∧ offset v w≤4:=by cases v<;>cases w<;>decide

theorem disjoint {s t x₁ x₂:Nat} {r y l u₁ u₂:Bool} (v:t=s)
    (h:cache D₀ N name x₁+offset r u₁=cache D₀ N name x₂+offset l u₂)
    (a:turn r y u₁<t) (d:turn l y u₂=s):False:=by
  have:=tiny r u₁;have:=tiny l u₂
  have eq:offset r u₁=offset l u₂:=by unfold cache at h;omega
  obtain ⟨rfl,rfl⟩:=distinctOffset eq
  omega

theorem turn_eq {r y w lane sideBit up:Bool}
    (u:turn r y w=turn lane sideBit up):r=lane ∧ y=sideBit ∧ w=up:=by
  cases r<;>cases y<;>cases w<;>cases lane<;>cases sideBit<;>cases up<;>revert u<;>decide

theorem afterTest (a:Active σ τ x name D₀ N g p j) (v:World σ x name h D₀ N g p)
    (bids:ReadyClock sc u x) (z:turn lane sideBit up=j)
    (value:∀i∈current x true sideBit,index υ (cache D₀ N name i+offset lane up)=
       loc (laneAt D₀ N g lane (!sideBit)) (Cuts.gap x i lane (!sideBit) up))
    (s:∀i,Small b i→Gap.cold (current x true sideBit) (cache D₀ N name) lane up i→index υ i=index τ i)
    (dat:υ.data=τ.data) (out:υ.out=τ.out):
    Active σ υ x name D₀ N g p (j+1):=by
  have l:=v.ready.low
  have ot:=tiny lane up
  have id (i:Nat) (m:i∈current x true sideBit):name i<N:=
    v.card.bound i ((direction bids).mp m).1
  have guard:Guard τ υ D₀ N:=by
    refine ⟨?_,dat,out⟩
    intro i sm k
    refine s i sm ⟨by unfold secure Desk.stable at k;unfold Gap.safe Gap.out;omega,?_⟩
    intro x₁ mi
    have:=id _ mi
    unfold secure at k;unfold cache;omega
  refine ⟨a.guard.trans guard,⟨a.mem.low,?_,?_,?_⟩,?_⟩
  · intro i hi
    refine Eq.trans (s _ (v.room.down (by omega)) ⟨by unfold Gap.safe Gap.out;omega,?_⟩) (a.mem.pair _ hi)
    intro k m;unfold cache;omega
  · intro i hi
    exact (guard.reg _ (v.room.down (by omega)) ⟨by unfold Desk.stable;omega,by omega,by intros;omega⟩).trans
      (a.mem.tags _ hi)
  · intro i hi
    refine Eq.trans (s _ (v.room.down (by omega)) ⟨by unfold Gap.safe Gap.out;omega,?_⟩) (a.mem.mix _ hi)
    intro k m;unfold cache;omega
  intro r y w k i mi
  obtain ⟨m₁,e₁,_⟩:=(direction bids).mp mi
  have h:=v.card.bound _ m₁
  have b:=tiny r w
  by_cases earlier:turn r y w<j
  · refine Eq.trans (s _ (v.room.down (by unfold cache;omega))
      ⟨by unfold Gap.safe Gap.out cache;omega,?_⟩) (a.targets r y w earlier i mi)
    intro t mt eq
    obtain ⟨m₂,e₂,_⟩:=(direction bids).mp mt
    have a:name i=name t:=by unfold cache at eq;omega
    have a₁:=v.card.inject _ m₁ _ m₂ a
    subst t
    have : y=sideBit:=e₁.symm.trans e₂
    rw [this] at earlier
    exact disjoint rfl eq earlier z
  have u : turn r y w=turn lane sideBit up:=by omega
  obtain ⟨rfl,rfl,rfl⟩:=turn_eq u
  exact value _ mi

def whereAt (r y:Bool):=Desk.slab (rank true y) (rank r (!y))

theorem rates (a:World σ x name h D₀ N g p) (v:Finished τ x name D₀ N g (rank lane sideBit) lane sideBit):
    D₀+53*N≤laneAt D₀ N g lane sideBit ∧ 16<laneAt D₀ N g lane sideBit ∧
    loc (laneAt D₀ N g lane sideBit) (current x lane sideBit).length≤D₀+57*N:=by
  have hi:=v.small;have pos:=a.ready.pos;have k:=a.ready.narrow
  have lo:=a.ready.low
  have z:=(spec lane sideBit).1
  have l:=bounds pos k D₀ (show rank lane sideBit≤4 by omega)
  have b:=bounds pos k D₀ (show rank lane sideBit+1≤4 from z)
  rw [succ] at b
  unfold laneAt loc;omega

def targetBudget (x:Sheet F P) (r w N:Nat):=540*N+514+Gap.fee r w (2*(task x).xs.length)

def shot (pc:Nat) (l y up:Bool):=emit (whereAt l y) pc ++ Gap.code (pc+width (whereAt l y)) l up

theorem shotSpan (pc:Nat) (l y up:Bool):(shot pc l y up).length=width (whereAt l y)+27:=by
  rw [shot,List.length_append,WordAudit.Foreign.Weave.span]
  cases l<;>cases up<;>rfl
#print axioms afterTest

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

open Gap (cache offset Loaded)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter.Large (receipt)
variable {up:Bool}

theorem pass
    (bids:ReadyClock sc u x)
    (stage:Partial γ σ x A.name h D₀ N (grand u) p 4)
    (a:Active σ τ x A.name D₀ N (grand u) p j)
    (z:turn lane sideBit up=j)
    (L:At pc (shot pc lane sideBit up) prog)
    (sm:Small b (pc+width (whereAt lane sideBit)+27))
    (book:Quoted sc u x A H₀ mapping m r w K p N V M L₀ R₀)
    (live:Virtual.StateOf H V M m r w K L₀ R₀ (rows p N))
    (key:WordRAM.Native.Low32.Salary.Roster.Journal.Meter.Large.receipt sc u x σ mapping (rows p N) (vector V L₀ R₀) (prices M L₀ R₀))
    (here:τ.pc.val=pc) (low:Arena.Low τ n) (lit:Address.static (erase prog)≤n)
    (cap:Small b (n+targetBudget x r w N)):
    ∃δ Y j₁,Run C I prog ⟨τ,H⟩ (.step ⟨δ,Y⟩) j₁ ∧ j₁≤targetBudget x r w N ∧
      δ.pc.val=pc+width (whereAt lane sideBit)+27 ∧
      Active σ δ x A.name D₀ N (grand u) p (j+1) ∧ Scratch.Clean H Y:=by
  have v:=stage.world
  have lo:=v.ready.low;have hi:=v.ready.high;have pos:=v.ready.pos;have nr:=v.ready.narrow
  have src:=(spec true sideBit).1;have dst:=(spec lane (!sideBit)).1
  obtain ⟨q,d,b1,b2,b3,b4,b5,keep⟩:=Desk.filled (a.guard.tagged v)
    (a.guard.num v).1 nr _ _ src dst lo
  unfold shot at L
  obtain ⟨left,right⟩:=L.split (WordAudit.Foreign.Weave.span ..)
  have left':=left.lines (WordAudit.Foreign.Weave.span ..) (sm.down (Nat.le_add_right ..))
  have len:(Gap.code (pc+width (whereAt lane sideBit)) lane up).length=27:=by
    cases lane<;>cases up<;>rfl
  have right':=right.lines len sm
  have peakAt:=v.room.down (Nat.le_trans (Desk.slab_peak (rank true sideBit) (rank lane (!sideBit))) (by omega))
  obtain ⟨υ,j₀,r₀,e₀,k₀,o,dat,out⟩:=WordAudit.Foreign.Weave.realize (C:=C) (I:=I) (H:=H)
    d left' peakAt here (fun i=>low (idx b i)) (cap.down (by unfold targetBudget;omega))
  have a₁:=afterRegs (υ:=υ) a v (fun i si t=>(o i si).trans (keep i t)) dat out bids
  have key' :=a₁.guard.cap v.room lo key
  have b4' :=(a.guard.finished v.ready v.room (stage.completed true sideBit)).recorded
  have b5' :=(a.guard.finished v.ready v.room (stage.completed lane (!sideBit))).recorded
  rw [b4'] at b4;rw [b5'] at b5
  have t:=a₁.guard.finished v.ready v.room (stage.completed true sideBit)
  have y:=a₁.guard.finished v.ready v.room (stage.completed lane (!sideBit))
  obtain ⟨J₁,send,_⟩:=t.actual
  obtain ⟨J₂,recv,_⟩:=y.actual
  obtain ⟨_,sMin,sMax⟩:=rates v t
  obtain ⟨_,rMin,rMax⟩:=rates v y
  obtain ⟨Y,δ,j₁,w1,pay,atP,cells,rest,cl,_,data,output⟩:=
    Gap.quotedPass (C:=C) (I:=I) (sideBit:=sideBit) (lane:=lane) (up:=up)
      (base:=laneAt D₀ N (grand u) true sideBit) (line:=laneAt D₀ N (grand u) lane (!sideBit))
      right' k₀ bids book live key' a₁.mem v.card.bound v.card.inject (a₁.guard.num v).2.1
      ((o _ (v.room.down (by omega))).trans b3) ((o _ (v.room.down (by omega))).trans b1)
      ((o _ (v.room.down (by omega))).trans b4) ((o _ (v.room.down (by omega))).trans b2)
      ((o _ (v.room.down (by omega))).trans b5) sMin rMin sMax rMax send recv
      (Arena.bound low lit r₀) (Nat.le_trans lit (Nat.le_add_right ..))
      (v.room.down (by omega)) (cap.down (by unfold targetBudget;omega))
  exact ⟨δ,Y,_,r₀.append w1,by unfold targetBudget;omega,atP,
       afterTest a₁ v bids z cells rest data output,cl⟩
#print axioms pass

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

open Gap (cache offset Loaded)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter.Large (receipt)
variable {up:Bool}

open WordAudit.Foreign.Weave (realize peak)

def warming (pc:Nat):=emit (Desk.probe 81) pc ++ emit (Gap.Switch.script true) (pc+width (Desk.probe 81))

def initial (N:Nat):=668*N+345+(12*N+1)

theorem warm
    (v:World σ x name h D₀ N g p)
    (slots:∀i<N,index σ (D₀+57*N+2*i+1)=p+i)
    (L:At pc (warming pc) prog) (here:σ.pc.val=pc)
    (low:Arena.Low σ n) (lit:Address.static (erase prog)≤n)
    (sm:Small b (pc+(warming pc).length)) (cap:Small b (n+initial N)):
    ∃τ j,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) j ∧ j≤initial N ∧
      τ.pc.val=pc+(warming pc).length ∧ Active σ τ x name D₀ N g p 0:=by
  have lo:=v.ready.low
  obtain ⟨q,paint,r1,r2,r3,r4,keep⟩:=Desk.formed _ v.tagged v.ready.num 81 (by decide)
  have eq:pc+(warming pc).length=pc+width (Desk.probe 81)+width (Gap.Switch.script true):=by
    rw [warming,List.length_append,WordAudit.Foreign.Weave.span,WordAudit.Foreign.Weave.span,Nat.add_assoc]
  rw [eq] at sm
  unfold warming at L
  obtain ⟨a,b₁⟩:=L.split (WordAudit.Foreign.Weave.span ..)
  obtain ⟨τ,j,ev,fee,q1,e,data,out⟩:=realize (C:=C) (I:=I) (H:=H) paint
    (a.lines (WordAudit.Foreign.Weave.span ..) (sm.down (Nat.le_add_right ..)))
    (v.room.down (Nat.le_trans (show peak (Desk.probe 81)≤34 by decide) (by omega)))
    here (fun i=>low (idx b i)) (cap.down (by unfold initial;omega))
  have same (i:Nat) (si:Small b i) (z:Desk.stable i):index τ i=index σ i:=(e i si).trans (keep i z)
  have tags (i:Nat) (hi:i<N):index τ (D₀+57*N+2*i+1)=p+i:=
    (same _ (v.room.down (by omega)) (by unfold Desk.stable;omega)).trans (slots _ hi)
  have x3:q 24=D₀+96*N:=by omega
  have follow:=Arena.bound low lit ev
  obtain ⟨υ,k,e₂,f₂,pos,moved,mem⟩:=Gap.Switch.load (C:=C) (I:=I) (H:=H)
    (b₁.lines (WordAudit.Foreign.Weave.span ..) sm) q1 (by omega : 31<D₀+57*N) (v.room.down (by omega))
    ((e _ (v.room.down (by omega))).trans r1) ((e _ (v.room.down (by omega))).trans r2)
    ((e _ (v.room.down (by omega))).trans x3) ((e _ (v.room.down (by omega))).trans r4)
    tags (fun i=>follow (idx b i)) (cap.down (by unfold initial;omega))
  refine ⟨υ,_,ev.append e₂,by unfold initial;omega,by rw [eq];exact pos,
    ⟨⟨?_,moved.1.trans data,moved.2.1.trans out⟩,mem,?_⟩⟩
  · intro i si hi
    have h:=hi.1
    rw [moved.2.2 i si (by unfold Gap.Switch.kept;unfold Desk.stable at h;omega) hi.2.2
      (by have:=hi.2.1;intros;omega),same i si h]
  intro r s u₀ l;omega

def turnL (i:Nat):=decide (i<4)
def turnS (i:Nat):=decide (i%4<2)
def turnU (i:Nat):=decide (i%2=1)
theorem turnId (k:Nat) (m:k<8):turn (turnL k) (turnS k) (turnU k)=k:=by
  have : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7:=by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>decide

def burst (pc:Nat):Nat→List Code
  | 0=>warming pc
  | j+1=>burst pc j ++ shot (pc+(burst pc j).length) (turnL j) (turnS j) (turnU j)

def meter (x:Sheet F P) (r w N j:Nat):=initial N+j*targetBudget x r w N

theorem burstRun
    (bids:ReadyClock sc u x)
    (stage:Partial γ σ x A.name h D₀ N (grand u) p 4)
    (slots:∀i<N,index σ (D₀+57*N+2*i+1)=p+i)
    (book:Quoted sc u x A H₀ mapping m r w K p N V M L₀ R₀)
    (live:Virtual.StateOf H V M m r w K L₀ R₀ (rows p N))
    (key:WordRAM.Native.Low32.Salary.Roster.Journal.Meter.Large.receipt sc u x σ mapping (rows p N) (vector V L₀ R₀) (prices M L₀ R₀))
    (L:At pc (burst pc j) prog)
    (here:σ.pc.val=pc) (low:Arena.Low σ n) (lit:Address.static (erase prog)≤n)
    (lim:j≤8) (sm:Small b (pc+(burst pc j).length))
    (cap:Small b (n+meter x r w N j)):
    ∃τ Y k,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) k ∧ k≤meter x r w N j ∧
      τ.pc.val=pc+(burst pc j).length ∧ Active σ τ x A.name D₀ N (grand u) p j ∧
      Scratch.Clean H Y:=by
  induction j with
  | zero=>
    simp only [meter,Nat.zero_mul,Nat.add_zero] at cap ⊢
    obtain ⟨τ,j,e,q,pos,t⟩:=warm (C:=C) (I:=I) (H:=H) stage.world slots L here low lit sm cap
    exact ⟨τ,H,j,e,q,pos,t,Scratch.Clean.same _⟩
  | succ j ih=>
    have nxt:meter x r w N (j+1)=meter x r w N j+targetBudget x r w N:=by
      rw [meter,meter,Nat.succ_mul,Nat.add_assoc]
    rw [nxt] at cap
    rw [burst] at L
    rw [burst,List.length_append,←Nat.add_assoc,shotSpan,←Nat.add_assoc] at sm
    obtain ⟨l,y⟩:=L.split (n:=(burst pc j).length) rfl
    obtain ⟨τ,Y,k,e,q,pos,t,cl⟩:=ih l (by omega) (sm.down (by omega)) (cap.down (by omega))
    have:=stage.world.ready.low
    obtain ⟨υ,W,d,z,paid,post,ready,clean⟩:=pass (C:=C) (I:=I) bids stage t (turnId _ lim) y sm book
      (cl.stateOf live (stage.world.room.down (by omega))) key pos (Arena.bound low lit e)
      (Nat.le_trans lit (Nat.le_add_right ..)) (cap.down (by omega))
    exact ⟨υ,W,_,e.append z,by rw [nxt];omega,
      by rw [burst,List.length_append,←Nat.add_assoc,shotSpan,←Nat.add_assoc];exact post,
      ready,cl.trans clean⟩
#print axioms burstRun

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

open Gap (cache offset Loaded)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter.Large (receipt)
variable {up:Bool}

def Fetch (τ:State b f) (x:Sheet F P) (name:Nat→Nat) (D N:Nat):Prop:=
    ∀k i,(task x).xs[k]?=some i → index τ (D+101*N+k)=cache D N name i

theorem readNames (a:Active σ τ x name D₀ N g p j) (v:World σ x name h D₀ N g p)
    (k i:Nat) (z:(task x).xs[k]?=some i):
    index τ (D₀+15*N+k)=address D₀ N (name i) ∧
    index τ (address D₀ N (name i)+2)=D₀+57*N+2*name i ∧
    Gap.Rank.loadAt (index τ) (D₀+15*N+k)=cache D₀ N name i:=by
  have hi:=(List.getElem?_eq_some_iff.mp z).choose
  have sl:=v.card.size;have lo:=v.ready.low
  have m:=List.mem_of_getElem? z
  have h₁:=v.card.bound i m
  have same (i:Nat) (small:D₀+11*N≤i) (large:i<D₀+16*N):index τ i=index σ i:=
    a.guard.reg i (v.room.down (by omega)) ⟨by unfold Desk.stable;omega,by omega,by intros;omega⟩
  have x1:=(same (D₀+15*N+k) (by omega) (by omega)).trans (v.card.addr k i z)
  have x2:=(same (address D₀ N (name i)+2) (by unfold address;omega) (by unfold address;omega)).trans
    (v.card.slot i m).2.1
  exact ⟨x1,x2,by rw [Gap.Rank.loadAt,x1,x2,a.mem.pair _ h₁];rfl⟩

theorem tableOK (a:Active σ τ x name D₀ N g p j) (v:World σ x name h D₀ N g p):
    Gap.Rank.entries (index τ) (D₀+15*N) (D₀+101*N) (task x).xs.length:=by
  intro k mk
  have lo:=v.ready.low;have top:=v.card.size
  have z:=(List.getElem?_eq_getElem mk)
  obtain ⟨left,next,_⟩:=readNames a v k _ z
  have :=v.card.bound _ (List.mem_of_getElem? z)
  rw [left,next];unfold address;omega

structure Paid (σ τ:State b f) (x:Sheet F P) (name:Nat→Nat) (D N g p:Nat):Prop where
  guard:Guard σ τ D N
  fetch:Fetch τ x name D N
  full:∀i∈(task x).xs,index τ (cache D N name i)=p+N+name i
  ticks:Targets τ x name D N g 8

theorem setRank (a:Active σ τ x name D₀ N g p 8) (v:World σ x name h D₀ N g p)
    (bids:ReadyClock sc u x)
    (vals:∀i<(task x).xs.length,index υ (D₀+101*N+i)=Gap.Rank.loadAt (index τ) (D₀+15*N+i))
    (eq:∀i,Small b i→Gap.Rank.clearReg i→(i<D₀+101*N ∨ D₀+101*N+(task x).xs.length≤i)→
      index υ i=index τ i) (data:υ.data=τ.data) (out:υ.out=τ.out):
    Paid σ υ x name D₀ N g p:=by
  have top:=v.card.size;have lo:=v.ready.low
  have guard:Guard τ υ D₀ N:=by
    refine ⟨?_,data,out⟩
    intro i si z;unfold secure Desk.stable at z
    exact eq _ si (by unfold Gap.Rank.clearReg;omega) (by omega)
  have same (i:Nat) (mi:i∈(task x).xs) (k:Nat) (hk:k≤4):
      index υ (cache D₀ N name i+k)=index τ (cache D₀ N name i+k):=by
    have:=v.card.bound _ mi
    unfold cache
    exact eq _ (v.room.down (by omega)) (by unfold Gap.Rank.clearReg;omega) (by omega)
  refine ⟨a.guard.trans guard,?_,fun i mi=>(same i mi 0 (by decide)).trans (a.mem.mix _ (v.card.bound i mi)),?_⟩
  · intro k i z
    exact (vals k (List.getElem?_eq_some_iff.mp z).choose).trans (readNames a v k i z).2.2
  intro r y up l i mi
  exact (same i ((direction bids).mp mi).1 _ (tiny r up).2).trans (a.targets r y up l i mi)

theorem Paid.kept (a:Paid σ τ x name D₀ N g p) (v:World σ x name h D₀ N g p)
    (bids:ReadyClock sc u x)
    (eq:∀i,Small b i→Desk.stable i→(∀k<N,i≠D₀+57*N+2*k)→index υ i=index τ i)
    (data:υ.data=τ.data) (out:υ.out=τ.out):Paid σ υ x name D₀ N g p:=by
  have lo:=v.ready.low;have size:=v.card.size
  have guard:Guard τ υ D₀ N:=⟨fun i si z=>eq i si z.1 z.2.2,data,out⟩
  have same (i:Nat) (mi:i∈(task x).xs) (k:Nat) (hk:k≤4):
      index υ (cache D₀ N name i+k)=index τ (cache D₀ N name i+k):=by
    have:=v.card.bound _ mi
    unfold cache
    exact eq _ (v.room.down (by omega)) (by unfold Desk.stable;omega) (by intros;omega)
  refine ⟨a.guard.trans guard,?_,fun i mi=>(same i mi 0 (by decide)).trans (a.full i mi),?_⟩
  · intro k i z
    have:=(List.getElem?_eq_some_iff.mp z).choose
    exact (eq _ (v.room.down (by omega)) (by unfold Desk.stable;omega) (by intros;omega)).trans (a.fetch k i z)
  intro r y up l i mi
  exact (same i ((direction bids).mp mi).1 _ (tiny r up).2).trans (a.ticks r y up l i mi)

open Repair.Reseat.SeedStage.Full.Preorder (Grid)

theorem Paid.grid (a:Paid σ τ x name D₀ N g p)
    (bids:ReadyClock sc u x) (stage:Partial γ σ x name h D₀ N g p 4)
    (slots:∀i<N,index τ (D₀+57*N+2*i)=D₀+11*N+3*i):
    Grid τ x name D₀ N p:=by
  have v:=stage.world
  have lo:=v.ready.low
  refine ⟨by omega,v.room.down (by omega),a.guard.restored v slots,a.fetch,a.full,?_⟩
  intro i mi l
  have t:=a.guard.finished v.ready v.room (stage.completed l (!(task x).g.pos i))
  obtain ⟨first,_,rear⟩:=rates v t
  obtain ⟨J,arr,jump⟩:=t.actual
  refine ⟨_,J,⟨first,rear,arr,jump⟩,?_⟩
  intro plus up
  have z:turn l ((task x).g.pos i) up<8:=by
    have:= (spec l ((task x).g.pos i)).1;unfold turn;split<;>omega
  exact a.ticks _ _ _ z _ ((direction bids).mpr ⟨mi,rfl,plus⟩)
#print axioms Paid.grid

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

open Gap (cache offset Loaded)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter.Large (receipt)
variable {up:Bool}

open WordAudit.Foreign.Weave (realize peak)
open Repair.Reseat.SeedStage.Full.Preorder (Grid)
def naming (pc:Nat):=emit Desk.address pc ++ emit Gap.Rank.script (pc+width Desk.address)
def finalizing (pc h:Nat):=emit (Desk.unload h) pc ++ emit (Gap.Switch.script false) (pc+width (Desk.unload h))

def rankFee (N:Nat):=344*N+176+(9*N+1)
def finishFee (N:Nat):=392*N+204+(12*N+1)

theorem nameRank
    (a:Active σ τ x name D₀ N g p 8) (v:World σ x name h D₀ N g p)
    (bids:ReadyClock sc u x)
    (L:At pc (naming pc) prog) (here:τ.pc.val=pc)
    (low:Arena.Low τ n) (lit:Address.static (erase prog)≤n)
    (sm:Small b (pc+(naming pc).length)) (cap:Small b (n+rankFee N)):
    ∃υ j,Run C I prog ⟨τ,H⟩ (.step ⟨υ,H⟩) j ∧ j≤rankFee N ∧
      υ.pc.val=pc+(naming pc).length ∧ Paid σ υ x name D₀ N g p:=by
  have lo:=v.ready.low;have hi:=v.card.size
  obtain ⟨q,paint,r1,r2,r3,keep⟩:=Desk.rankRegs _ (a.guard.tagged v) (a.guard.num v).1
  have eq:pc+(naming pc).length=pc+width Desk.address+width Gap.Rank.script:=by
    rw [naming,List.length_append,WordAudit.Foreign.Weave.span,WordAudit.Foreign.Weave.span,Nat.add_assoc]
  rw [eq] at sm
  unfold naming at L
  obtain ⟨a₀,b₁⟩:=L.split (WordAudit.Foreign.Weave.span ..)
  obtain ⟨υ,j,ev,fee,q1,e,data,out⟩:=realize (C:=C) (I:=I) (H:=H) paint
    (a₀.lines (WordAudit.Foreign.Weave.span ..) (sm.down (Nat.le_add_right ..)))
    (v.room.down (Nat.le_trans (show peak Desk.address≤34 by decide) (by omega)))
    here (fun i=>low (idx b i)) (cap.down (by unfold rankFee;omega))
  have same (i:Nat) (si:Small b i) (z:Desk.stable i):index υ i=index τ i:=(e i si).trans (keep i z)
  have a₁:=afterRegs a v same data out bids
  have follow:=Arena.bound low lit ev
  obtain ⟨δ,k,e₂,pay,pos,vals,rest,dat,out'⟩:=Gap.Rank.issue (C:=C) (I:=I) (H:=H)
    (p:=D₀+15*N) (q:=D₀+101*N) (k:=(task x).xs.length)
    (b₁.lines (WordAudit.Foreign.Weave.span ..) sm) q1 (by omega)
    ((e _ (v.room.down (by omega))).trans r1) ((e _ (v.room.down (by omega))).trans r3)
    ((e _ (v.room.down (by omega))).trans r2) (tableOK a₁ v)
    (fun i=>follow (idx b i)) (cap.down (by unfold rankFee;omega)) (v.room.down (by omega))
  exact ⟨δ,_,ev.append e₂,by unfold rankFee;omega,by rw [eq];exact pos,
    setRank a₁ v bids vals rest dat out'⟩

theorem endRank
    (a:Paid σ τ x name D₀ N g p) (stage:Partial γ σ x name h D₀ N g p 4)
    (bids:ReadyClock sc u x)
    (L:At pc (finalizing pc h) prog) (here:τ.pc.val=pc)
    (low:Arena.Low τ n) (lit:Address.static (erase prog)≤n)
    (sm:Small b (pc+(finalizing pc h).length)) (cap:Small b (n+finishFee N)):
    ∃υ j,Run C I prog ⟨τ,H⟩ (.step ⟨υ,H⟩) j ∧ j≤finishFee N ∧
      υ.pc.val=pc+(finalizing pc h).length ∧ Grid υ x name D₀ N p ∧ Guard σ υ D₀ N:=by
  have v:=stage.world
  have lo:=v.ready.low;have high:=v.ready.high;have p₁:=v.ready.origin
  have ps:=v.ready.pos;have m:=v.ready.narrow
  obtain ⟨q,paint,r1,r2,r3,keep⟩:=Desk.endRegs _ (a.guard.tagged v) (a.guard.num v).1 h high (a.guard.num v).2.2
  have eq:pc+(finalizing pc h).length=pc+width (Desk.unload h)+width (Gap.Switch.script false):=by
    rw [finalizing,List.length_append,WordAudit.Foreign.Weave.span,WordAudit.Foreign.Weave.span,Nat.add_assoc]
  rw [eq] at sm
  unfold finalizing at L
  obtain ⟨a₀,b₁⟩:=L.split (WordAudit.Foreign.Weave.span ..)
  obtain ⟨υ,j,ev,fee,q1,e,data,out⟩:=realize (C:=C) (I:=I) (H:=H) paint
    (a₀.lines (WordAudit.Foreign.Weave.span ..) (sm.down (Nat.le_add_right ..)))
    (v.room.down (Nat.le_trans (Desk.unload_peak h high) (by omega)))
    here (fun i=>low (idx b i)) (cap.down (by unfold finishFee;omega))
  have a₁:=a.kept (υ:=υ) v bids (fun i si z _=>(e i si).trans (keep i z)) data out
  have follow:=Arena.bound low lit ev
  obtain ⟨δ,k,e₂,pay,pos,c,post⟩:=Gap.Switch.unload (C:=C) (I:=I) (H:=H) (D:=D₀) (N:=N)
    (b₁.lines (WordAudit.Foreign.Weave.span ..) sm) q1 (by omega) (v.room.down (by omega))
    ((e _ (v.room.down (by omega))).trans r1) ((e _ (v.room.down (by omega))).trans r2)
    ((e _ (v.room.down (by omega))).trans r3) (fun i=>follow (idx b i)) (cap.down (by unfold finishFee;omega))
  have a₂:=a₁.kept (υ:=δ) v bids (fun i si z u=>c.2.2 i si
    (by unfold Desk.stable at z;unfold Gap.Switch.kept;omega) u (by intro h;contradiction)) c.1 c.2.1
  exact ⟨δ,_,ev.append e₂,by unfold finishFee;omega,by rw [eq];exact pos,a₂.grid bids stage post,a₂.guard⟩

#print axioms nameRank
#print axioms endRank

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

open Gap (cache offset Loaded)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter.Large (receipt)
variable {up:Bool}

open Repair.Reseat.SeedStage.Full.Preorder (Grid)

def postClock (pc h:Nat):=naming pc ++ finalizing (pc+(naming pc).length) h
def sheet (pc h:Nat):=burst pc 8 ++ postClock (pc+(burst pc 8).length) h
def tax (x:Sheet F P) (r w N:Nat):=meter x r w N 8+rankFee N+finishFee N

theorem grid
    (stage:Partial γ σ x A.name h D₀ N (grand u) p 4)
    (bids:ReadyClock sc u x)
    (book:Quoted sc u x A H₀ mapping m r w K p N V M L₀ R₀)
    (live:Virtual.StateOf H V M m r w K L₀ R₀ (rows p N))
    (key:WordRAM.Native.Low32.Salary.Roster.Journal.Meter.Large.receipt sc u x σ mapping (rows p N) (vector V L₀ R₀) (prices M L₀ R₀))
    (slots:∀i<N,index σ (D₀+57*N+2*i+1)=p+i)
    (L:At pc (sheet pc h) prog)
    (here:σ.pc.val=pc) (low:Arena.Low σ n) (lit:Address.static (erase prog)≤n)
    (sm:Small b (pc+(sheet pc h).length))
    (cap:Small b (n+tax x r w N)):
    ∃τ Y q,Run C I prog ⟨σ,H⟩ (.step ⟨τ,Y⟩) q ∧ q≤tax x r w N ∧
      τ.pc.val=pc+(sheet pc h).length ∧ Grid τ x A.name D₀ N p ∧ Guard σ τ D₀ N ∧
      Scratch.Washed H Y:=by
  unfold sheet postClock at L sm
  rw [List.length_append,List.length_append,←Nat.add_assoc,←Nat.add_assoc] at sm
  obtain ⟨a,y⟩:=L.split (n:=(burst pc 8).length) rfl
  obtain ⟨b₁,c⟩:=y.split (n:=(naming (pc+(burst pc 8).length)).length) rfl
  obtain ⟨τ,Y,j,b₀,q₁,pos,hot,cl⟩:=burstRun (C:=C) (I:=I) bids stage slots book live key a
    here low lit (by decide) (sm.down (by omega)) (cap.down (by unfold tax;omega))
  have l₁:=Arena.bound low lit b₀
  have b₂:=Nat.le_trans lit (Nat.le_add_right _ j)
  obtain ⟨υ,k,e₂,q₂,pos₂,paid⟩:=nameRank (C:=C) (I:=I) (H:=Y) hot stage.world bids b₁
    pos l₁ b₂ (sm.down (by omega)) (cap.down (by unfold tax;omega))
  obtain ⟨δ,t,e₃,q₃,pos₃,ok,keep⟩:=endRank (C:=C) (I:=I) (H:=Y) paid stage bids c
    pos₂ (Arena.bound l₁ b₂ e₂) (Nat.le_trans b₂ (Nat.le_add_right ..))
    sm (cap.down (by unfold tax;omega))
  exact ⟨δ,Y,_,(b₀.append e₂).append e₃,by unfold tax;omega,
    by rw [sheet,postClock,List.length_append,List.length_append,←Nat.add_assoc,←Nat.add_assoc];exact pos₃,
    ok,keep,Scratch.Washed.of_clean cl⟩
#print axioms grid

end Carousel
end Clock.Agenda
end WordAudit
