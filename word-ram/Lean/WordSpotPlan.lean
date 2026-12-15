import WordClockWire
import WordSpotPull
namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
open Cycle (loc)
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200
variable {s t:Slots} {p d a b n m D N base off low high z i j k:Nat}
  {xs:List Nat} {ptr label:Nat→Nat}

structure Plan where
  dst:Nat
  src:Nat
  mult:Nat
  extra:Nat
  deriving DecidableEq

def emitOne (u:Plan):=Selector.load u.dst u.src u.mult ⋈ₛ Selector.many u.dst u.extra
def script:List Plan→Plot
 | []=>copy 19 19
 | u::us=>emitOne u ⋈ₛ script us

def evaluate (s:Slots) (u:Plan):=write s u.dst (s u.src+u.mult*s 19+u.extra)
def values (s:Slots):List Plan→Slots
 | []=>s
 | u::us=>values (evaluate s u) us
def valid (u:Plan):Bool:=decide (u.dst≠19 ∧ u.dst≠22 ∧ u.src≠22)
def charge (n:Nat):List Plan→Nat
 | []=>1
 | u::us=>(u.mult+4)*n+3+(u.extra+1)+charge n us
theorem writeOne (u:Plan) (ok:valid u):
    ∃t,Paint (emitOne u) s t ((u.mult+4)*s 19+3+(u.extra+1)) ∧
    ∀i,i≠22→t i=evaluate s u i:=by
  obtain ⟨a,b,_⟩:=of_decide_eq_true ok
  obtain ⟨v,x,y,k⟩:=Selector.plus s u.dst u.src u.mult b a
  obtain ⟨t,z,g,r⟩:=Selector.repeats v u.dst u.extra
  refine ⟨t,x.join z,?_⟩
  intro i ne
  by_cases h:i=u.dst
  · rw [h,g,y];simp [evaluate,write]
  rw [r _ h,k _ h ne];simp [evaluate,write,h]

theorem writeMany (us:List Plan) (ok:us.all valid):
    ∃t,Paint (script us) s t (charge (s 19) us) ∧ ∀i,i≠22→t i=values s us i:=by
  induction us generalizing s with
  | nil=>
    let v:=write s 19 (s 19)
    have e:Paint (copy 19 19) s v 1:=.act _ _
    exact ⟨v,e,by intros;simp [values,v,write];grind⟩
  | cons u us ih=>
    obtain ⟨a,m⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨v,e,f⟩:=writeOne (s:=s) u a
    obtain ⟨t,g,r⟩:=ih (s:=v) m
    have eq:v 19=s 19:=by
      have z:=of_decide_eq_true (show decide (u.dst≠19 ∧ u.dst≠22 ∧ u.src≠22)=true from a)
      rw [f _ (by decide)];simp [evaluate,write,Ne.symm z.1]
    rw [eq] at g
    refine ⟨t,e.join g,?_⟩
    intro i ne
    rw [r _ ne,values]
    generalize evaluate s u=w at *
    clear ih e eq g r ok
    induction us generalizing v w with
    | nil=>exact f _ ne
    | cons z zs ih=>
      obtain ⟨k,l⟩:=Bool.and_eq_true_iff.mp m
      simp only [values]
      apply ih l
      intro j h
      have z₁:=of_decide_eq_true (show decide (z.dst≠19 ∧ z.dst≠22 ∧ z.src≠22)=true from k)
      simp [evaluate,write,f _ h,f _ z₁.2.2,f _ (by decide:19≠22)]


theorem unchanged (us:List Plan) (s:Slots) (j:Nat) (absent:j∉us.map Plan.dst):
    values s us j=s j:=by
  induction us generalizing s with
  | nil=>rfl
  | cons u us ih=>
    simp only [List.map_cons,List.mem_cons,not_or] at absent
    rw [values,ih _ absent.2]
    simp [evaluate,write,absent.1]

def opening:List Plan:=[
  ⟨6,18,0,2⟩,⟨8,34,0,0⟩,⟨9,33,0,0⟩,⟨11,17,55,0⟩,⟨13,17,0,1⟩,⟨14,17,2,1⟩,⟨15,26,0,0⟩]
def changeover:List Plan:=[
  ⟨37,11,0,0⟩,⟨6,18,0,2⟩,⟨8,34,0,0⟩,⟨11,17,57,0⟩]
def ending:List Plan:=[
  ⟨38,11,0,0⟩,⟨40,17,33,0⟩,⟨41,17,51,0⟩,⟨42,17,55,0⟩,⟨43,17,57,0⟩,
  ⟨44,17,25,0⟩,⟨45,17,29,0⟩,⟨21,17,2,0⟩,⟨17,32,0,0⟩]

structure Mounted (s:Slots) (D N p k:Nat):Prop where
  desc:s 17=D+57*N
  line:s 18=D+53*N
  num:s 19=N
  target:s 26=p+N
  header:s 32=D+11*N
  stop:s 33=D+80*N+k
  start:s 34=D+80*N

theorem start (e:Mounted s D N p k):
    ∃t,Paint (script opening) s t (90*N+40) ∧ Mounted t D N p k ∧
    t 6=D+53*N+2 ∧ t 8=D+80*N ∧ t 9=D+80*N+k ∧ t 11=D+112*N ∧
    t 13=D+57*N+1 ∧ t 14=D+57*N+1+2*N ∧ t 15=p+N ∧
    ∀j,j<6 ∨ 26<j→t j=s j:=by
  obtain ⟨t,g,v⟩:=writeMany (s:=s) opening (by decide)
  rw [e.num] at g
  have keep (j) (h:j=17∨j=18∨j=19∨26≤j∨j<6):t j=s j:=
    (v _ (by omega)).trans (unchanged _ _ _ (by simp [opening];omega))
  have frame:Mounted t D N p k:=by
    constructor <;>rw [keep _ (by decide)] <;> exact (by cases e;assumption)
  refine ⟨t,g.le (by simp only [opening,charge];omega),frame,?_,?_,?_,?_,?_,?_,?_,
    fun j h=>keep j (by omega)⟩
  all_goals rw [v _ (by decide)]
  · change s 18+0*s 19+2=_;rw [e.line];omega
  · change s 34+0*s 19+0=_;rw [e.start];omega
  · change s 33+0*s 19+0=_;rw [e.stop];omega
  · change s 17+55*s 19+0=_;rw [e.desc,e.num];omega
  · change s 17+0*s 19+1=_;rw [e.desc];omega
  · change s 17+2*s 19+1=_;rw [e.desc,e.num];omega
  · change s 26+0*s 19+0=_;rw [e.target];omega


theorem changePass (e:Mounted s D N p k) (half:s 11=D+112*N+2*k):
    ∃t,Paint (script changeover) s t (80*N+30) ∧ Mounted t D N p k ∧
    t 6=D+53*N+2 ∧ t 8=D+80*N ∧ t 11=D+114*N ∧
    t 37=D+112*N+2*k ∧ ∀j,j≠6→j≠8→j≠11→j≠22→j≠37→t j=s j:=by
  obtain ⟨t,g,v⟩:=writeMany (s:=s) changeover (by decide)
  rw [e.num] at g
  have keep (j) (a:j≠6) (b:j≠8) (c:j≠11) (d:j≠22) (f:j≠37):t j=s j:=
    (v _ d).trans (unchanged _ _ _ (by simp [changeover];omega))
  have frame:Mounted t D N p k:=by
    constructor <;>rw [keep _ (by decide) (by decide) (by decide) (by decide) (by decide)] <;>
      exact (by cases e;assumption)
  refine ⟨t,g.le (by simp only [changeover,charge];omega),frame,?_,?_,?_,?_,keep⟩
  all_goals rw [v _ (by decide)]
  · change s 18+0*s 19+2=_;rw [e.line];omega
  · change s 34+0*s 19+0=_;rw [e.start];omega
  · change s 17+57*s 19+0=_;rw [e.desc,e.num];omega
  · change s 11+0*s 19+0=_;rw [half];omega

structure Layout (s:Slots) (D N k:Nat):Prop where
  header:s 17=D+11*N
  num:s 19=N
  backup:s 21=D+59*N
  halfEnd:s 37=D+112*N+2*k
  fullEnd:s 38=D+114*N+2*k
  tree:s 40=D+90*N
  root:s 41=D+108*N
  half:s 42=D+112*N
  full:s 43=D+114*N
  left:s 44=D+82*N
  right:s 45=D+86*N

theorem closePass (e:Mounted s D N p k)
    (half:s 37=D+112*N+2*k) (full:s 11=D+114*N+2*k):
    ∃t,Paint (script ending) s t (300*N+40) ∧ Layout t D N k ∧
    ∀j,j<6 ∨ 26<j ∧ j≤36 ∨ 45<j→t j=s j:=by
  obtain ⟨t,g,v⟩:=writeMany (s:=s) ending (by decide)
  rw [e.num] at g
  have keep (j) (h:j<6 ∨ 26<j ∧ j≤36 ∨ 45<j ∨ j=19 ∨ j=37):t j=s j:=
    (v _ (by omega)).trans (unchanged _ _ _ (by simp [ending];omega))
  refine ⟨t,g.le (by simp only [ending,charge];omega),
    ⟨?_,(keep _ (by decide)).trans e.num,?_,(keep _ (by decide)).trans half,
      ?_,?_,?_,?_,?_,?_,?_⟩,fun j h=>keep j (by omega)⟩
  all_goals rw [v _ (by decide)]
  · change s 32+0*s 19+0=_;rw [e.header];omega
  · change s 17+2*s 19+0=_;rw [e.desc,e.num];omega
  · change s 11+0*s 19+0=_;rw [full];omega
  · change s 17+33*s 19+0=_;rw [e.desc,e.num];omega
  · change s 17+51*s 19+0=_;rw [e.desc,e.num];omega
  · change s 17+55*s 19+0=_;rw [e.desc,e.num];omega
  · change s 17+57*s 19+0=_;rw [e.desc,e.num];omega
  · change s 17+25*s 19+0=_;rw [e.desc,e.num];omega
  · change s 17+29*s 19+0=_;rw [e.desc,e.num];omega

#print axioms start
#print axioms changePass
#print axioms closePass
end WordAudit.Clock.Agenda.Send
