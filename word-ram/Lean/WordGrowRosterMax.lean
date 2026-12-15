import WordGrowRosterAt
/-! The next block label can have quadratic magnitude. Scan the live old
headers once, updating the maximum by comparison, copy and one increment. -/
namespace WordAudit.Foreign.Weave.Roster.Score
open ForestLine.Executable
set_option maxHeartbeats 900000
set_option maxRecDepth 4800
variable {s t:Slots} {N D i m:Nat} {xs:List Nat} {name block:Nat→Nat}

def put:=copy 25 22 ⋈ₛ inc 25
def test:=Plot.test 25 22 put (copy 25 25)
def raise:=Plot.test 1 23 (copy 25 25) test

def next (v b a n:Nat):Nat:=if a<n then max v (b+1) else v

theorem update (s:Slots):
    ∃t,Paint test s t 3 ∧ t 25=max (s 25) (s 22+1) ∧ ∀i,i≠25→t i=s i:=by
  by_cases e:s 25≤s 22
  · let v:=write s 25 (s 22)
    let t:=write v 25 (v 25+1)
    have a:Paint (copy 25 22) s v 1:=.act _ _
    have b:Paint (inc 25) v t 1:=.act _ _
    exact ⟨t,Paint.branch_yes e (a.join b),by change s 22+1=_;omega,
      fun i h=>by simp [t,v,write,h]⟩
  let t:=write s 25 (s 25)
  have a:Paint (copy 25 25) s t 1:=.act _ _
  exact ⟨t,Paint.branch_no (Nat.lt_of_not_le e) a,by change s 25=_;omega,
    fun i h=>by simp [t,write,h]⟩

theorem consider (s:Slots):
    ∃t,Paint raise s t 5 ∧ t 25=next (s 25) (s 22) (s 23) (s 1) ∧ ∀i,i≠25→t i=s i:=by
  by_cases e:s 23<s 1
  · obtain ⟨t,run,v,f⟩:=update s
    exact ⟨t,Paint.branch_no e run,by rw [next,ite_eq_left e];exact v,f⟩
  let t:=write s 25 (s 25)
  have a:Paint (copy 25 25) s t 1:=.act _ _
  exact ⟨t,(Paint.branch_yes (d':=test) (Nat.le_of_not_lt e) a).le (by decide),
    by rw [next,ite_eq_right e];rfl,fun i h=>by simp [t,write,h]⟩

def body:=read 22 10 ⋈ₛ inc 10 ⋈ₛ inc 10 ⋈ₛ read 23 10 ⋈ₛ inc 10 ⋈ₛ inc 11 ⋈ₛ raise
def scan:=Plot.loop 11 1 body
def peakAt:=copy 10 16 ⋈ₛ clear 11 ⋈ₛ clear 25 ⋈ₛ scan
def kept (i:Nat):Prop:=i≠10 ∧ i≠11 ∧ i≠22 ∧ i≠23 ∧ i≠25
def charge (N:Nat):=20*N+4

theorem size:width peakAt=19:=rfl
theorem ports:peak peakAt=25:=rfl

theorem once (s:Slots) (lo:26<s 10):
    ∃t,Paint body s t 11 ∧ t 25=next (s 25) (s (s 10)) (s (s 10+2)) (s 1) ∧
      t 10=s 10+3 ∧ t 11=s 11+1 ∧ ∀i,kept i→t i=s i:=by
  let x:=write s 22 (s (s 10))
  let y:=write x 10 (x 10+1)
  let z:=write y 10 (y 10+1)
  let u:=write z 23 (z (z 10))
  let v:=write u 10 (u 10+1)
  let w:=write v 11 (v 11+1)
  have a:Paint (read 22 10) s x 1:=.act _ _
  have b:Paint (inc 10) x y 1:=.act _ _
  have c:Paint (inc 10) y z 1:=.act _ _
  have d:Paint (read 23 10) z u 1:=.act _ _
  have e:Paint (inc 10) u v 1:=.act _ _
  have f:Paint (inc 11) v w 1:=.act _ _
  obtain ⟨t,g,m,keep⟩:=consider w
  have eq:z (z 10)=s (s 10+2):=by
    change z (s 10+2)=_
    simp [z,y,x,write,show s 10+2≠10 by omega,show s 10+2≠22 by omega]
  refine ⟨t,a.join (b.join (c.join (d.join (e.join (f.join g))))),?_,
    keep _ (by decide),keep _ (by decide),?_⟩
  · rw [m];change next _ _ (z (z 10)) _=_;rw [eq];rfl
  rintro i ⟨a,b,c,d,e⟩
  rw [keep _ e];simp [w,v,u,z,y,x,write,a,b,c,d]

def Source (s:Slots) (D N:Nat) (xs:List Nat) (name block:Nat→Nat):Prop:=
  ∀i<N,∀r,(∀j∈xs,name j=i→block j<r) ↔
    (s (D+11*N+3*i+2)<N→s (D+11*N+3*i)<r)

def Exact (xs:List Nat) (name block:Nat→Nat) (i v:Nat):Prop:=
  ∀r,(∀j∈xs,name j<i→block j<r) ↔ v≤r

theorem advance (v:Exact xs name block i (s 25)) (lo:i<N) (src:Source s D N xs name block):
    Exact xs name block (i+1) (next (s 25) (s (D+11*N+3*i)) (s (D+11*N+3*i+2)) N):=by
  intro r
  have split:(∀j∈xs,name j<i+1→block j<r) ↔
      (∀j∈xs,name j<i→block j<r) ∧ (∀j∈xs,name j=i→block j<r):=by
    constructor
    · exact fun h=>⟨fun j m l=>h j m (by omega),fun j m l=>h j m (by omega)⟩
    rintro ⟨a,c⟩ j m p
    by_cases l:name j=i
    · exact c j m l
    exact a j m (by omega)
  rw [split,v r,src i lo r,next]
  split <;> omega

theorem walk (low:26<D+11*N) (src:Source s D N xs name block)
    (p:s 10=D+11*N+3*i) (q:s 11=i) (size:s 1=N)
    (val:Exact xs name block i (s 25)) (len:i+m=N):
    ∃t,Paint scan s t (20*m+1) ∧ Exact xs name block N (t 25) ∧ ∀i,kept i→t i=s i:=by
  induction m generalizing s i with
  | zero=>
    rw [Nat.add_zero] at len
    exact ⟨s,⟨1,.done (by omega),by omega⟩,len ▸ val,fun _ _=>rfl⟩
  | succ m ih=>
    obtain ⟨v,a,value,slot,ct,keep⟩:=once s (by omega)
    have nextSrc:Source v D N xs name block:=by
      intro j h r
      rw [keep _ (by unfold kept;omega),keep _ (by unfold kept;omega)]
      exact src _ h _
    rw [p,size] at value
    have up:Exact xs name block (i+1) (v 25):=by rw [value];exact advance val (by omega) src
    obtain ⟨t,b,after,f⟩:=ih nextSrc (i:=i+1) (by omega) (by omega)
      ((keep _ (by unfold kept;decide)).trans size) up (by omega)
    exact ⟨t,(Paint.more (by omega) a b).le (by omega),after,fun j h=>(f j h).trans (keep j h)⟩

theorem bound {r:Nat} (p:∀j∈xs,j<r):Desk.spare xs≤r:=by
  induction xs with
  | nil=>simp [Desk.spare]
  | cons j xs ih=>
    rw [Desk.spare];simp only [List.mem_cons,forall_eq_or_imp] at p
    exact max_le p.1 (ih p.2)

theorem full (src:Source s D N xs name block) (low:26<D+11*N)
    (p:s 16=D+11*N) (size:s 1=N) (lim:∀j∈xs,name j<N):
    ∃t,Paint peakAt s t (charge N) ∧ t 25=Desk.spare (xs.map block) ∧ ∀i,kept i→t i=s i:=by
  let x:=write s 10 (s 16)
  let y:=write x 11 0
  let z:=write y 25 0
  have a:Paint (copy 10 16) s x 1:=.act _ _
  have b:Paint (clear 11) x y 1:=.act _ _
  have c:Paint (clear 25) y z 1:=.act _ _
  have f (i:Nat) (h:kept i):z i=s i:=by
    obtain ⟨a,b,_,_,d⟩:=h;simp [z,y,x,write,a,b,d]
  have vz:Source z D N xs name block:=by
    intro j h r
    rw [f _ (by unfold kept;omega),f _ (by unfold kept;omega)]
    exact src _ h _
  have init:Exact xs name block 0 (z 25):=by
    intro r;change _ ↔ 0≤r;simp
  obtain ⟨t,d,val,last⟩:=walk low vz p (i:=0) rfl size init (Nat.zero_add N)
  refine ⟨t,(a.join (b.join (c.join d))).le (by unfold charge;omega),Nat.le_antisymm
    ((val _).mp ?_) (bound ?_),fun j h=>(last j h).trans (f _ h)⟩
  · exact fun j m _=>Desk.spareGt (List.mem_map.mpr ⟨_,m,rfl⟩)
  intro j h
  obtain ⟨v,m,rfl⟩:=List.mem_map.mp h
  exact (val _).mpr (Nat.le_refl _) v m (lim v m)

#print axioms full
end WordAudit.Foreign.Weave.Roster.Score
