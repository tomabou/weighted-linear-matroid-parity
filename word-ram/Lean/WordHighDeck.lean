import WordHighPaint
namespace WordRAM.Native.Virtual.Feed
open Ordinary WordGram Lean.Grind
open WordRAM.Alias (Registry)
open WordWide (lit)
open WordBootAuxCPU (atPC jumpAt)
open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootWeightInit (litAt)
open Low32 (Const)
set_option linter.unusedSectionVars false
set_option maxRecDepth 6400
set_option maxHeartbeats 1600000
variable {b f r w m i j n K s p N t l q : Nat} {ρ : Env b} {h g : Mem b}
  {F : Type} [Lean.Grind.Field F] [DecidableEq F]
  {H D J : File b} {σ : State b f} {C : Codec F f} {I : InputROM b f} {prog : List Code}
  {L R : Nat→Nat} {V:Store} {M:Nat→Int}


open Low32.Chrono Low32.Chrono.Tint
open Low32.Ingest (bit dir)
open ParityCode ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit.Address (axes)
open WordClockMin (role)
open WordOrbit.Raw.Affine (boss)
open Centers (addressPair)
variable {P:Type} [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {x:Sheet F P} {sc:Scalars P} {u:Input F P} {z:Nat→Nat} {base:Nat}
  {e e':Expr} {a:Bool} {b₁ b₂:Int}

variable {A:Map}

def plus (p N:Nat):=p+2*N
def endE:=Expr.add (.add (.reg .tj) (.reg .ti)) (.reg .ti)
def finish:=store endE (peek 1 .zero) .zero
def make:=Cmd.both clear (.both batch finish)

structure Supply (x:Sheet F P) (A:Map) (m p N:Nat) (L R:Nat→Nat):Prop where
  direct:∀i<m,L i=i ∧ R i=0
  origin:L (plus p N)=A.origin ∧ R (plus p N)=0
  first:∀i∈axes x,(L (firstKey p A i),R (firstKey p A i))=entry x A i
  high:∀i∈axes x,L (highKey p N A i)=second x A i ∧ R (highKey p N A i)=0

theorem endRead (c:Window ρ p N) (h:Mem b):Reads h ρ endE (plus p N):=by
  have sm:Small b (p+2*N+1):=c.total.small
  have add:Reads h ρ (.add (.reg .tj) (.reg .ti)) (p+N:Nat):=by
    rw [Int.natCast_add];exact (Reads.reg c.base).added (.reg c.num) (sm.down (by omega))
  rw [show plus p N=p+N+N by unfold plus;omega,Int.natCast_add]
  exact add.added (.reg c.num) (sm.down (by omega))

theorem pack (rd:Ready sc u x) (c:Window ρ p N) (s:Slots h N m x A)
    (sm:Small b m) (lo:m≤p):
    ∃g d L R,Exec h ρ make g d ∧ d≤300+117*rows p N+2300*N ∧ Safe h g ∧
      Supply x A m p N L R ∧ Plane g L R m (rows p N):=by
  obtain ⟨g,_,a,l,f,v⟩:=clean h c.toConst c.total (Nat.zero_lt_of_lt s.value)
  obtain ⟨j,_,b,r,w,v'⟩:=paint rd c (s.move f.kept c.space) sm v
  have read:=readPrice (h:=j) c.toConst 1 (by decide) (show Reads j ρ .zero (0:Nat) from .zero)
  rw [(s.move (f.trans w).kept c.space).origin] at read
  obtain ⟨_,z,u⟩:=storeAt (v:=(A.origin,0)) (right:=.zero) c.toConst
    (fun _ _=>endRead c _) read (fun _ _=>.zero)
  have max:110+2*load endE+load (peek 1 .zero)+load .zero≤250:=by decide
  have low:plus p N<rows p N:=Nat.lt_succ_self _
  have valid:=v'.valid.write (v:=(A.origin,0)) c.total.small c.space sm low s.value
    (show 0<m from Nat.zero_lt_of_lt s.value)
  let E:=writePair j (plus p N) (A.origin,0)
  let L:=fun i=>if i<m then i else (get E .gram 26 i 0).toNat
  let R:=fun i=>if i<m then 0 else (get E .gram 26 i 1).toNat
  have atIndex (i:Nat) (le:m≤i) (v:Nat×Nat) (hv:At E i v) :
      (L i,R i)=v:=by
    simp [L,R,Nat.not_lt.mpr le,hv.1,hv.2]
  refine ⟨E,_,L,R,.both a (.both b z),by omega,(f.trans w).trans (pairSafe _ _ _),
    ⟨fun i hi=>by simp [L,R,hi],?_,?_,?_⟩,?_⟩
  · have old:At E (plus p N) (A.origin,0):=atPair c.space
      (c.total.small.down (Nat.le_of_lt low)) (sm.down (Nat.le_of_lt s.value)) small_zero _
    exact Prod.mk.inj (atIndex _ (by unfold plus;omega) _ old)
  · intro i mi
    have bd:=s.bound _ mi
    have lt:firstKey p A i<plus p N:=by unfold firstKey plus;omega
    exact atIndex _ (by unfold firstKey;omega) _
      ((v'.ready i bd.1 mi).1.keep (c.total.small.down (by omega)) (Nat.ne_of_lt lt) _)
  · intro i mi
    have bd:=s.bound _ mi
    have lt:highKey p N A i<plus p N:=by unfold highKey plus;omega
    exact Prod.mk.inj (atIndex _ (by unfold highKey;omega) _
      ((v'.ready i bd.1 mi).2.keep (c.total.small.down (by omega)) (Nat.ne_of_lt lt) _))
  · intro i le lt
    obtain ⟨v,hv,a,b⟩:=valid i lt
    obtain ⟨ex,ey⟩:=Prod.mk.inj (show (L i,R i)=(v.1,v.2) from atIndex i le v hv)
    rw [ex,ey];exact ⟨a,b,hv⟩

theorem reset {h:Mem b} (p:Registry h id (fun _=>0) m m) (s:Supply x A m t N L R):
    Registry h L R m m:=by
  refine ⟨p.slots,p.flags,?_,?_⟩
  · intro i lo hi;rw [(s.direct _ hi).1];exact p.left i lo hi
  intro i lo hi;rw [(s.direct _ hi).2];exact p.right i lo hi

theorem lift (rd:Ready sc u x) (loc:Slots H.main N m x A)
    (c:Window H.env p N) (lo:m≤p) (pos:atReg H.env .hit m)
    (src:atReg H.env .old m) (state:StateOf H V M m r w K id (fun _=>0) m)
    (front tail:List Code) (pc:Small b (front.length+7)):
    ∃D d L R,Run C I (front++[.execute false make]++code (front.length+1)++tail)
      (atPC σ H front.length) (.step (atPC σ D (front.length+8))) d ∧
      d≤320+273*rows p N+2300*N ∧ StateOf D V M m r w K L R (rows p N) ∧ Supply x A m p N L R ∧
      Register D m (rows p N) (rows p N) ∧ keep H.main D.main ∧ D.aux .gram=H.aux .gram ∧
      (∀a,a≠.inner→a≠.outer→a≠.old→D.env a=H.env a):=by
  obtain ⟨g,d,L,R,a,l,f,v,s⟩:=pack rd c loc pos.small lo
  let E:=H.save false g
  let F₁:=front++[Code.execute false make]
  have e:F₁.length=front.length+1:=by rw [List.length_append];rfl
  have tb:TripleTable E V M m r w K:=by
    have t:=state.store
    refine ⟨t.br,t.bw,t.aux,?_,t.norm,t.size⟩
    intro i hi;unfold get;rw [show E.main .digit=H.main .digit from f.other _ (by decide)]
    exact t.main _ hi
  have main:Registry E.main id (fun _=>0) m m:=by
    have t:=state.tags
    refine ⟨t.slots,?_,?_,?_⟩
    · intro j lo hi;unfold get;rw [show E.main .label=H.main .label from f.other _ (by decide)]
      exact t.flags _ lo hi
    · intro j lo hi;unfold get;rw [show E.main .label=H.main .label from f.other _ (by decide)]
      exact t.left _ lo hi
    intro j lo hi;unfold get;rw [show E.main .coeff=H.main .coeff from f.other _ (by decide)]
    exact t.right _ lo hi
  have st:StateOf E V M m r w K L R m:=⟨tb,reset main v,reset state.aux v⟩
  obtain ⟨D,run,ok,win,gr,aux,env⟩:=fill (C:=C) (I:=I) (σ:=σ) F₁ tail
    (pc.down (by rw [e])) (Nat.zero_lt_of_lt loc.value) (Nat.le_refl m)
    (show m≤rows p N by unfold rows;omega) st ⟨c.toConst,pos,c.total,src⟩ s
  rw [e] at run
  have hh:=WordBootCell.embedded front [Code.execute false make] (code (front.length+1)++tail)
    0 (show 0<1 by decide)
  have t₀:=Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=H) (l:=false) (c:=make)
    (pc.down (show front.length≤front.length+7 by omega)) hh a
  simp only [F₁,List.append_assoc] at run t₀ ⊢
  refine ⟨D,_,_,_,.more t₀ run,by omega,ok,v,win,?_,aux,env⟩
  unfold keep get;rw [gr];exact f.kept

#print axioms lift
end WordRAM.Native.Virtual.Feed
