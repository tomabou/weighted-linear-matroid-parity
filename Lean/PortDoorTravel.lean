import PortDoorPrepare
import PortOwnerTurn
namespace PortDoorExec
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk Cutout Fork)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
open PortChart.Exit.Doorway (flatWord)
open PortGauge.Trim.Yard (vault)
open PortDeadlineMerge (key)
open ParityPrice (Lex)
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N O G R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {rr : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

open PortSwing (Point)
def fromBank (r a b:Nat) := fetch r a b ;;ₚ block [.dec r]
theorem fromBankRun (sc:Scalars P) (u:Input F P) (x:Ctrl F P) (r a b:Nat)
    (ne:r≠b) (lo:r≠11) (hi:b≠11) (floor:49≤x.index a) (safe:r<49)
    (out:x.index (x.index a+x.index b)=i+1) :
    ∃y,Runs sc u (fromBank r a b) x y (x.index b*4+5) ∧ Point x y r ∧ y.index r=i:=by
  obtain ⟨v,p,e,z⟩:=fetchRun sc u x r a b ne lo hi floor safe
  let y:=setI v r i
  have q:Runs sc u (block [.dec r]) v y 1:=by
    have h:=straight sc u v [.dec r]
    simp only [after,act,z,out,Nat.add_sub_cancel] at h
    exact h
  exact ⟨_,p.seq q,e.trans ⟨fun _ _ n=>set_ne _ _ n,rfl,rfl,rfl⟩,set_eq _ _ _⟩

def lastLeg := equal 18 34 (block [.lit 19 0]) (block [])
theorem lastLegRun (sc:Scalars P) (u:Input F P) (x:Ctrl F P) (hot:x.index 19=1):
    ∃y,Runs sc u lastLeg x y 6 ∧ Point x y 19 ∧
        y.index 19=(if x.index 18=x.index 34 then 0 else 1):=by
  by_cases h:x.index 18=x.index 34
  · rw [ite_eq_left h]
    exact ⟨setI x 19 0,(Runs.eq h (straight sc u x [.lit 19 0]) (block [])).mono (by decide),
      ⟨fun _ _ a=>set_ne _ _ a,rfl,rfl,rfl⟩,set_eq _ _ _⟩
  rw [ite_eq_right h]
  exact ⟨x,(Runs.ne h (Runs.skip sc u x) (block [.lit 19 0])).mono (by decide),
    ⟨fun _ _ _=>rfl,rfl,rfl,rfl⟩,hot⟩

def leg := ((((fromBank 20 25 18 ;;ₚ fromBank 21 26 20) ;;ₚ stashOne 18) ;;ₚ
    stashOne 20) ;;ₚ block [.mov 18 21]) ;;ₚ lastLeg
def travel:=loop (.le 19 10) leg

structure Start (x:Ctrl F P) (S B C i T:Nat) : Prop where
  zero:x.index 10=0
  ptr:x.index 17=S
  head:x.index 18=i
  hot:x.index 19=1
  pair:x.index 25=B
  mate:x.index 26=C
  tip:x.index 34=T

structure Advanced (x y:Ctrl F P) (S i j l T:Nat):Prop extends Keep x y 10 21 S (S+2) where
  zero:y.index 10=0
  ptr:y.index 17=S+2
  head:y.index 18=l
  hot:y.index 19=(if l=T then 0 else 1)
  left:y.index S=i
  right:y.index (S+1)=j

theorem legRun (sc:Scalars P) (u:Input F P) (e:Start x S B C i T)
    (lo:49≤S) (width:S+2≤B) (side:B≤C) (ni:i<N) (nj:j<N)
    (pair:x.index (B+i)=j+1) (mate:x.index (C+j)=l+1):
    ∃y,Runs sc u leg x y (8*N+21) ∧ Advanced x y S i j l T:=by
  obtain ⟨v,p,m,h⟩:=fromBankRun sc u x 20 25 18 (by decide) (by decide) (by decide)
    (by rw [e.pair];omega) (by decide) (i:=j) (by rw [e.pair,e.head,pair])
  rw [e.head] at p
  obtain ⟨v₁,p₁,m₁,h₁⟩:=fromBankRun sc u v 21 26 20 (by decide) (by decide) (by decide)
    (by rw [m.same 26 (by decide) (by decide),e.mate];omega) (by decide) (i:=l)
    (by rw [m.same 26 (by decide) (by decide),e.mate,h,m.same _ (by omega) (by omega),mate])
  rw [h] at p₁
  have ptr:v₁.index 17=S:=(m₁.same _ (by decide) (by decide)).trans
    ((m.same _ (by decide) (by decide)).trans e.ptr)
  obtain ⟨b,r,h₂,y₁,s,f,g,t⟩:=stashOneRun sc u v₁ 18 ptr lo
  obtain ⟨d,r₁,h₃,y₂,s₁,f₁,g₁,t₁⟩:=stashOneRun sc u b 20 h₂ (by omega)
  let z:=setI d 18 (d.index 21)
  have mv:Runs sc u (block [.mov 18 21]) d z 1:=straight sc u d _
  have same (k:Nat) (low:k≠11∧k≠17∧k≠18∧k≠20∧k≠21)
      (high:k<S∨S+2≤k):z.index k=x.index k:=by
    unfold z
    rw [set_ne _ _ (by omega),s₁ _ (by omega) (by omega),s _ (by omega) (by omega),
      m₁.same _ (by omega) (by omega),m.same _ (by omega) (by omega)]
  have head:z.index 18=l:=by
    unfold z
    rw [set_eq,s₁ _ (by omega) (by omega),s _ (by omega) (by omega),h₁]
  obtain ⟨y,g₂,q,a⟩:=lastLegRun sc u z ((same 19 (by decide) (by omega)).trans e.hot)
  rw [head,same 34 (by decide) (by omega),e.tip] at a
  refine ⟨_,(((((p.seq p₁).seq r).seq r₁).seq mv).seq g₂).mono (by omega),
    ⟨⟨fun k l a=>(q.same k (by omega) (by omega)).trans (same _ (by omega) a),
      q.field.trans (g₁.trans (g.trans (m₁.field.trans m.field))),
      q.val.trans (f₁.trans (f.trans (m₁.val.trans m.val))),
      q.res.trans (t₁.trans (t.trans (m₁.res.trans m.res)))⟩,
       (q.same 10 (by decide) (by decide)).trans ((same _ (by decide) (by omega)).trans e.zero),
       (q.same 17 (by decide) (by decide)).trans h₃,
       (q.same 18 (by decide) (by decide)).trans head,a,?_,?_⟩⟩
  · rw [q.same _ (by omega) (by omega)]
    unfold z
    rw [set_ne _ _ (by omega),s₁ _ (by omega) (by omega),y₁,m₁.same 18 (by decide) (by decide),
      m.same 18 (by decide) (by decide),e.head]
  rw [q.same _ (by omega) (by omega)]
  unfold z
  rw [set_ne _ _ (by omega),y₂,s _ (by omega) (by omega),m₁.same 20 (by decide) (by decide),h]

end PortDoorExec

namespace PortDoorExec
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk Cutout Fork)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
open PortChart.Exit.Doorway (flatWord)
open PortGauge.Trim.Yard (vault)
open PortDeadlineMerge (key)
open ParityPrice (Lex)
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N O G R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {rr : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

open BoardWalk (Route Tiles Legs)
open ParityBR (Graph)
open PortChart.Exit.Doorway (Paint)
open PortOwnerView.Arm (data)
open PeelArray (Block)
variable {a:Tiles} {graph:Graph Nat} {path:Legs}

structure Rail (x:Ctrl F P) (B C N:Nat) (a:Tiles):Prop where
  pair:Paint a N (fun i=>x.index (B+i))
  mate:∀i∈a.ports,i≠a.g→x.index (C+i)=a.mate i+1

theorem Rail.next (o:Rail x B C N a) (v:Advanced x y S i j l a.t) (lo:49≤S)
    (width:S+2≤B) (side:B≤C):Rail y B C N a:=
  ⟨o.pair.same (fun _ _=>v.same _ (by omega) (by omega)),
    fun _ e h=>(v.same _ (by omega) (by omega)).trans (o.mate _ e h)⟩

theorem Rail.legRun (sc:Scalars P) (u:Input F P) (p:Rail x B C N a)
    (e:Start x S B C i a.t) (h:a.Layout graph) (m:a.Across i j)
    (en:j≠a.g) (md:a.mate j=l) (bd:∀i∈a.ports,i<N)
    (lo:49≤S) (width:S+2≤B) (side:B≤C):
    ∃y,Runs sc u leg x y (8*N+21) ∧ Advanced x y S i j l a.t:=by
  obtain ⟨mi,it,_,r⟩:=h.pairFacts m
  have mj:=(h.pairFacts m.swap).1
  have ni:=bd _ mi
  have nj:=bd _ mj
  have w:=p.pair.pair i ni ((p.pair.port i ni).mpr ⟨mi,it⟩)
  rw[r] at w
  exact PortDoorExec.legRun sc u e lo width side ni nj w (by rw[p.mate _ mj en,md])

theorem travelRun (sc:Scalars P) (u:Input F P) (p:Rail x B C N a)
    (e:Start x S B C i a.t) (h:a.Layout graph) (bd:∀i∈a.ports,i<N)
    (lo:49≤S) (room:S+2*path.length≤B) (side:B≤C)
    (r:Route a.Across (a.Join graph) i j path) (fin:j=a.mate a.t):
    ∃y,Runs sc u travel x y (path.length*(8*N+23)+1) ∧ Keep x y 10 21 S (S+2*path.length) ∧
      y.index 17=S+2*path.length ∧ Block y.index S (data path):=by
  induction r generalizing x S with
  | @one i j m =>
    have go:¬test x (.le 19 10):=by rw[test,e.hot,e.zero];decide
    simp only [List.length_cons,List.length_nil] at room ⊢
    obtain ⟨_,safe,_,inv⟩:=h.deck.edge a.t h.deck.finish h.apart.symm
    rw [←fin] at safe inv
    obtain ⟨v,g,b⟩:=p.legRun sc u e h m safe inv bd lo room side
    have done:test v (.le 19 10):=by rw[test,b.zero,b.hot,ite_eq_left rfl];decide
    exact ⟨v,(Runs.again go g (Runs.stop sc u done leg)).mono (by omega),b.toKeep,b.ptr,
      b.left,b.right,True.intro⟩
  | @step i j k w tail m edge _ ih =>
    have go:¬test x (.le 19 10):=by rw[test,e.hot,e.zero];decide
    rw [List.length_cons] at room ⊢
    obtain ⟨_,_,jg,_,_,kt,mj,_⟩:=edge
    obtain ⟨v,g,b⟩:=p.legRun sc u e h m jg mj bd lo (by omega) side
    have init:Start v (S+2) B C k a.t:=⟨b.zero,b.ptr,b.head,b.hot.trans (ite_eq_right kt),
      (b.same _ (by decide) (by omega)).trans e.pair,(b.same _ (by decide) (by omega)).trans e.mate,
      (b.same _ (by decide) (by omega)).trans e.tip⟩
    obtain ⟨y,f,d,t,out⟩:=ih (p.next b lo (by omega) side) init (by omega) (by omega) fin
    refine ⟨_,(Runs.again go g f).mono (by rw[Nat.succ_mul tail.length];omega),
      (b.toKeep.span (by omega) (by omega) (by omega) (by omega)).trans
         (d.span (by omega) (by omega) (by omega) (by omega)),t.trans (by omega),?_,?_,out⟩
    · exact (d.same _ (by omega) (by omega)).trans b.left
    exact (d.same _ (by omega) (by omega)).trans b.right

def release := (fromBank 35 26 34 ;;ₚ travel) ;;ₚ block [.mov 31 17]

theorem releaseRun (sc:Scalars P) (u:Input F P) (p:Rail x B C N a)
    (e:Start x S B C a.g a.t) (h:a.Layout graph) (bd:∀i∈a.ports,i<N)
    (lo:49≤S) (room:S+2*a.run.length≤B) (side:B≤C)
    (start:x.index 30=S) (stem:x.index 32=r) (gate:x.index 33=a.g) :
    ∃y,Runs sc u release x y (4*N+7+(a.run.length*(8*N+23)+1)) ∧
     Keep x y 10 35 S (S+2*a.run.length) ∧ PortOwnerView.Arm.Stated y S r a.g a.t (a.mate a.t) a.run:=by
  obtain ⟨v,g,f,m⟩:=fromBankRun sc u x 35 26 34 (by decide) (by decide) (by decide)
    (by rw [e.mate];omega) (by decide) (i:=a.mate a.t)
    (by rw[e.mate,e.tip,p.mate a.t h.deck.finish h.apart.symm])
  rw [e.tip] at g
  have ev:Start v S B C a.g a.t:=⟨(f.same 10 (by decide) (by decide)).trans e.zero,
      (f.same 17 (by decide) (by decide)).trans e.ptr,
      (f.same 18 (by decide) (by decide)).trans e.head,
      (f.same 19 (by decide) (by decide)).trans e.hot,
      (f.same 25 (by decide) (by decide)).trans e.pair,
      (f.same 26 (by decide) (by decide)).trans e.mate,
      (f.same 34 (by decide) (by decide)).trans e.tip⟩
  have pv:Rail v B C N a:=⟨p.pair.same (fun _ _=>f.same _ (by omega) (by omega)),
    fun _ q eq=>(f.same _ (by omega) (by omega)).trans (p.mate _ q eq)⟩
  obtain ⟨z,r₀,t₀,out,b⟩:=travelRun sc u pv ev h bd lo room side h.route.1 rfl
  let y:=setI z 31 (z.index 17)
  have q:Runs sc u (block [.mov 31 17]) z y 1:=straight sc u z _
  have lim:=bd _ h.deck.finish
  have same (i:Nat) (s:i<10 ∨ 21<i) (n:i≠31) (d:i≠35)
      (l:i<S ∨ S+2*a.run.length≤i):y.index i=x.index i:=
    (set_ne _ _ n).trans ((t₀.same _ s l).trans (f.same _ (by omega) d))
  refine ⟨_,((g.seq r₀).seq q).mono (by omega),
    ⟨fun i m b=>same i (by omega) (by omega) (by omega) b,
      t₀.field.trans f.field,t₀.val.trans f.val,t₀.res.trans f.res⟩,
      (same 30 (by decide) (by decide) (by decide) (by omega)).trans start,
      ?_,(same 32 (by decide) (by decide) (by decide) (by omega)).trans stem,
      (same 33 (by decide) (by decide) (by decide) (by omega)).trans gate,
      (same 34 (by decide) (by decide) (by decide) (by omega)).trans e.tip,
      ?_,?_⟩
  · rw [PortOwnerView.Arm.length]
    exact (set_eq z 31 (z.index 17)).trans out
  · exact (set_ne _ _ (by decide : (35:Nat)≠31)).trans ((t₀.same _ (by decide) (by omega)).trans m)
  exact PeelArray.Block.copy b (fun i l _=>set_ne _ _ (by omega))

#print axioms fromBankRun
#print axioms lastLegRun
#print axioms legRun
#print axioms Rail.next
#print axioms Rail.legRun
#print axioms travelRun
#print axioms releaseRun
end PortDoorExec
