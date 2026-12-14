import PortDoorPrepare
import PortArmAddress
import PortOwnerFrame
import PortDoorTravel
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

open PortScanArena (Arena mark)

def recordOps : List Atom := [.inc 30,.inc 30,.inc 30,.get 30 30,.mov 27 29]
def restore (t:Table) := ((PortArm.address t ;;ₚ offset 30 12 1 42) ;;ₚ block recordOps) ;;ₚ offset 26 30 1 5

structure More (x y:Ctrl F P) (A N:Nat):Prop extends Untouched x y 10 30 where
  size:y.index 1=N
  beginAt:y.index 28=x.index 28
  endAt:y.index 27=x.index 29
  base:y.index 30=A
  mate:y.index 26=A+5*N

theorem recordRun (sc:Scalars P) (u:Input F P) (x:Ctrl F P) (l:x.index 30=B) (h:49≤B):
    ∃y,Runs sc u (block recordOps) x y 5 ∧ Untouched x y 27 30 ∧
      y.index 28=x.index 28 ∧ y.index 30=x.index (B+3) ∧ y.index 27=x.index 29:=by
  let y:=after sc x recordOps
  refine ⟨y,straight sc u x recordOps,⟨?_,rfl,rfl,rfl⟩,rfl,?_,rfl⟩
  · intro i m
    unfold y
    simp only [recordOps,after,act]
    repeat rw [set_ne _ _ (by omega)]
  change (setI (setI (setI x 30 (x.index 30+1)) 30 (x.index 30+2)) 30
    (x.index 30+3)).index (x.index 30+3)=_
  rw [l,set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega)]

theorem restoreRun (sc:Scalars P) (a:Arena t u R x) (sp:PortFreshBank.Space t u x)
    (n:x.index 1=physical u.n) (h:x.index (PortOwnerView.index R (physical u.n)+1)=A):
    ∃y,Runs sc u (restore t) x y (477*physical u.n+77) ∧ More x y A (physical u.n):=by
  have high:49<R:=(PortArm.room a).2.1
  obtain ⟨v,p,e,m⟩:=PortArm.addressRun sc sp a n
  obtain ⟨b,g,f,d⟩:=offsetRun sc u v 30 12 1 42 (by decide) (by decide) (by decide)
  rw [m.dim] at g
  rw [m.ptr,m.dim,PortArm.slot,mark,Nat.mul_comm _ 42] at d
  have head:b.index 30=R+298*physical u.n:=d.trans (by omega)
  obtain ⟨w,q,h₁,l,c,k⟩:=recordRun sc u b head (by omega)
  have cc:w.index 30=A:=by
    rw [c,f.same _ (by omega) (by omega),e.keep _ (by omega)]
    exact h
  have dim:w.index 1=physical u.n:=(h₁.same _ (by decide)).trans
    ((f.same _ (by decide) (by decide)).trans m.dim)
  obtain ⟨y,q₁,h₂,o⟩:=offsetRun sc u w 26 30 1 5 (by decide) (by decide) (by decide)
  rw [dim] at q₁
  rw [cc,dim,Nat.mul_comm _ 5] at o
  refine ⟨_,(((p.seq g).seq q).seq q₁).mono (by omega),⟨⟨?_,
    h₂.field.trans (h₁.field.trans (f.field.trans e.field)),
    h₂.val.trans (h₁.val.trans (f.val.trans e.val)),h₂.res.trans (h₁.res.trans (f.res.trans e.res))⟩,
    (h₂.same 1 (by decide) (by decide)).trans dim,?_,?_,
    (h₂.same 30 (by decide) (by decide)).trans cc,o⟩⟩
  · intro i s
    rw [h₂.same _ (by omega) (by omega),h₁.same _ (by omega),
      f.same _ (by omega) (by omega),e.keep _ (by omega)]
  · rw [h₂.same 28 (by decide) (by decide),l,f.same 28 (by decide) (by decide),e.keep 28 (by decide)]
  rw [h₂.same 27 (by decide) (by decide),k,f.same 29 (by decide) (by decide),e.keep 29 (by decide)]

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


def pull (a:Nat):=block [.get a 17,.inc 17]
theorem pullRun (sc:Scalars P) (u:Input F P) (x:Ctrl F P) (a:Nat)
    (h:x.index 17=K) (ne:a≠17):
    ∃y,Runs sc u (pull a) x y 2 ∧ y.index 17=K+1 ∧ y.index a=x.index K ∧
     (∀i,i≠17→i≠a→y.index i=x.index i) ∧ y.value=x.value ∧ y.field=x.field ∧ y.result=x.result:=by
  let b:=setI x a (x.index K)
  let y:=setI b 17 (K+1)
  have c:Runs sc u (pull a) x y 2:=by
    have q:=straight sc u x [.get a 17,.inc 17]
    simp only [after,act,h] at q
    rw [set_ne _ _ ne.symm,h] at q
    exact q
  exact ⟨_,c,set_eq _ _ _,(set_ne _ _ ne).trans (set_eq _ _ _),
    fun _ l m=>(set_ne _ _ l).trans (set_ne _ _ m),rfl,rfl,rfl⟩

def rewind := (((pull 32 ;;ₚ pull 33) ;;ₚ pull 34) ;;ₚ pull 42)
theorem rewindRun (sc:Scalars P) (u:Input F P) (x:Ctrl F P) (a:x.index 17=K)
    (lo:49≤K) (h:Stored x K r i j T):
    ∃y,Runs sc u rewind x y 8 ∧ (∀l,l≠17→l≠32→l≠33→l≠34→l≠42→y.index l=x.index l) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧ y.index 32=r ∧
      y.index 33=i ∧ y.index 34=j ∧ y.index 42=T:=by
  obtain ⟨d,s,m,p,e,v,h₀,g⟩:=pullRun sc u x 32 a (by decide)
  obtain ⟨d₁,s₁,m₁,p₁,e₁,v₁,h₁,g₁⟩:=pullRun sc u d 33 m (by decide)
  obtain ⟨d₂,s₂,m₂,p₂,e₂,v₂,h₂,g₂⟩:=pullRun sc u d₁ 34 m₁ (by decide)
  obtain ⟨y,s₃,_,p₃,e₃,v₃,h₃,g₃⟩:=pullRun sc u d₂ 42 m₂ (by decide)
  refine ⟨_,((s.seq s₁).seq s₂).seq s₃,?_,v₃.trans (v₂.trans (v₁.trans v)),
    h₃.trans (h₂.trans (h₁.trans h₀)),g₃.trans (g₂.trans (g₁.trans g)),?_,?_,?_,?_⟩
  · intro l b c d f t
    rw[e₃ _ b t,e₂ _ b f,e₁ _ b d,e _ b c]
  · rw [e₃ 32 (by decide) (by decide),e₂ 32 (by decide) (by decide),e₁ 32 (by decide) (by decide),p,h.parent]
  · rw [e₃ 33 (by decide) (by decide),e₂ 33 (by decide) (by decide),p₁,e _ (by omega) (by omega),h.gate]
  · rw [e₃ 34 (by decide) (by decide),p₂,e₁ _ (by omega) (by omega),e _ (by omega) (by omega),h.tip]
  rw [p₃,e₂ _ (by omega) (by omega),e₁ _ (by omega) (by omega),e _ (by omega) (by omega),h.root]

def leadOps : List Atom := [.mov 17 30,.mov 18 33,.lit 19 1,.lit 10 0]
def beginWalk := ((offset 25 30 1 4 ;;ₚ offset 17 30 1 6) ;;ₚ rewind) ;;ₚ block leadOps

structure Opened (x y:Ctrl F P) (A N r i j T:Nat) : Prop extends Untouched x y 10 42 where
  start:Start y A (A+4*N) (A+5*N) i j
  left:y.index 30=A
  stem:y.index 32=r
  gate:y.index 33=i
  root:y.index 42=T

theorem beginRun (sc:Scalars P) (u:Input F P) (n:x.index 1=N) (a:x.index 30=A)
    (d:x.index 26=A+5*N) (h:49≤A) (o:Stored x (A+6*N) r i j T):
    ∃y,Runs sc u beginWalk x y (16*N+18) ∧ Opened x y A N r i j T:=by
  obtain ⟨v,p,q,b⟩:=offsetRun sc u x 25 30 1 4 (by decide) (by decide) (by decide)
  rw [n] at p
  rw [a,n,Nat.mul_comm _ 4] at b
  obtain ⟨w,p₁,q₁,b₁⟩:=offsetRun sc u v 17 30 1 6 (by decide) (by decide) (by decide)
  rw [q.same 1 (by decide) (by decide),n] at p₁
  rw [q.same 30 (by decide) (by decide),a,q.same 1 (by decide) (by decide),n,Nat.mul_comm _ 6] at b₁

  obtain ⟨c₁,p₂,f,t,b₂,s,r₁,g₁,h₁,k⟩:=rewindRun sc u w b₁ (by omega)
    (Stored.mk ((q₁.same _ (by omega) (by omega)).trans ((q.same _ (by omega) (by omega)).trans o.parent))
      ((q₁.same _ (by omega) (by omega)).trans ((q.same _ (by omega) (by omega)).trans o.gate))
      ((q₁.same _ (by omega) (by omega)).trans ((q.same _ (by omega) (by omega)).trans o.tip))
      ((q₁.same _ (by omega) (by omega)).trans ((q.same _ (by omega) (by omega)).trans o.root)))
  have keep (a:Nat) (e:a=25 ∨ a=26 ∨ a=30 ∨ a<10 ∨ 42<a):c₁.index a=v.index a:=
    (f _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (q₁.same _ (by omega) (by omega))
  have base:c₁.index 30=A:=(keep 30 (by decide)).trans ((q.same 30 (by decide) (by decide)).trans a)
  let y:=after sc c₁ leadOps
  refine ⟨y,(((p.seq p₁).seq p₂).seq (straight sc u c₁ leadOps)).mono (by change _+4≤_;omega),
    ⟨⟨?_,b₂.trans (q₁.field.trans q.field),t.trans (q₁.val.trans q.val),s.trans (q₁.res.trans q.res)⟩,
    ⟨rfl,base,g₁,rfl,(keep 25 (by decide)).trans b,
     (keep 26 (by decide)).trans ((q.same 26 (by decide) (by decide)).trans d),h₁⟩,base,r₁,g₁,k⟩⟩
  intro l m
  unfold y
  simp only [leadOps,after,act]
  repeat rw [set_ne _ _ (by omega)]
  exact (keep _ (by omega)).trans (q.same _ (by omega) (by omega))

#print axioms recordRun
#print axioms restoreRun
#print axioms pullRun
#print axioms rewindRun
#print axioms beginRun
end PortDoorExec
