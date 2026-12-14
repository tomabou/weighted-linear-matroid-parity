import PortDoorPrep
import PortDoorGround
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

open PortChart.Exit.Doorway (shade)
structure Tint (x y:Ctrl F P) (A N:Nat):Prop where
  frame:Keep x y 10 37 (A+16*N) (A+18*N)
  gate:y.index 33=x.index 33
  tip:y.index 34=x.index 34
  start:y.index 27=A+12*N
  width:y.index 35=N
  roles:y.index 36=A+17*N
  roster:y.index 37=A+16*N
  sides:∀i,i<N→y.index (A+16*N+i)=x.index (x.index 39+i)
  bits:∀i,i<N→y.index (A+17*N+i)=enc (x.index (A+4*N+i))

theorem routeRun (sc:Scalars P) (u:Input F P)
    (a:Raw x A E N) (wide:103≤E) (room:E+N≤A):
    ∃y,Runs sc u route x y (68*N+17) ∧ Tint x y A N:=by
  obtain ⟨z,r,p,l,f,v,t⟩:=reserveRun sc u a
  obtain ⟨b,g,c,n,e,f₁,v₁,t₁⟩:=earlyRun sc u p
  obtain ⟨y,h,m,s⟩:=duetLoopRun sc u c (by omega) (by omega) (by omega) (by omega) (by omega)
  have same (i) (lo:49≤i):b.index i=x.index i:=
    (e i (by omega) (by omega)).trans (l i (by omega) (by omega) (by omega) (by omega))
  have same₂ (i) (hi:18<i) (lo:i<49) (q:i≠35):y.index i=z.index i:=
    (m.same i (by omega) (by omega)).trans (e i q (by omega))
  refine ⟨_,((r.seq g).seq h).mono (by omega),⟨⟨?_,m.field.trans (f₁.trans f),
      m.val.trans (v₁.trans v),m.res.trans (t₁.trans t)⟩,
    (same₂ _ (by decide) (by decide) (by decide)).trans (l _ (by decide) (by decide) (by decide) (by decide)),
    (same₂ _ (by decide) (by decide) (by decide)).trans (l _ (by decide) (by decide) (by decide) (by decide)),
    (same₂ _ (by decide) (by decide) (by decide)).trans p.target,
    (m.same _ (by decide) (by omega)).trans n,
    (same₂ _ (by decide) (by decide) (by decide)).trans p.bits,
    (same₂ _ (by decide) (by decide) (by decide)).trans p.labels,?_,?_⟩⟩
  · intro i u v
    exact (m.same _ (by omega) (by omega)).trans ((e i (by omega) (by omega)).trans
      (l _ (by omega) (by omega) (by omega) (by omega)))
  · intro i h;rw [(s i h).1,a.extent,same _ (by omega)]
  intro i h;rw [(s i h).2,same _ (by omega)]

def pinOps:List Atom := [.lit 14 1,.lit 15 0,.save 12 14,.save 13 15]
def pins := (offset 12 36 34 1 ;;ₚ offset 13 36 33 1) ;;ₚ block pinOps

theorem pinRun (sc:Scalars P) (u:Input F P)
    (c:x.index 12=B+j) (d:x.index 13=B+k) (hi:49≤B) (mj:j<N) (mk:k<N):
    ∃y,Runs sc u (block pinOps) x y 4 ∧ Keep x y 14 15 B (B+N) ∧
      ∀i,y.index (B+i)=if i=k then 0 else if i=j then 1 else x.index (B+i):=by
  let v:=setI (setI x 14 1) 15 0
  let z:=setI v (B+j) 1
  let y:=setI z (B+k) 0
  have comp:Runs sc u (block pinOps) x y 4:=by
    have h:=straight sc u x pinOps
    have c':v.index 12=B+j:=c
    have d':z.index 13=B+k:=(set_ne _ _ (by omega)).trans d
    have l:z.index 15=0:=set_ne _ _ (by omega)
    change Runs sc u (block pinOps) x (setI (setI v (v.index 12) (v.index 14))
      ((setI v (v.index 12) (v.index 14)).index 13) ((setI v (v.index 12) (v.index 14)).index 15)) 4 at h
    rw [c'] at h
    change Runs _ _ _ _ (setI z (z.index 13) (z.index 15)) _ at h
    rw [d',l] at h
    exact h
  refine ⟨_,comp,⟨?_,rfl,rfl,rfl⟩,?_⟩
  · intro i q r
    exact (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans
      ((set_ne _ _ (by omega)).trans (set_ne _ _ (by omega))))
  intro i
  by_cases b:i=k
  · rw [ite_eq_left b,b];exact set_eq _ _ _
  rw [ite_eq_right b]
  by_cases e:i=j
  · rw [ite_eq_left e,e];exact (set_ne _ _ (by omega)).trans (set_eq _ _ _)
  rw [ite_eq_right e]
  exact (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans
    ((set_ne _ _ (by omega)).trans (set_ne _ _ (by omega))))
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

open PortChart.Exit.Doorway (shade)
theorem pinsRun (sc:Scalars P) (u:Input F P)
    (c:x.index 34=j) (d:x.index 33=k) (p:x.index 36=B) (hi:49≤B) (mj:j<N) (mk:k<N):
    ∃y,Runs sc u pins x y (8*N+10) ∧ Keep x y 10 15 B (B+N) ∧
      ∀i,y.index (B+i)=if i=k then 0 else if i=j then 1 else x.index (B+i):=by
  obtain ⟨b,g,f,h⟩:=offsetRun sc u x 12 36 34 1 (by decide) (by decide) (by decide)
  rw [c] at g
  rw [p,c,Nat.mul_one] at h
  obtain ⟨z,r,q,e⟩:=offsetRun sc u b 13 36 33 1 (by decide) (by decide) (by decide)
  rw [f.same 33 (by decide) (by decide),d] at r
  rw [f.same 36 (by decide) (by decide),p,f.same 33 (by decide) (by decide),d,Nat.mul_one] at e
  have loc:z.index 12=B+j:=(q.same 12 (by decide) (by decide)).trans h
  obtain ⟨y,t,m,w⟩:=pinRun sc u loc e hi mj mk
  have fix (i) (b:i<10∨15<i):z.index i=x.index i:=
    (q.same _ (by omega) (by omega)).trans (f.same _ (by omega) (by omega))
  exact ⟨_,((g.seq r).seq t).mono (by omega),⟨fun i l a=>(m.same _ (by omega) a).trans (fix _ l),
    m.field.trans (q.field.trans f.field),m.val.trans (q.val.trans f.val),m.res.trans (q.res.trans f.res)⟩,
    fun i=>by rw [w,fix _ (by omega)]⟩

def ink := route ;;ₚ pins
def flag (x:Ctrl F P) (A N j k:Nat):Nat→Nat := shade (fun i=>x.index (A+4*N+i)) j k

theorem inkRun (sc:Scalars P) (u:Input F P)
    (a:Raw x A E N) (wide:103≤E) (room:E+N≤A) (c:x.index 34=j) (d:x.index 33=k)
    (mj:j<N) (mk:k<N) (r:∀i,i<N→x.index (E+i)=(rr i).code):
    ∃y,Runs sc u ink x y (76*N+27) ∧ Keep x y 10 37 (A+16*N) (A+18*N) ∧
      PortClass.Start y N (A+17*N) (A+16*N) (A+12*N) rr (flag x A N j k):=by
  obtain ⟨v,h,p⟩:=routeRun sc u a wide room
  obtain ⟨y,g,f,o⟩:=pinsRun sc u (p.tip.trans c) (p.gate.trans d) p.roles (by omega) mj mk
  refine ⟨_,(h.seq g).mono (by omega),p.frame.trans
      (f.span (by decide) (by decide) (by omega) (by omega)),
    ⟨⟨(f.same _ (by decide) (by omega)).trans p.width,
      (f.same _ (by decide) (by omega)).trans p.roles,(f.same _ (by decide) (by omega)).trans p.roster,
      ?_,?_⟩,⟨by omega,by omega,by omega,.inr (by omega)⟩,
      (f.same _ (by decide) (by omega)).trans p.start⟩⟩
  · intro i b;rw [o,p.bits _ b];rfl
  intro i b;rw [f.same _ (by omega) (by omega),p.sides _ b,a.extent,r i b]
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

open PortClass (group Done)
open PeelArray (Block)
def codeMove : List Atom := [.mov 24 27,.mov 25 28,.mov 26 30]
def panel := (ink ;;ₚ PortClass.cmd) ;;ₚ block codeMove
structure SliceFrame (x:Ctrl F P) (L:Nat) (rs cs:List Nat) : Prop where
  first:x.index 24=L
  next:x.index 25=L+rs.length
  last:x.index 26=L+rs.length+cs.length
  rows:Block x.index L rs
  cols:Block x.index (L+rs.length) cs

theorem blockIso {x y:Ctrl F P} (h:Block x.index L xs)
    (e:∀i,L≤i→y.index i=x.index i):Block y.index L xs:=by
  induction xs generalizing L with
  | nil=>trivial
  | cons i xs ih=>exact ⟨(e L (by omega)).trans h.1,ih h.2 (fun i p=>e i (by omega))⟩

theorem stageRun {g:Nat→Nat} (sc:Scalars P) (u:Input F P)
    (h:Done x y N L rr g) (safe:49≤L):
    ∃z,Runs sc u (block codeMove) y z 3 ∧
      Keep x z 10 34 L (L+4*N) ∧ SliceFrame z L (group N rr g true true) (group N rr g true false):=by
  let z:=after sc y codeMove
  have same (i) (v:i<24∨26<i):z.index i=y.index i:=by
    unfold z;simp only [codeMove,after,act];repeat rw [set_ne _ _ (by omega)]
  have mid:=h.pr.stop
  rw [h.start] at mid
  have loc:=h.order.1.symm.trans mid
  have last:=h.pc.stop
  rw [loc] at last
  have left:=h.pr.data
  have right:=h.pc.data
  rw [h.start] at left
  rw [loc] at right
  exact ⟨z,straight sc u y _,⟨fun i a b=>(same i (by omega)).trans (h.keep _ (by omega) b),
    h.field,h.val,h.res⟩,h.start,mid,last,blockIso left (fun i l=>same _ (by omega)),
      blockIso right (fun i l=>same _ (by omega))⟩

theorem panelRun (sc:Scalars P) (u:Input F P)
    (a:Raw x A E N) (wide:103≤E) (room:E+N≤A) (c:x.index 34=j) (d:x.index 33=k)
    (mj:j<N) (mk:k<N) (r:∀i,i<N→x.index (E+i)=(rr i).code):
    ∃y,Runs sc u panel x y (148*N+65) ∧ Keep x y 10 37 (A+12*N) (A+18*N) ∧
      SliceFrame y (A+12*N) (group N rr (flag x A N j k) true true)
         (group N rr (flag x A N j k) true false):=by
  obtain ⟨v,q,f,h⟩:=inkRun sc u a wide room c d mj mk r
  obtain ⟨b,g,l⟩:=PortClass.run sc u h
  obtain ⟨y,p,o,s⟩:=stageRun sc u l (by omega)
  exact ⟨_,((q.seq g).seq p).mono (by omega),
    (f.span (by omega) (by omega) (by omega) (by omega)).trans
      (o.span (by omega) (by omega) (by omega) (by omega)),s⟩

#print axioms routeRun
#print axioms pinRun
#print axioms pinsRun
#print axioms inkRun
#print axioms blockIso
#print axioms stageRun
#print axioms panelRun
end PortDoorExec
