import PortDoorResult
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


/-- Registers outside the short-lived child computation are never repurposed. -/
def fixed (j:Nat) := j<10 ∨ 24≤j ∧ j<28 ∨ 31<j
structure Soft (x y : Ctrl F P) : Prop where
  same:∀j,fixed j→y.index j=x.index j
  val:y.value=x.value
  field:y.field=x.field
  res:y.result=x.result

theorem Soft.trans (f:Soft x y) (g:Soft y z): Soft x z:=
  ⟨fun _ m=>(g.same _ m).trans (f.same _ m),g.val.trans f.val,g.field.trans f.field,
   g.res.trans f.res⟩

def peekOps : List Atom := [.get 10 25,.get 12 10,.inc 10,.get 13 10,.inc 10,.inc 10,
  .get 28 10,.lit 10 0]
def order := fork (.le 14 10) (block [.mov 29 12,.mov 30 13])
   (block [.mov 29 13,.mov 30 12])
def rod := (block peekOps ;;ₚ fetch 14 28 12) ;;ₚ order

theorem peekRun (sc:Scalars P) (u:Input F P) (p:x.index 25=i)
    (l:x.index i=S) (_a:49≤i) (b:49≤S) :
    ∃y,Runs sc u (block peekOps) x y 8 ∧ Soft x y ∧ y.index 10=0 ∧
      y.index 12=x.index S ∧ y.index 13=x.index (S+1) ∧ y.index 28=x.index (S+3) := by
  refine ⟨_,straight sc u x peekOps,⟨?_,rfl,rfl,rfl⟩,rfl,?_,?_,?_⟩
  · intro j h;unfold fixed at h
    simp only [peekOps,after,act]
    repeat rw [set_ne _ _ (by omega)]
  all_goals
    simp only [peekOps,after,act,p,l]
    simp [setI,put,show S≠7 by omega,show S≠9 by omega,
      show S≠10 by omega,show S≠11 by omega]

theorem orderRun (sc:Scalars P) (u:Input F P) (z:x.index 10=0)
    (a:x.index 12=i) (b:x.index 13=j) (h:x.index 14=l) :
    ∃y,Runs sc u order x y 4 ∧ Untouched x y 29 30 ∧
      y.index 29=(if l=0 then i else j) ∧ y.index 30=(if l=0 then j else i) := by
  by_cases p:l=0
  · refine ⟨_,(Runs.yes (d:=.le 14 10) (by rw [test,z,h,p];omega)
      (straight sc u x [.mov 29 12,.mov 30 13]) (block [.mov 29 13,.mov 30 12])).mono
      (by decide),⟨?_,rfl,rfl,rfl⟩,?_,?_⟩
    · intro k m;simp only [after,act];repeat rw [set_ne _ _ (by omega)]
    · rw [ite_eq_left p];exact a
    rw [ite_eq_left p];exact b
  refine ⟨_,Runs.no (d:=.le 14 10) (by rw [test,z,h];omega)
    (straight sc u x [.mov 29 13,.mov 30 12]) (block [.mov 29 12,.mov 30 13]),
    ⟨?_,rfl,rfl,rfl⟩,?_,?_⟩
  · intro k m;simp only [after,act];repeat rw [set_ne _ _ (by omega)]
  · rw [ite_eq_right p];exact b
  rw [ite_eq_right p];exact a

theorem rodRun (sc:Scalars P) (u:Input F P)
    (p:x.index 25=i) (l:x.index i=S) (a:49≤i) (b:49≤S)
    (m:x.index (S+3)=M) (h:49≤M) (f:x.index S=j) (g:x.index (S+1)=k)
    (small:j<N) :
    ∃y,Runs sc u rod x y (4*N+16) ∧ Soft x y ∧ y.index 10=0 ∧ y.index 28=M ∧
      y.index 29=(if x.index (M+j)=0 then j else k) ∧
      y.index 30=(if x.index (M+j)=0 then k else j) := by
  obtain ⟨v,r,e,z,c,d,u₀⟩:=peekRun sc u p l a b
  rw [m] at u₀
  rw [f] at c
  rw [g] at d
  obtain ⟨w,s,p₁,k₁⟩:=fetchRun sc u v 14 28 12 (by decide) (by decide) (by decide)
    (by rw [u₀];exact h) (by decide)
  rw [c] at s
  rw [c,u₀,e.same _ (by unfold fixed;omega)] at k₁
  obtain ⟨y,t,p₂,bd,tp⟩:=orderRun sc u ((p₁.same 10 (by decide) (by decide)).trans z)
    ((p₁.same 12 (by decide) (by decide)).trans c)
    ((p₁.same 13 (by decide) (by decide)).trans d) k₁
  have same (j) (q:j<11∨j=28∨fixed j) (away:j≠29) (off:j≠30) : y.index j=v.index j:=by
    unfold fixed at q
    exact (p₂.same _ (by omega)).trans (p₁.same _ (by omega) (by omega))
  refine ⟨_,((r.seq s).seq t).mono (by omega),e.trans ⟨?_,p₂.val.trans p₁.val,
    p₂.field.trans p₁.field,p₂.res.trans p₁.res⟩,(same _ (.inl (by decide)) (by decide) (by decide)).trans z,
    (same _ (.inr (.inl rfl)) (by decide) (by decide)).trans u₀,bd,tp⟩
  intro j e
  exact same _ (.inr (.inr e)) (by unfold fixed at e;omega) (by unfold fixed at e;omega)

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


def linkOps:List Atom := [.mov 14 20,.inc 14,.mov 15 29,.inc 15]
def writeOps:List Atom := [.save 12 14,.save 13 15]
def join := ((offset 12 26 29 1 ;;ₚ offset 13 26 20 1) ;;ₚ block linkOps) ;;ₚ block writeOps

theorem writeRun (sc:Scalars P) (u:Input F P)
    (l:x.index 12=U+i) (m:x.index 13=U+j) (a:x.index 14=j+1) (b:x.index 15=i+1)
    (hi:49≤U) (ne:i≠j) :
    ∃y,Runs sc u (block writeOps) x y 2 ∧
      (∀k,k≠U+i→k≠U+j→y.index k=x.index k) ∧ y.value=x.value ∧ y.field=x.field ∧
      y.result=x.result ∧ ∀k,y.index (U+k)=if k=i then j+1 else if k=j then i+1 else x.index (U+k) := by
  let v:=setI x (U+i) (j+1)
  let z:=setI v (U+j) (i+1)
  have comp:Runs sc u (block writeOps) x z 2:=by
    have g:=straight sc u x writeOps
    simp only [writeOps,after,act,l,a] at g
    rw [set_ne _ _ (by omega : (13:Nat)≠U+i),set_ne _ _ (by omega : (15:Nat)≠U+i),m,b] at g
    exact g
  exact ⟨_,comp,fun k p q=>(set_ne _ _ q).trans (set_ne _ _ p),rfl,rfl,rfl,by
    intro k
    by_cases e:k=i
    · rw [ite_eq_left e,e]
      exact (set_ne _ _ (by omega)).trans (set_eq _ _ _)
    rw [ite_eq_right e]
    by_cases h:k=j
    · rw [ite_eq_left h,h];exact set_eq _ _ _
    rw [ite_eq_right h];exact (set_ne _ _ (by omega)).trans (set_ne _ _ (by omega))⟩

theorem joinRun (sc:Scalars P) (u:Input F P) (d:x.index 26=U) (l:x.index 29=i)
    (m:x.index 20=j) (hi:49≤U) (ni:i<N) (nj:j<N) (ne:i≠j) :
    ∃y,Runs sc u join x y (8*N+12) ∧ Keep x y 10 15 U (U+N) ∧
      ∀k,y.index (U+k)=if k=i then j+1 else if k=j then i+1 else x.index (U+k) := by
  obtain ⟨b,g,f,h⟩:=offsetRun sc u x 12 26 29 1 (by decide) (by decide) (by decide)
  rw [l] at g
  rw [d,l,Nat.mul_one] at h
  obtain ⟨z,r,p,e⟩:=offsetRun sc u b 13 26 20 1 (by decide) (by decide) (by decide)
  rw [f.same 20 (by decide) (by decide),m] at r
  rw [f.same 26 (by decide) (by decide),d,f.same 20 (by decide) (by decide),m,Nat.mul_one] at e
  let w:=after sc z linkOps
  have same (k) (a:k<10∨15<k):w.index k=x.index k:=by
    unfold w
    simp only [linkOps,after,act]
    repeat rw [set_ne _ _ (by omega)]
    exact (p.same _ (by omega) (by omega)).trans (f.same _ (by omega) (by omega))
  have loc:w.index 12=U+i:=(p.same 12 (by decide) (by decide)).trans h
  have a:w.index 14=j+1:=by
    change z.index 20+1=_
    rw [p.same 20 (by decide) (by decide),f.same 20 (by decide) (by decide),m]
  have bb:w.index 15=i+1:=by
    change z.index 29+1=_
    rw [p.same 29 (by decide) (by decide),f.same 29 (by decide) (by decide),l]
  obtain ⟨y,s,g₁,v₁,t₁,e₁,q⟩:=writeRun sc u loc e a bb hi ne
  refine ⟨_,(((g.seq r).seq (straight sc u z linkOps)).seq s).mono
    (by change _+4+2≤_;omega),⟨?_,t₁.trans (p.field.trans f.field),
      v₁.trans (p.val.trans f.val),e₁.trans (p.res.trans f.res)⟩,?_⟩
  · intro k l h
    exact (g₁ _ (by omega) (by omega)).trans (same _ l)
  intro k
  rw [q,same _ (by omega)]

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

def attach := (rod ;;ₚ fetch 31 40 29) ;;ₚ fetch 14 41 29

theorem attachRun (sc:Scalars P) (u:Input F P)
    (p:x.index 25=i) (l:x.index i=S) (a:49≤i) (b:49≤S)
    (m:x.index (S+3)=M) (h:49≤M)
    (small:x.index S<N) (base:x.index 40=H) (bits:x.index 41=B)
    (hh:49≤H) (bb:49≤B)
    (r:(if x.index (M+x.index S)=0 then x.index S else x.index (S+1))=j)
    (s:(if x.index (M+x.index S)=0 then x.index (S+1) else x.index S)=k)
    (sz:j<N) :
    ∃y,Runs sc u attach x y (12*N+24) ∧ Soft x y ∧ y.index 10=0 ∧
      y.index 28=M ∧ y.index 29=j ∧ y.index 30=k ∧ y.index 31=x.index (H+j) ∧
      y.index 14=x.index (B+j) := by
  obtain ⟨v,e,f,q,l₀,r₀,s₀⟩:=rodRun sc u p l a b m h rfl rfl small
  rw [r] at r₀
  rw [s] at s₀
  have h₀: v.index 40=H:=(f.same _ (by unfold fixed;omega)).trans base
  obtain ⟨w,g,d,a₀⟩:=fetchRun sc u v 31 40 29 (by decide) (by decide) (by decide)
    (by rw [h₀];exact hh) (by decide)
  rw [r₀] at g
  rw [r₀,h₀,f.same _ (by unfold fixed;omega)] at a₀
  have l₁:w.index 41=B:=(d.same _ (by decide) (by decide)).trans
    ((f.same _ (by unfold fixed;omega)).trans bits)
  obtain ⟨y,t,o,bt⟩:=fetchRun sc u w 14 41 29 (by decide) (by decide) (by decide)
    (by rw [l₁];exact bb) (by decide)
  rw [d.same 29 (by decide) (by decide),r₀] at t
  rw [d.same 29 (by decide) (by decide),r₀,l₁,d.same _ (by omega) (by omega),
    f.same _ (by unfold fixed;omega)] at bt
  have eq (i) (m:i≠11) (n:i≠14) (j:i≠31) : y.index i=v.index i:=
    (o.same _ (by omega) (by omega)).trans (d.same _ (by omega) (by omega))
  exact ⟨_,((e.seq g).seq t).mono (by omega),f.trans ⟨fun i u=>eq i
     (by unfold fixed at u;omega) (by unfold fixed at u;omega) (by unfold fixed at u;omega),
    o.val.trans d.val,o.field.trans d.field,o.res.trans d.res⟩,
    (eq _ (by decide) (by decide) (by decide)).trans q,
    (eq _ (by decide) (by decide) (by decide)).trans l₀,
    (eq _ (by decide) (by decide) (by decide)).trans r₀,
    (eq _ (by decide) (by decide) (by decide)).trans s₀,
    (o.same _ (by decide) (by decide)).trans a₀,bt⟩

#print axioms Soft.trans
#print axioms peekRun
#print axioms orderRun
#print axioms rodRun
#print axioms writeRun
#print axioms joinRun
#print axioms attachRun
end PortDoorExec
