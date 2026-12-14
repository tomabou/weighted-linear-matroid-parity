import PortEpochCursor
/-! Ascending both arms. Every selected block invokes one price operation
at most; each arm has at most N occupied vertices. -/

namespace PortEpoch.Physical.Reader
open Lean.Grind ParityCode ParityPrice ParityMachine
open PortChart hiding physical
open PortBill (physical)
open PeelArray (Block)
open PortChart.Exit (Harvest)
open ParityBud (ends)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P}
  {i j k r N n A B T R g q p : Nat} {L M : List Nat}

open PortChart.Replay (hop)
open PortController (grand)
open ForestLine.Executable (Desk)
open PortEpoch.Physical.Sparse
open PortArm (slot owner pointer Directory)
variable {a : Desk F P}

open PortArm.Stack (Rise journey)
def ascend := loop (.le 20 10) pass
def track (input : Nat) :=
  block [.mov 20 42] ;;ₚ hop 20 input 2 ;;ₚ ascend
def arms := track 106 ;;ₚ track 107

theorem ascendRun (v : a.LiveState sc) (h : Panel u a x N T p)
    (rise : Rise a.s N i L) (si : a.s.g.role i=.plus) (pos : x.index 20=slot T i)
    (lo : p≤x.index 23) (room : x.index 23+(L.reverse.flatMap (visit sc u a)).length≤p+N) :
    ∃ y, Runs sc u ascend x y (L.length*(46*N+34)+1) ∧
      Print x y (L.reverse.flatMap (visit sc u a)) 11 35 := by
  induction rise generalizing x with
  | @root i small eq =>
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.length_cons,List.length_nil] at room ⊢
    obtain ⟨y,r,m,d⟩:=passRun v h pos si lo room
    have low:=h.low;have top:=h.space
    have on : ¬test x (.le 20 10):=by rw [test,pos,slot,h.zero];omega
    have off : test y (.le 20 10):=by rw [test,d,eq,pointer];omega
    exact ⟨_,(Runs.again on r (Runs.stop sc u off _)).mono (by omega),m⟩
  | @next i j xs small eq _ ih =>
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,List.flatMap_cons,
      List.length_append,List.length_cons,List.length_nil,Nat.add_mul,Nat.zero_mul,Nat.one_mul] at room ⊢
    obtain ⟨y,r,m,d⟩:=passRun v h pos si lo (by omega)
    have low:=h.low;have top:=h.space
    have on : ¬test x (.le 20 10):=by rw [test,pos,slot,h.zero];omega
    rw [eq,pointer] at d
    have e:=m.endAt
    obtain ⟨z,t,b⟩:=ih (h.copy m lo (by omega)) (v.book.parent _ _ si eq).1 d
      (by omega) (by omega)
    exact ⟨_,(Runs.again on r t).mono (by omega),m.join b (by omega)⟩

theorem trackRun (v : a.LiveState sc) (h : Panel u a x N T p)
    (input : Nat) (reg : input=106 ∨ input=107) (atIx : x.index input=i)
    (si : a.s.g.role i=.plus) (lo : p≤x.index 23)
    (room : x.index 23+(armWord sc u a i).length≤p+N) :
    ∃ y, Runs sc u (track input) x y (N*(46*N+34)+5*N+4) ∧
      Print x y (armWord sc u a i) 11 35 := by
  let w:=after sc x [.mov 20 42]
  obtain ⟨y,r,e,b,f,m,g⟩:=shift sc u w 20 input 2 (by omega) (by decide) (by omega)
  have n : w.index input=i := (set_ne x (d:=20) _ (by omega)).trans atIx
  have same : Print x y [] 11 35 := by
    refine Print.empty ⟨b,f,fun _ _=>congrFun e _⟩ ?_
    intro j work
    rw [g _ (by omega) (by omega)]
    exact set_ne _ _ (by omega)
  have pos : y.index 20=slot T i := by
    rw [m,n]; change x.index 42+i*2=_
    rw [h.pointer,slot];omega
  have len : y.index 23=x.index 23 := same.endAt
  have low:=h.low;have top:=h.space
  have syl := journey v h.bound si
  obtain ⟨z,t,d⟩:=ascendRun v (h.copy same lo (by omega)) syl.rise si pos (by omega)
    (by rw [len];exact room)
  refine ⟨_,((straight sc u x [.mov 20 42]).seq (r.seq t)).mono ?_,same.join d (by omega)⟩
  have count:=Nat.mul_le_mul_right (46*N+34) syl.size
  have bound:=h.bound _ (v.live si)
  rw [n]
  change 1+(i*(2+3)+2+(_*(46*N+34)+1))≤_
  omega

variable {h : Harvest F P}
theorem armsRun (a : h.Contact sc u) (z : Panel u h.front.desk x N T p)
    (left : x.index 106=h.v) (right : x.index 107=h.z) (beg : x.index 23=p)
    (room : (hot sc u h).length≤N) :
    ∃ y, Runs sc u arms x y (2*(N*(46*N+34)+5*N+4)) ∧ Print x y (hot sc u h) 11 35 := by
  have v:=a.phase.base.armed.ready.live
  have root:=(v.found a.collision).1
  rw [hot,List.length_append] at room
  obtain ⟨y,r,m⟩:=trackRun v z 106 (.inl rfl) left root.2.1 (by omega) (by omega)
  have size:=z.low;have top:=z.space;have hi:=m.endAt
  obtain ⟨w,t,d⟩:=trackRun v (z.copy m (by omega) (by omega)) 107 (.inr rfl)
    ((m.keepLow (by omega) 107 (by decide) (by decide)).trans right) root.2.2 (by omega) (by omega)
  exact ⟨_,(r.seq t).mono (by omega),m.join d (by omega)⟩

#print axioms armsRun

end PortEpoch.Physical.Reader

