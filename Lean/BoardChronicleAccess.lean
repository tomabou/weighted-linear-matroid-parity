import BoardChronicleSide
namespace PortUnary
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortChart.Exit (Station Books)
open PortChart.Exit.Chronicle (cue command thin singleBook Active Priced Action Cash Journal)
open PortChart.Exit.Sweeper (Cue Realized Within)
open PortChart.Exit.Sweeper.Driver (fork tag selected shut shutHold)
open PortBill (physical lines)
open FiveBound (width)
open PortScanArena (lift liftRun)
open PortPivotBook (held)
open PortPrefix (size Extends)
open PortEpoch (Account)
open PortClip (Live Returned)
open TensorBlocks (Table)
open FiveStore (Store)
open ForestLine.Executable (Frontline)
open BoardCalendar (Sample)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc:Scalars P} {t:Table} {x y:Ctrl F P} {a b i j:Nat}
  {s:Frontline F P} {w:Books P} {e:Cue} {old post:Store F}
  {V:PortPrefix.Book F P} {rank rem:Nat} {d d':PortLedger.Record} {label:Nat→Nat}
  {pts:List (Sample F P)}
local notation "op" => cue s.desk (command s i j)

local notation "future" => singleBook V s i j
open ParityPrice ParityGuard ParityUnits ParitySenderTrack
open ForestLine.Executable (Desk Cutout)
variable {m:Desk F P} {c:Cutout} {R N T n r l k:Nat}

open PortChart.Replay (Untouched jumped hop hopRun)
open PortArm (Directory slot owner pointer)
open PortArm.Donor (Tagged bank)
open PortRoster.Stem (encode)
open ForestLine.Executable.Desk (Response)
open PortChart.Exit.Chronicle (send)
variable {o:Response} {mark:Nat→Option Nat} {z:Ctrl F P} {B C:Nat}
set_option linter.unusedSimpArgs false


def mode (s:Frontline F P) (i j:Nat) : Response :=
  match s.mark (s.desk.s.g.block i) with
  | none => .fuse
  | some d => if d=i then .swing i j else .scrub i j

def table (s:Frontline F P) (i j:Nat) :=
  if s.desk.s.prev (s.desk.s.g.block j)=some i then mode s j i
  else if s.desk.s.prev (s.desk.s.g.block i)=some j then mode s i j
  else .fuse

theorem commandEq (live:s.desk.LiveState sc) (hit:s.desk.meet=some (i,j))
    (same:s.desk.ancestorAt i=s.desk.ancestorAt j) :
    command s i j=table s i j := by
  have f:=live.forkRead hit same
  obtain ⟨_,mi,mj⟩:=(live.found hit).1
  unfold command Desk.route
  split
  next one =>
    rcases f.unaryEnds one with ⟨e,pr⟩|⟨e,pr⟩
    · rw [e] at pr
      have pj:s.desk.s.prev (s.desk.s.g.block i)=some j:=pr
      have pi:s.desk.s.prev (s.desk.s.g.block j)≠some i:=by
        intro back
        have a:=(live.book.parent _ _ mi pj).2.1
        have b:=(live.book.parent _ _ mj back).2.1
        omega
      simp only [Desk.sendBack,e,pj,table,ite_eq_right pi,↓reduceIte,Option.getD_some,mode]
      cases s.mark (s.desk.s.g.block i) <;> rfl
    rw [e] at pr
    have pj:s.desk.s.prev (s.desk.s.g.block j)=some i:=pr
    simp only [Desk.sendBack,e,pj,table,↓reduceIte,Option.getD_some,mode]
    cases s.mark (s.desk.s.g.block j) <;> rfl
  next other =>
    have off:¬(s.desk.s.prev (s.desk.s.g.block i)=some j ∨
        s.desk.s.prev (s.desk.s.g.block j)=some i):=mt (unaryIff f).mpr other
    simp only [table,ite_eq_right (fun a=>off (.inr a)),ite_eq_right (fun a=>off (.inl a))]

theorem tagEq (h:Station sc u s w) (mi:s.desk.s.g.role i=.plus)
    (pr:s.desk.s.prev (s.desk.s.g.block i)=some j) (edge:ForestLine.Touch s.desk.shelf.M j i) :
    s.desk.s.g.pos (s.desk.s.entry i)=s.desk.s.g.pos i := by
  have v:=h.armed.ready.live
  have o:=h.armed.ready.side
  have q:ForestLine.Touch s.desk.shelf.M j (s.desk.s.entry i):=v.links _ _ mi pr
  rcases q with x|x <;> rcases edge with y|y
  · exact (o.2 _ (v.sparse.2 _ _ x).2).trans (o.2 _ (v.sparse.2 _ _ y).2).symm
  · exact False.elim (Bool.false_ne_true ((o.2 _ (v.sparse.2 _ _ y).2).symm.trans
      (o.1 _ (v.sparse.2 _ _ x).1)))
  · exact False.elim (Bool.false_ne_true ((o.2 _ (v.sparse.2 _ _ x).2).symm.trans
      (o.1 _ (v.sparse.2 _ _ y).1)))
  exact (o.1 _ (v.sparse.2 _ _ x).1).trans (o.1 _ (v.sparse.2 _ _ y).1).symm

def Screen (x:Ctrl F P) (m:Desk F P) (resp:Response) : Prop :=
  (x.index 25=0 ↔ resp=.fuse) ∧ (resp≠.fuse→Prepared x (cue m resp))

abbrev Quiet (x y:Ctrl F P) := Untouched x y 10 26
theorem Quiet.trans (h:Quiet x y) (g:Quiet y z) : Quiet x z :=
  ⟨fun _ m=>(g.same _ m).trans (h.same _ m),g.field.trans h.field,g.val.trans h.val,g.res.trans h.res⟩

theorem Quiet.keep (h:Quiet x y) (low:26<T) (n:T≤i) : y.index i=x.index i :=
  h.same i (by omega)

theorem Quiet.buf (h:Quiet x y) (start:Live t u old x) :
    Live t u old y ∧ Returned t u old x y := by
  have hold:StencilQuiet.Hold (tape x) (tape y):=by
    refine ⟨fun k k₀=>h.same k (by unfold StencilQuiet.Fixed at k₀;omega),?_⟩
    intro i _ _
    exact congrFun h.field i
  have p:=StencilShearOne.low start hold
  exact ⟨p.1,p.1,p.2,h.val,h.res⟩

def locate := block [.mov 15 12,.mov 16 12] ;;ₚ hop 15 106 2 ;;ₚ hop 16 107 2

theorem locateRun (sc:Scalars P) (u:Input F P) (base:x.index 12=T)
    (pair:(x.index 106,x.index 107)=(i,j)) (mi:i<N) (mj:j<N) :
    ∃y,Runs sc u locate x y (10*N+6) ∧ Quiet x y ∧ y.index 12=T ∧
      y.index 15=slot T i ∧ y.index 16=slot T j := by
  obtain ⟨li,lj⟩:=Prod.mk.inj pair
  let v:=after sc x [.mov 15 12,.mov 16 12]
  have p:Runs sc u (block [.mov 15 12,.mov 16 12]) x v 2:=straight sc u _ _
  have e:=hopRun sc u v 15 106 2 (by decide) (by decide) (by decide)
  rw [show v.index 106=i by simp [v,after,act,setI,put,li]] at e
  let b:=jumped v 15 2 i
  have f:=hopRun sc u b 16 107 2 (by decide) (by decide) (by decide)
  rw [show b.index 107=j by simp [b,v,jumped,after,act,setI,put,lj]] at f
  let y:=jumped b 16 2 j
  refine ⟨y,(p.seq (e.seq f)).mono (by omega),⟨?_,rfl,rfl,rfl⟩,?_,?_,?_⟩
  · intro k k₀
    simp only [y,b,v,jumped,after,act]
    repeat rw [set_ne _ _ (by omega)]
  all_goals simp [y,b,v,jumped,after,act,setI,put,slot,base,Nat.mul_comm]


#print axioms commandEq
#print axioms tagEq
#print axioms locateRun
end PortUnary
