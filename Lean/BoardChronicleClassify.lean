import BoardChronicleLabel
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

def fallback := check 15 ;;ₚ equal 14 16 (stage 106 107 2) (block [.lit 25 0])
def classify := locate ;;ₚ check 16 ;;ₚ equal 14 15 (stage 107 106 0) fallback

theorem verified (h:Station sc u s w) (hit:s.desk.meet=some (i,j))
    (same:s.desk.ancestorAt i=s.desk.ancestorAt j) (d:Directory T N x s.desk.s)
    (t:Tagged T N x s.mark) (low:26<T) (base:x.index 12=T) (dim:x.index 1=N)
    (pair:(x.index 106,x.index 107)=(i,j)) (mi:i<N) (mj:j<N) :
    ∃y,Runs sc u classify x y (25*N+40) ∧ Quiet x y ∧ y.index 12=T ∧ Branch y (command s i j) ∧ Screen y s.desk (command s i j) := by
  have v:=h.armed.ready.live
  obtain ⟨r,c⟩:=rowFirst v hit
  obtain ⟨⟨_,si,sj⟩,_,edge⟩:=v.found hit
  obtain ⟨li,lj⟩:=Prod.mk.inj pair
  rw [commandEq v hit same]
  obtain ⟨y,p,q,b,pi,pj⟩:=locateRun sc u base pair mi mj
  obtain ⟨z,l,k,bt,ai,aj,addr,ptr⟩:=
    checkRun (m:=s.desk) sc u (Quiet.directory (m:=s.desk) q low d) low pj mj
  rw [pi] at ai
  rw [pj] at aj
  rw [b] at bt
  have rest:=q.trans k
  have mid: z.index 1=N:=(rest.same 1 (by decide)).trans dim
  have zi:z.index 106=i:=(rest.same 106 (by decide)).trans li
  have zj:z.index 107=j:=(rest.same 107 (by decide)).trans lj
  have dd:=Quiet.directory (m:=s.desk) rest low d
  have tt:=rest.tagged low t
  unfold table
  by_cases left:s.desk.s.prev (s.desk.s.g.block j)=some i
  · have eq:z.index 14=z.index 15:=by rw [ptr,ai,pointerEq low,left]
    have pos:0=shade (s.desk.s.g.pos j):=by rw [h.armed.ready.side.1 _ r];rfl
    obtain ⟨z',e,qq,bt',o⟩:=stageRun (s:=s) (R:=106) (C:=107) sc u dd tt low bt mid mj addr
      (by decide) (by decide) zj zi pos (tagEq h sj left edge)
    rw [ite_eq_left left]
    exact ⟨_,(p.seq (l.seq (Runs.eq eq e fallback))).mono (by omega),rest.trans qq,bt',o⟩
  have ne:z.index 14≠z.index 15:=by rw [ptr,ai];exact mt (pointerEq low _).mp left
  rw [ite_eq_right left]
  obtain ⟨o,f,rst,bc,_,ac,adr,lnk⟩:=checkRun (m:=s.desk) sc u dd low ai mi
  rw [aj] at ac
  rw [bt] at bc
  by_cases right:s.desk.s.prev (s.desk.s.g.block i)=some j
  · have eq:o.index 14=o.index 16:=by rw [lnk,ac,pointerEq low,right]
    have pos:2=shade (s.desk.s.g.pos i):=by rw [h.armed.ready.side.2 _ c];rfl
    obtain ⟨z',e,qq,bt',o'⟩:=stageRun (s:=s) (R:=107) (C:=106) sc u
      (Quiet.directory (m:=s.desk) rst low dd) (rst.tagged low tt) low bc
      ((rst.same 1 (by decide)).trans mid) mi adr (by decide) (by decide)
      ((rst.same 106 (by decide)).trans zi) ((rst.same 107 (by decide)).trans zj)
      pos (tagEq h si right edge.symm)
    rw [ite_eq_left right]
    have r':Runs sc u fallback z z' (3+(15*N+20+2)):=f.seq (Runs.eq eq e _)
    exact ⟨_,(p.seq (l.seq (Runs.ne ne r' _))).mono (by omega),rest.trans (rst.trans qq),bt',o'⟩
  have neq:o.index 14≠o.index 16:=by rw [lnk,ac];exact mt (pointerEq low _).mp right
  rw [ite_eq_right right]
  let z':=after sc o [.lit 25 0]
  have r':Runs sc u (block [.lit 25 0]) o z' 1:=straight sc u _ _
  have qq:Quiet o z':=by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro k h
    simp only [z',after,act];rw [set_ne _ _ (by omega)]
  have last:Runs sc u fallback z z' (3+(1+3)):=f.seq (Runs.ne neq r' _)
  exact ⟨_,(p.seq (l.seq (Runs.ne ne last _))).mono (by omega),rest.trans (rst.trans qq),
    bc,True.intro,by simp [Screen,z',after,act,setI,put]⟩


theorem classified (h:Station sc u s w) (hit:s.desk.meet=some (i,j))
    (same:s.desk.ancestorAt i=s.desk.ancestorAt j) (d:Directory T N x s.desk.s)
    (t:Tagged T N x s.mark) (low:26<T) (base:x.index 12=T) (dim:x.index 1=N)
    (pair:(x.index 106,x.index 107)=(i,j)) (mi:i<N) (mj:j<N) :
    ∃y,Runs sc u classify x y (25*N+40) ∧ Quiet x y ∧ Screen y s.desk (command s i j) := by
  obtain ⟨y,p,q,_,_,out⟩:=verified h hit same d t low base dim pair mi mj
  exact ⟨y,p,q,out⟩

#print axioms verified
#print axioms classified
end PortUnary
