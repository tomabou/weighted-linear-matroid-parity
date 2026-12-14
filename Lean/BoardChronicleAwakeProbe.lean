import BoardChronicleAwakeVault
import PortReplayAt
import PortSplitPC
namespace PortUnary.Signed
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
open ForestLine.Executable (Book)
open PortArm (limit)
set_option linter.unusedSimpArgs false
variable {book:Book P}

open PortScanArena (Arena Protected)
open StencilPort (header)
open PortFreshBank (Space)
local notation "T₀" => PortScanArena.mark u.n R
local notation "N₀" => physical u.n
local notation "futureLine" => s.fuseAt i j a b

open PortOwnerView (AwakeView reshape)
variable {p₀:Desk F P} {ms:Nat→Option Nat}
local notation "image" => (Frontline.mk p₀ ms s.pool)
open PortRole (Words)
open PortSeat (Hooks handle depot)
open PortGauge.Trim.Yard (vault)
open PortRefresh (Plan)
open PortRoster (Roster)
open PortChart.Exit (Mirror Library)
open PortChart.Exit.Reopen (bud)
variable {routes:Nat→List Nat} {storage:Nat→Nat→List Nat} {rr:Roster}
local notation "hold" => (x.index (R+298*physical u.n)=vault u.n R)
open PortController (step join program)
open PortSplitPC (chunk)
variable {fuse res v:Nat} {full start:Program}

/-- The host has no literal natural-register zero test.
Writing scratch 27 is essential; register 0 is NOT trusted. -/
def probe (t:Table) := panel t ;;ₚ block [.lit 27 0]
def route (t:Table) := swingOrScrub ;;ₚ code t

/-- Unary routine precedes the branch. Thus its address is known
without solving a recursive layout equation. -/
def prefixAt (t:Table) (start:Program) (res:Nat) :=
  PortReplayAt.place (route t) start res

def programAt (t:Table) (start:Program) (fuse res:Nat) :=
  let p:=prefixAt t start res
  p ++ chunk (addr p) (probe t) (.le 25 27) fuse (addr start)

def Site (t:Table) (full start:Program) (fuse res:Nat) :=
  ∃tail,full=programAt t start fuse res++tail

theorem Site.graft (s:Site t full start fuse res) :
    PortReplayAt.Installed full (route t) start res := by
  obtain ⟨tail,h⟩:=s
  unfold programAt prefixAt at h
  dsimp only at h
  rw [List.append_assoc] at h
  exact ⟨_,h⟩

structure Decision (t:Table) (u:Input F P) (R:Nat) (x y:Ctrl F P)
    (s:Frontline F P) (i j:Nat) : Prop where
  quiet:Untouched x y 10 27
  atBase:y.index 12=PortScanArena.mark u.n R
  arm:Branch y (command s i j)
  mode:Screen y s.desk (command s i j)
  literal:y.index 27=0

theorem Decision.next (q:Decision t u R x y s i j) (pc:Nat) :
    Decision t u R x (jump y pc) s i j := by
  refine ⟨⟨q.quiet.same,q.quiet.field,q.quiet.val,q.quiet.res⟩,
    q.atBase,?_,⟨q.mode.1,?_⟩,q.literal⟩
  · have h:=q.arm
    cases o:command s i j <;> rw [o] at h <;> exact h
  intro ne
  obtain ⟨p,v,w⟩:=q.mode.2 ne
  exact ⟨p,v,w⟩

theorem Decision.testEq (q:Decision t u R x y s i j) :
    test y (.le 25 27) ↔ command s i j=.fuse := by
  change y.index 25≤y.index 27 ↔ _
  rw [q.literal,Nat.le_zero,q.mode.1]

theorem probeRun (h:Station sc u s w) (hit:s.desk.meet=some (i,j))
    (same:s.desk.ancestorAt i=s.desk.ancestorAt j) (view:AwakeView s.desk p₀ s.mark ms)
    (p:Plan t u R x rr p₀) (tags:Tagged T₀ N₀ x ms)
    (pair:(x.index 106,x.index 107)=(i,j)) :
    ∃y,Runs sc u (probe t) x y (449*N₀+107) ∧ Decision t u R x y s i j := by
  obtain ⟨v,l,q,b,branch,mode⟩:=panelAlias h hit same view p tags pair
  let z:=after sc v [.lit 27 0]
  have run:Runs sc u (block [.lit 27 0]) v z 1:=straight sc u v _
  have fr:Untouched v z 10 27:=by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro k m
    simp only [z,after,act];rw [set_ne _ _ (by omega)]
  refine ⟨z,(l.seq run).mono (by omega),⟨fun _ m=>(fr.same _ m).trans (q.same _ m),
    fr.field.trans q.field,fr.val.trans q.val,fr.res.trans q.res⟩,?_,?_,?_,?_⟩
  · exact b
  · cases o:command s i j <;> rw [o] at branch <;> exact branch
  · refine ⟨mode.1,?_⟩
    intro ne
    obtain ⟨p,v,w⟩:=mode.2 ne
    exact ⟨⟨p.1,p.2,p.3⟩,v,w⟩
  rfl

theorem Site.check (l:Site t full start fuse res)
    (h:Runs sc u (probe t) x y v) (pc:x.pc=addr (prefixAt t start res))
    (target:Nat) (yt:test y (.le 25 27)→target=fuse)
    (nt:¬test y (.le 25 27)→target=addr start) :
    ∃i,Segment (step full sc u) x (jump y target) i ∧ i≤v+2 := by
  obtain ⟨rest,rfl⟩:=l
  let p:=prefixAt t start res
  let d : Check := .le 25 27
  let c := probe t
  let f := program p
  have len : f.length=addr p := by unfold f;rw [progEq,List.length_append];rfl
  have eq : program (programAt t start fuse res ++ rest)=
      f ++ c.emit (addr p) ++ d.op fuse::Inst.jump (addr start)::rest := by
    unfold f
    rw [progEq,progEq p]
    simp only [programAt,p,chunk,d,c,List.append_assoc,List.cons_append,List.nil_append]
  obtain ⟨i,lim,e⟩:=h f (d.op fuse::Inst.jump (addr start)::rest)
  rw [len,show jump x (addr p)=x from by unfold p;rw [←pc];rfl] at e
  let g := f ++ c.emit (addr p)
  have endAt : g.length=addr p+c.size := by
    unfold g
    rw [List.length_append,len,Cmd.length]
  classical
  by_cases b : test y d
  · have pt := branchT sc u b g (Inst.jump (addr start)::rest) fuse
    rw [endAt] at pt
    exact ⟨_,by rw [PortController.step,eq,yt b];exact join e (.go pt (.stay _)),by omega⟩
  have pt := branchF sc u b g (Inst.jump (addr start)::rest) fuse
  have z := jumpTo sc u y (g++[d.op fuse]) rest (addr start)
  rw [List.length_append,List.length_singleton,List.append_assoc,List.cons_append,List.nil_append] at z
  rw [endAt] at pt z
  exact ⟨_,by rw [PortController.step,eq,nt b];exact join e (.go pt (.go z (.stay _))),by omega⟩

#print axioms Site.graft
#print axioms Decision.next
#print axioms probeRun
#print axioms Site.check
end PortUnary.Signed
