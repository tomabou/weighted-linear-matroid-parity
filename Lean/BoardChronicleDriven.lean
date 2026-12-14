import BoardChronicleRelease
import PortChartReleaseClear
namespace PortEpoch.Physical.Door
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Replay (Untouched)
open PortScanArena (Arena)
open PortFreshBank (Space)
open TensorBlocks (Table)
open StencilPort (header)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {F P:Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {u:Input F P} {x y z:Ctrl F P} {t:Table} {N R p:Nat} {ks:List Nat}
    {s:FiveStore.Store F}

open PortScrub (atRun atStep)
open PortScanArena (limit mark Protected)
open PortClip (Live)
open PortFreshBank (top)
variable {j d r c K:Nat} {s₁:FiveStore.Store F}
open RollKernel (Recipe)
open FiveStore (eval)
open Schur (Issued Trail)
open StencilPivotCursor (Stable key)
open StencilStartup (directory)
open PortChart (tape)
open PortChart.Exit (Books)
open PortGauge.Trim.Yard.Files (zeroCell)
open Reader.Bit (release readRelease qblock)
open Reader (Quiet)
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] {M S T U k q:Nat} {w:Books P}
open PortChart.Exit (Station Cabinet)
open PortChart.Exit.Sweeper (Realized)
open ForestLine.Executable (Frontline)
open PortRoster (Encoded Roster)
variable {X : Frontline F P} {rr:Roster} {sc:Scalars P}

theorem Checked.protectedAt (h:Checked x y w k) (t:Table) (u:Input F P) (R:Nat) :
    Protected t u R x y := by
  have lo:=PortFreshBank.before t u
  exact ⟨fun i c _ _=>h.quiet.same _ (by omega),fun _ _=>congrFun h.quiet.field _,
    fun _ _ _=>congrFun h.quiet.vals _,h.quiet.res⟩

def drive (a:Recipe .rect (2*K) (4*K+1)) := control ;;ₚ dockCmd a
def driveFee (a:Recipe .rect (2*K) (4*K+1)) (n j:Nat) := controlFee n+dockFee a n j

structure Driven (t:Table) (u:Input F P) (R:Nat) (s₁:FiveStore.Store F) (x y:Ctrl F P)
    (w:Books P) (k:Nat) : Prop where
  live : Live t u s₁ y
  arena : Arena t u R y
  space : Space t u y
  clues : ∀i∈hints,y.index i=x.index i
  row : y.index 22=(w.link k).1
  col : y.index 23=(w.link k).2
  bud : y.index 24=w.stalk k
  fixed : ∀i,archive t u.n≤i→i<x.index (header t+1)→inRange u R i→y.index i=x.index i
  field : ∀i,RollRoute.reserve t≤i→i<x.index (header t+1)→y.field i=x.field i
  value : y.value=x.value
  result : y.result=x.result
  base : x.index (header t+1)≤y.index (header t+1)

theorem Driven.encoded (h:Driven t u R s₁ x y w k) (ar:Arena t u R x)
    (en:PortRoster.Encoded t u rr x) : PortRoster.Encoded t u rr y := by
  have lo:=PortFreshBank.before t u
  have hi:=ar.above
  have safe:=ar.safe
  intro i m
  rw [h.fixed _ _ _ _]
  · exact en i m
  · have m:=(PortRoster.regions t u).manifest; have p:=(PortRoster.regions t u).flags;have q:=PortRoster.bounds t u;omega
  · unfold top PortFreshBank.base physical at hi
    unfold limit physical at safe
    omega
  · left;unfold locker
    unfold top PortFreshBank.base physical at hi;omega

theorem driveRunWith (fees:Nat→ParityPrice.Lex P) (a:Recipe .rect (2*K) (4*K+1))
    (st:Station sc u X w) (mk:k∈w.cs) (cab:Cabinet X w)
    (old:Realized X s) (bd:∀i∈X.desk.shelf.axes,i<physical u.n)
    (buf:Live a.tab u s x) (sp:Space a.tab u x) (ar:Arena a.tab u R x)
    (inputs:x.index 42=mark u.n R)
    (pointer:x.index (zeroCell R (physical u.n))=S)
    (data:PortGauge.Trim.Yard.Files.Saved x (physical u.n) S M T U {w with q:=fees} k q)
    (lc:128≤S) (lm:128≤M) :
    ∃y s₁ j,Runs sc u (drive a) x y (driveFee a u.n j) ∧
       Trail u.n s (w.link k).1 (w.link k).2 (w.stalk k) s₁ j ∧ Driven a.tab u R s₁ x y w k := by
  obtain ⟨hd,hr⟩:=Schur.links st mk
  have l:=bd _ (List.mem_append.mpr (.inl hd))
  have r:=bd _ (List.mem_append.mpr (.inr hr))
  have c:w.stalk k<physical u.n:=by unfold Books.stalk;split<;>assumption
  have lo:=PortFreshBank.before a.tab u
  have hi:=ar.above
  have pos:=Nat.lt_of_lt_of_le sp.legal.1 sp.legal.2
  have large:128≤R:=by have b:=PortRoster.bounds a.tab u;unfold top PortFreshBank.base physical at hi;omega
  obtain ⟨z,run,h⟩:=checked sc u buf.live.factors.dim inputs large pointer data lc lm l
  have keep:=h.protectedAt a.tab u R
  have port:=keep.buffer ar buf
  have ez:z.index (header a.tab+1)=x.index (header a.tab+1):=h.quiet.same _ (by omega)
  have space:=moved port sp (Nat.le_of_eq ez.symm) (fun _ m _=>h.quiet.same _ (by omega))
  obtain ⟨y,s₁,j,dock,trail,post⟩:=dockRun a sc port space (keep.arena ar)
    h.row h.col h.owner l r c (Schur.hit (w:=w) st cab mk old)
  refine ⟨_,_,_,run.seq dock,trail,post.live,post.arena,post.space,?_,
    (post.saved _ (by decide)).trans h.row,(post.saved _ (by decide)).trans h.col,
    (post.saved _ (by decide)).trans h.owner,?_,?_,post.value.trans h.quiet.vals,
    post.result.trans h.quiet.res,ez ▸ post.base⟩
  · intro i mi
    have sub:∀i∈hints,i∈keepers:=by decide
    exact (post.saved _ (sub i mi)).trans (h.clues _ mi)
  · intro i l m free
    exact (post.fixed _ l (by omega) free).trans (h.quiet.same _ (by omega))
  · intro i l m
    exact (post.field _ l (by omega)).trans (congrFun h.quiet.field _)
theorem driveRun (a:Recipe .rect (2*K) (4*K+1))
    (st:Station sc u X w) (mk:k∈w.cs) (cab:Cabinet X w)
    (old:Realized X s) (bd:∀i∈X.desk.shelf.axes,i<physical u.n)
    (buf:Live a.tab u s x) (sp:Space a.tab u x) (ar:Arena a.tab u R x)
    (inputs:x.index 42=mark u.n R)
    (pointer:x.index (zeroCell R (physical u.n))=S)
    (data:PortGauge.Trim.Yard.Files.Saved x (physical u.n) S M T U w k q)
    (lc:128≤S) (lm:128≤M) :
    ∃y s₁ j,Runs sc u (drive a) x y (driveFee a u.n j) ∧
       Trail u.n s (w.link k).1 (w.link k).2 (w.stalk k) s₁ j ∧ Driven a.tab u R s₁ x y w k :=
  driveRunWith w.q a st mk cab old bd buf sp ar inputs pointer data lc lm

#print axioms driveRunWith
#print axioms Driven.encoded
#print axioms driveRun
end PortEpoch.Physical.Door
