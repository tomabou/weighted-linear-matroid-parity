import PortOwnerTurn
import BoardChronicleDriven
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
open PortOwnerView.Arm (Stated data)
open BoardWalk (Legs)
open ParityPrice (Lex)
open Schur (Cleared retireRoster parent gate)
open PortRoster (Shows)
open RebuildRetire (retired)
open ForestLine (Touch)
variable {A B G H I Z:Nat} {xs:Legs}

structure Switched (t:Table) (u:Input F P) (R:Nat) (s₁:FiveStore.Store F) (x z:Ctrl F P)
    (w:Books P) (k:Nat) (rr:Roster) : Prop where
  via : ∃y,Driven t u R s₁ x y w k ∧ Cleared t u s₁ (retireRoster rr (w.link k).1 (w.link k).2) y z

theorem Switched.kept (h:Switched t u R s₁ x z w k rr) :
    ∀i∈hints,z.index i=x.index i := by
  obtain ⟨y,b,c⟩:=h.via
  intro i mi
  have m : 30≤i ∧ i≤42 ∧ i≠36:=by
    simp only [hints,List.mem_cons,List.not_mem_nil,or_false] at mi;omega
  have r:=PortRoster.bounds t u
  exact (c.keep _ (by omega) (.inl (by omega))).trans (b.clues _ mi)

theorem Switched.high (h:Switched t u R s₁ x z w k rr)
    (ar:Arena t u R x) {i:Nat} (l:locker R (physical u.n)+10≤i) (m:i<x.index (header t+1)) :
    z.index i=x.index i := by
  obtain ⟨y,b,c⟩:=h.via
  have lo:=PortFreshBank.before t u
  have hi:=ar.above
  have li:R≤i:=by unfold locker at l;omega
  have ab:archive t u.n≤i:=by unfold top at hi;omega
  have w0:extent t u+64*u.n≤i:=by unfold top PortFreshBank.base physical at hi;omega
  exact (c.safe w0).trans (b.fixed _ ab m (.inr l))

theorem Switched.stated (h:Switched t u R s₁ x z w k rr)
    (ar:Arena t u R x) (old:Stated x Z A B G H xs)
    (lo:locker R (physical u.n)+10≤Z)
    (hi:Z+(data xs).length≤x.index (header t+1)) :
    Stated z Z A B G H xs := by
  exact ⟨(h.kept _ (by decide)).trans old.left,(h.kept _ (by decide)).trans old.right,
    (h.kept _ (by decide)).trans old.stem,(h.kept _ (by decide)).trans old.gate,
    (h.kept _ (by decide)).trans old.tip,(h.kept _ (by decide)).trans old.mate,
    old.source.copy (fun _ i j=>h.high ar (Nat.le_trans lo i) (Nat.lt_of_lt_of_le j hi))⟩

theorem Switched.ready (h:Switched t u R s₁ x z w k rr) :
    Live t u s₁ z ∧ Arena t u R z ∧ Space t u z ∧
    PortRoster.Encoded t u (retireRoster rr (w.link k).1 (w.link k).2) z ∧
    z.value=x.value ∧ z.result=x.result ∧ x.index (header t+1)≤z.index (header t+1) := by
  obtain ⟨y,b,c⟩:=h.via
  have lo:=PortFreshBank.before t u
  have dims:=PortRoster.bounds t u
  have eq:z.index (header t+1)=y.index (header t+1):=c.keep _ (by omega) (.inl (by omega))
  have first:archive t u.n+6≤extent t u:=by
    have m:=(PortRoster.regions t u).manifest
    have p:=(PortRoster.regions t u).flags
    omega
  have frame:Space t u z:=by
    refine ⟨c.layout,(c.keep _ (by omega) (.inl (by omega))).trans b.space.rank,?_,
      b.space.even,b.space.legal⟩
    rw [eq];exact b.space.high
  exact ⟨c.live,c.arena b.arena,frame,c.roster,c.val.trans b.value,c.res.trans b.result,
    eq.symm ▸ b.base⟩

def pulseCmd (a:Recipe .rect (2*K) (4*K+1)) := drive a ;;ₚ Schur.clearRead a.tab
def pulseFee (a:Recipe .rect (2*K) (4*K+1)) (n j:Nat) := driveFee a n j + Schur.clearFee a.tab n

theorem pulseRun (a:Recipe .rect (2*K) (4*K+1))
    (st:Station sc u X w) (mk:k∈w.cs) (pay:w.falling X.desk X.mark k=true) (cab:Cabinet X w)
    (δ:Lex P)
    (old:Realized X s) (roster:Shows (physical u.n) rr false X.desk.shelf.rows X.desk.shelf.cols)
    (bd:∀i∈X.desk.shelf.axes,i<physical u.n)
    (buf:Live a.tab u s x) (sp:Space a.tab u x) (ar:Arena a.tab u R x)
    (en:PortRoster.Encoded a.tab u rr x)
    (inputs:x.index 42=mark u.n R)
    (pointer:x.index (zeroCell R (physical u.n))=S)
    (tag:PortGauge.Trim.Yard.Files.Saved x (physical u.n) S M T U (w.tick X.desk X.mark δ) k q)
    (lc:128≤S) (lm:128≤M) (ptr:x.index 32=parent X w k) (outside:x.index 33=gate X w k) :
    ∃z s₁ j,Runs sc u (pulseCmd a) x z (pulseFee a u.n j) ∧
       Trail u.n s (w.link k).1 (w.link k).2 (w.stalk k) s₁ j ∧ Switched a.tab u R s₁ x z w k rr ∧
        (z.index 36≠0 ↔ Touch (retired (st.shiftBoard δ) k mk).M (parent X w k) (gate X w k)) := by
  have data₀ : PortGauge.Trim.Yard.Files.Saved x (physical u.n) S M T U
      {w with q:=(w.tick X.desk X.mark δ).q} k q :=
    ⟨tag.first,tag.second,tag.name,tag.mask,tag.history,tag.vertex,tag.left,tag.right,tag.fee,tag.bits⟩
  obtain ⟨y,s₁,j,drive,trail,b⟩:=driveRunWith (w.tick X.desk X.mark δ).q a st mk cab old bd buf sp ar
    inputs pointer data₀ lc lm
  obtain ⟨z,go,c,seen⟩:=trail.clear st mk pay cab old roster bd b.live b.space.toLayout
    (b.encoded ar en) b.row b.col ((b.clues _ (by decide)).trans ptr)
    ((b.clues _ (by decide)).trans outside) δ
  exact ⟨z,s₁,j,drive.seq go,trail,⟨y,b,c⟩,seen⟩

#print axioms Switched.stated
#print axioms Switched.ready
#print axioms pulseRun
end PortEpoch.Physical.Door
