import PortScrubBuilder
import PortCuePressSweep
import PortArmStartup

/-! The physical builder is launched from the actual Circuit. All
liveness, signs, tags, dimensions and bounds are read from that state. -/
namespace PortScrub
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open TensorBlocks (Table)
open PortRoster (Roster Encoded Layout)
open PortScanArena (Arena Protected mark)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending awakening)
open BoardCalendar (Log History)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive wakeAt)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n R : Nat} {xs : List Nat} {r : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E : List Nat} {f : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}
open PortChart.Exit.Sweeper (Within Plays Cue deck order sweep Complete Present Realized doneOnce)
open PortChart.Exit.Sweeper.Driver (price program)
open PortChart.Replay (Untouched)
open PortClip (Owners Tags)
variable {ds es : List Cue} {postS : Store F}

theorem relocate :
    PortCue.JumpSweep (u:=u) (sc:=sc) (A:=A) (rs:=rs) (E:=E) t := by
  intro R d S v s x r q stock archive f w pc h
  obtain ⟨q',state,path⟩ := h.trace
  have h0 : Protected t u R x (jump x pc) :=
    ⟨fun _ _ _ _=>rfl,fun _ _=>rfl,fun _ _ _=>rfl,rfl⟩
  exact ⟨⟨q',state.keep h0 (fun _ _ _=>rfl),path⟩,h.clear,h.roles,h.names,h.ledger⟩

theorem bounded (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀) :
    Within (physical u.n) f := by
  intro i hi
  exact h.prepared.loaded.stock.high i (by rw [h.session.desk];exact hi)

theorem Surround.safe (h : Surround (physical u.n) (mark u.n R) x y)
    (wide : 128≤header t) : Protected t u R x y := by
  have l := PortScanArena.band u.n R
  refine ⟨?_,fun i _=>by rw [h.field],fun i _ _=>by rw [h.val],h.res⟩
  intro i lo _ zone
  exact h.keep _ (by omega) (by unfold stop workBase mark;omega)

theorem Surround.same (h : Surround (physical n) (mark n R) x y)
    (origin : 128≤R) : PortRole.Same n R x y := by
  intro i a b
  unfold PortRole.bank at a b
  exact h.keep _ (by omega) (by unfold workBase mark;omega)

theorem Surround.tags (h : Surround (physical u.n) (mark u.n R) x y)
    (origin : 128≤R) (s : Tags u R x f) : Tags u R y f := by
  intro i l
  refine (h.keep _ ?_ ?_).trans (s i l)
  · unfold PortArm.Donor.bank mark;omega
  unfold workBase PortArm.Donor.bank mark;omega

theorem stateRead (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (wide : 128≤header t) (old : PortRole.Words u.n R x f.desk)
    (init : Start (physical u.n) (mark u.n R) (extent t u) x) :
    ∃ y ds,Runs sc u prepare x y (137*physical u.n+27) ∧
      Surround (physical u.n) (mark u.n R) x y ∧ Sorted (physical u.n) (mark u.n R) y f ds := by
  obtain ⟨lo,hi,b⟩ := PortRole.space h.arena wide
  have dr : PortArm.Directory (mark u.n R) (physical u.n) x f.desk.s := by
    rw [←h.session.desk];exact h.owners
  have img := h.prepared.resident.all
  rw [h.session.desk] at img
  refine prepareRun h.phase.base (bounded h) init ⟨by omega,by unfold mark;omega⟩
    (by unfold mark;omega) dr h.tags img h.prepared.resident.data ?_
  intro i m
  rw [show roles (mark u.n R) (physical u.n)=PortRole.bank u.n R by
    unfold roles mark PortRole.bank;omega]
  exact old i m

theorem Sorted.retain (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (wide : 128≤header t) (fr : Surround (physical u.n) (mark u.n R) x y)
    (sr : Sorted (physical u.n) (mark u.n R) y f ds) :
    Circuit t u R d S v s y r q xs archive sc A rs E f w z₀ := by
  have p := fr.safe wide
  have b := (PortRole.space h.arena wide).2.2
  exact ⟨p.prepared h.arena h.prepared,p.session h.arena h.session,p.arena h.arena,
    by unfold Owners;rw [h.session.desk];exact sr.dir,fr.tags b h.tags,h.complete,h.zero,h.names,
    h.phase,h.linked⟩

theorem buildRun (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (wide : 128≤header t) (old : PortRole.Words u.n R x f.desk) :
    ∃ y ds,Runs sc u (build t) x y (598*physical u.n+104) ∧
      Circuit t u R d S v s y r q xs archive sc A rs E f w z₀ ∧
      PortRole.Words u.n R y f.desk ∧ Sorted (physical u.n) (mark u.n R) y f ds := by
  have b := (PortRole.space h.arena wide).2.2
  obtain ⟨z,start,fr,init⟩ := seedRun sc h.prepared.loaded.space h.arena
    h.prepared.resident.buffer.live.factors.dim
  have m : Surround (physical u.n) (mark u.n R) x z := Surround.ofLow fr
  have c := h.keep (m.safe wide) (fun i l _=>fr.same i (by unfold mark at l;omega))
  have a := old.copy (m.same b) (bounded h)
  obtain ⟨y,ds,r,k,sr⟩ := stateRead c wide a init
  exact ⟨y,ds,(start.seq r).mono (by omega),sr.retain c wide k,
    a.copy (k.same b) (bounded h),sr⟩

#print axioms relocate
#print axioms bounded
#print axioms Surround.safe
#print axioms Surround.same
#print axioms Surround.tags
#print axioms stateRead
#print axioms Sorted.retain
#print axioms buildRun

end PortScrub
