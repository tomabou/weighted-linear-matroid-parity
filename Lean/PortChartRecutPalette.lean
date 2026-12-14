import PortChartRecutRows
import BoardChronicleMirror
import BoardMounted
/-! These hypotheses are consequences of the held chart and the mirror
on a Turnstile, not of the initial all-forward restriction. -/
namespace PortEpoch.Physical.Recut
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun Arena limit mark)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live)
open PortFreshBank (top)
open ForestLine.Executable (Desk Book Frontline Cutout trim Fork Shelf)
open ParitySenderTrack (Way start finish)
open PortOwnerView (AwakeView)
open PortArm (Directory Marked)
open PortArm.Stack (Journey Rise Sound Result)
open ParityUnits (Units)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {t : Table} {u : Input F P} {x y z : Ctrl F P}
  {N T R r k i j p q t₀ b₀ : Nat} {s s₁ s₂ : Store F}
  {a d : Desk F P} {ms ds:Nat→Option Nat} {b : Units a.s.g Nat}
  {c:Cutout} {xs ys zs:List Nat} {sc:Scalars P}

open PortRoster (Roster Encoded Shows)
open PortFreshBank (Space Stored)
open PortScanArena (Masked Protected Guard)
open PortArm.Donor (Tagged Parcel)
open PortClip (BatchFrame)
open ForestLine.Executable.Desk (Response)
variable {rr:Roster} {K:Nat} {A : Recipe .rect (2*K) (4*K+1)}

open PortSeat (Hooks Locked handle depot)
open PortGauge.Trim.Yard (vault)
open PortSwing (setupRun stripeRun nextBit plusRun)
open PortRole (Words Same bank)
open PortScrub (atStep atRun)
open PortChart.Replay (hop)
open PortArm (slot owner)
open PortClockShift (code)
open PortChart.Exit (Books)
variable {l m n e h S : Nat} {w:Books P} {routes:Nat→List Nat}



open PortChart.Exit (Turnstile Library Mirror Plain)
open PortChart.Exit.Reopen (bud)
variable {f:Frontline F P} {storage:Nat→Nat→List Nat}

structure Palette (a:Desk F P) (ms:Nat→Option Nat) (c:Cutout)
    (x:Ctrl F P) (n R:Nat) : Prop where
  rows:∀D∈c.keys a.s.g.block,∀l,ms D=some l→l∈a.shelf.axes ∧ a.s.g.block l=D ∧ Signal a x n R l
  ports:∀i∈a.shelf.axes,a.s.activeKey c (a.s.g.block i)→
    (a.s.candidate i=true ↔ a.s.g.role i=.plus ∨
      a.s.prev (a.s.g.block i)≠none ∧ i=a.s.gate (a.s.g.block i) ∨
      ms (a.s.g.block i)≠none ∧ a.s.candidate i=true)

theorem roles (app:Turnstile sc u f w) {U:Units f.desk.s.g Nat} (tree:Fork U i j c)
    (here:l∈f.desk.shelf.axes)
    (active:f.desk.s.activeKey c (f.desk.s.g.block l)) :
    f.desk.s.candidate l=true ↔ f.desk.s.g.role l=.plus ∨
      f.desk.s.prev (f.desk.s.g.block l)≠none ∧ l=f.desk.s.gate (f.desk.s.g.block l) ∨
      f.mark (f.desk.s.g.block l)≠none ∧ f.desk.s.candidate l=true := by
  obtain ⟨m,sender,eq⟩:=tree.points active
  have same:=eq.symm
  have live:=app.corner
  rw [same]
  constructor
  · intro good
    by_cases paid:f.mark (f.desk.s.g.block m)=none
    · cases e:f.desk.s.prev (f.desk.s.g.block m) with
      | none =>
        rcases live.book.card _ sender with ⟨n,h⟩|⟨d,n,h⟩
        · exact .inl ((h.names l).mp (((h.ports l).mp ⟨good,same⟩).resolve_right
            (fun t=>t.1 e))).1
        exact (h.parent e).elim
      | some r =>
        have act:=app.active _ _ sender e
        rw [paid] at act
        obtain ⟨pass,bg,_⟩:=live.receives sender e
        have gate:=(PortRole.sameLine act (live.live sender) pass.1).mp bg
        have gmate:=gate.resolve_left (fun e=>pass.2.2 (e.symm ▸ sender))
        rcases (PortRole.sameLine act (live.live sender) here).mp same with rfl|v
        · exact .inl sender
        exact .inr (.inl ⟨by simp,v.trans gmate.symm⟩)
    exact .inr (.inr ⟨paid,good⟩)
  rintro (pos|⟨existsP,eq⟩|⟨_,cert⟩)
  · exact live.book.candidate pos
  · cases ep:f.desk.s.prev (f.desk.s.g.block m) with
    | none=>exact (existsP ep).elim
    | some r=>rw [eq];exact (live.book.entrance sender ep).1
  exact cert

theorem palette (app:Turnstile sc u f w) {U:Units f.desk.s.g Nat} (tree:Fork U i j c)
    (mir:Mirror f w routes) (lib:Library u f w routes storage)
    (fit:∀v∈f.desk.shelf.axes,v<physical u.n) (hooks:Hooks x u.n R w routes)
    (high:R+312*physical u.n≤vault u.n R) : Palette f.desk f.mark c x u.n R := by
  refine ⟨?_,fun _ m act=>roles app tree m act⟩
  intro D key l tag
  obtain ⟨m,send,blk⟩:=tree.points key
  subst D
  have h:=app.escrow
  obtain ⟨ml,eq,off⟩:=h.marks _ _ tag
  have good:f.desk.s.candidate l=true:=by
    cases pr:f.desk.s.prev (f.desk.s.g.block m) with
    | none=>rw [app.plain.root m send pr] at tag;contradiction
    | some r=>
      have act:=app.active _ _ send pr
      rw [tag] at act
      rcases act.2 with g|⟨rfl,_⟩
      · rw [←g];exact (app.corner.book.entrance send pr).1
      exact app.corner.book.candidate send
  obtain ⟨k,mk,which,area⟩:=app.ports.top _ _ tag
  have ne:=(h.own _ mk _ mk).mpr rfl
  have ol:=off k mk
  have id:l=w.stalk k:=by unfold Books.stalk;split <;> grind
  have k₀:l=bud w k:=id
  have reads:=hooks k mk
  rw [←k₀] at reads
  refine ⟨ml,eq,fit _ ml,by simp [lifted,good],?_,?_⟩
  · have :=reads.1
    unfold depot at this
    unfold bank
    omega
  intro v mv same diff
  have blk:f.desk.s.g.block v=f.desk.s.g.block m:=same.trans eq
  have paid:f.mark (f.desk.s.g.block v)=some l:=by rw [blk];exact tag
  have h₁:f.desk.s.candidate v=true ↔ v∈routes k:=
    ⟨fun a=>lib.member v l (.inl a) paid diff k mk id,
      fun t=>(mir v l mv paid diff k mk id t).resolve_right
        (fun e=>app.corner.idle v mv e.1 _ send blk.symm)⟩
  rw [reads.2.2 _ (fit _ mv) ((area _ mv).mpr ⟨blk,diff⟩),lifted]
  have boolean:decide (v∈routes k)=f.desk.s.candidate v:=by rw [Bool.eq_iff_iff,decide_eq_true_eq,h₁]
  rw [boolean]

#print axioms roles
#print axioms palette
end PortEpoch.Physical.Recut
