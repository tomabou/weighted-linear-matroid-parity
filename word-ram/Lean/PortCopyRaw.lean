import PortCopyRange
/-! Produce the exact raw visit list expected by `PortRawPath.execute`.
The physical count and addresses are outputs, not postulated arguments. -/
namespace PortCopyWalk
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortGauge.Form (Patch fixed write writeRun)
open PortGauge.Reroll (control seek seekRun controlFloor seekFee)
open PortChart.Replay (Untouched many manyRun)
open PortTwin (tip bud)
open PortCopyRoster (stream Header)
open ParityPeelPass (Gate)
open PeelArray (Block)
open TensorBlocks (Table)
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {N M A J E k i j n Z H T : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {L : List Nat}

open PortRoster.Roles (Wide)
open PortRoster (Layout Encoded bounds regions)
open PortRawPath (Resident)
open PortPivot (Bid)
open PortPrefix (Book)
open FiveStore (Store)
variable {s : Store F} {d : Bid} {r : PortRoster.Roster} {v : Book F P}
    {S : Labels} {R C : List Nat}

def full (t : Table) := command t ;;ₚ loopAll ;;ₚ block [.mov 22 28]
def salary (n l d : Nat) := fee n l+(17*d+1+1)

structure Words (t : Table) (u : Input F P) (x : Ctrl F P) (L : List Nat)
    (J : Nat) (ps : List (Gate Nat)) : Prop where
  start : x.index (control t u.n+12)=queueBase t u
  past : x.index (control t u.n+13)=queueBase t u+L.length
  raw : Block x.index (queueBase t u) L
  pos : x.index 41=J+7*ps.length
  rewind : x.index (J+7*ps.length)=J
  lo : extent t u+physical u.n≤J
  streamAt : stream (physical u.n) x J ps

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem shiftedResident (f : Patch x y (queueBase t u) (positions t u))
    (h : Resident t u d S R C v s x r) : Resident t u d S R C v s y r := by
  have := bounds t u
  have a := (regions t u).terminal
  have b := (regions t u).labels
  have b₁ := (regions t u).reserved
  have b₂ := (regions t u).manifest
  have b₃ := (regions t u).bitmap
  have l := (regions t u).flags
  have c : archive t u.n≤queueBase t u := by unfold queueBase flags;omega
  have e := h.layout.room
  have live:=f.live h.buffer (by change StencilPivotCursor.key (StencilStartup.directory t u.n) (64*u.n)≤_;omega)
    (by omega)
  have side : Manifest t u d y := h.banks.manifest.move (fun _ _ _=>f.high (by omega) (by omega))

  have atNext : y.index (StencilPort.header t+1)=x.index (StencilPort.header t+1) :=
    f.high (by omega) (by omega)
  refine ⟨⟨h.banks.tracked.move ?_ ?_,side,by omega⟩,live,h.old,f.result.trans h.empty,
    ⟨live.live.dim,side.pairs,h.layout.small,by omega⟩,?_,h.all⟩
  · intro i hi;exact f.high (by omega) (by omega)
  · intro i hi;exact f.high (by omega) (by omega)
  intro i hi
  exact (f.high (by omega) (by omega)).trans (h.data i hi)

theorem run (sc : Scalars P) (a : Words t u x L J ps)
    (h : Resident t u d S R C v s x r) (fit : (L++extra ps).length≤physical u.n) :
    ∃ y,Runs sc u (full t) x y (salary u.n L.length ps.length) ∧ Resident t u d S R C v s y r ∧
      y.index 22=(L++extra ps).length ∧ Block y.index (queueBase t u) (L++extra ps) ∧
      (∀i,49≤i → (i<queueBase t u+L.length ∨ queueBase t u+(L++extra ps).length≤i) →
        y.index i=x.index i) ∧ y.field=x.field ∧ y.value=x.value := by
  have base:=bounds t u
  have b:=(regions t u).bitmap
  have lo:=a.lo
  rw [List.length_append,count] at fit
  unfold physical at lo fit
  obtain ⟨v,p,f,k,w,j⟩:=commandRun sc t u h.buffer.live.factors.dim a.start a.past a.pos (by omega) a.rewind
  have endAt:= (f.ix 41 (by unfold fixed;omega) (by omega)).trans a.pos
  obtain ⟨y,l,g,q,m⟩:=loopRun sc u (by omega) (by omega) j k w endAt
    (shifted a.streamAt f (by omega) (by omega))
  have g₁ : Patch x y (queueBase t u+L.length) (queueBase t u+L.length+2*ps.length) :=
    (show Patch x v _ _ from ⟨fun _ r _=>f.ix _ r (by omega),f.field,f.val,f.result⟩).trans g
  let z:=setI y 22 (y.index 28)
  have c : Runs sc u (block [.mov 22 28]) y z 1:=straight sc u y _
  have r₁:=shiftedResident (g₁.widen (Nat.le_add_right _ L.length) (by omega)) h
  have u₀ : Untouched y z 10 25:=⟨fun _ e=>set_ne _ _ (by omega),rfl,rfl,rfl⟩
  have r₂:=Wide.scratch u₀ t u
  have lay:=r₂.layout r₁.layout
  have keep (i : Nat) (hi : 49≤i) : z.index i=y.index i := set_ne _ _ (by omega)
  refine ⟨z,p.seq (l.seq c),
    ⟨⟨r₂.tracks r₁.banks.tracked,r₂.manifest r₁.banks.manifest,
       Nat.le_trans (Nat.le_add_right _ _) lay.room⟩,
      r₂.buffer r₁.layout r₁.buffer,r₁.old,r₁.empty,lay,PortCopyRoster.scratch r₁.data u₀,r₁.all⟩,
    ?_,?_,?_,g₁.field,g₁.val⟩
  · unfold z;rw [set_eq,q,List.length_append,count]
  · apply Block.join (a.raw.copy (fun i _ _ =>
      (keep i (by omega)).trans (g₁.high (by omega) (by omega))))
    exact m.copy (fun i _ _ => keep i (by omega))
  intro i hi st
  rw [List.length_append,count] at st
  exact (keep _ hi).trans (g₁.high hi (by omega))

#print axioms run
end PortCopyWalk
