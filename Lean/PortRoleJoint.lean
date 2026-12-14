import PortRoleOffer
/-! The same physical fold and retirement now carry a measured
role sweep. Keep the lower-level preservation theorem on the
actual post-sweep tape rather than pretending the role bank
was unchanged across the entire step. -/
namespace PortRole
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRoster (Layout Encoded Roster Shows)
open PortRoster.Stem (encode)
open PortRosterFuse (Staged clip)
open PortClipVacant (Pair Zero)
open ForestLine (Touch)
open PortPivot (Bid)
open PortBill (physical lines)
open PortFreshPairs (demand)
open PortFreshBank (Loaded Session Meter)
open PortRawPath (Resident)
open PortWalkPath (Prepared)
open PortLedger (Record)
open TensorBlocks (Table)
open ForestLine.Executable (Frontline Desk Shelf Clip Cutout)
open BoardCalendar (Log History)
open FiveStore (Store eval)
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n : Nat} {R C xs ys : List Nat} {r : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {z₀ z₁ : Record} {q b : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E : List Nat} {f g : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels}

open PortScanArena (Guard Arena mark)
open RollKernel (Recipe)
open FiveBound (width)
open PortRankLedger (Added)
variable {l p R : Nat}


open PortArm (Directory Marked Window)
open PortArm.Donor (Stage Tagged Parcel)
open PortChart.Exit.Sweeper (Complete)
open PortChart.Exit.Sweeper.Evict (roster Trace Stable paired observed)
open PortChart.Exit (Network Books)
open ForestLine.Executable.Desk (Response)
open PortScanArena (location)
open StencilPort (header)
open PortPulseRetire (retired)
variable {ds : List Nat} {post : Store F} {w : Books P} {γ : Nat}

open PortPrefix (size spent diff Extends)
open PortTracked (front back body)
open PortNativePC (install beginAt segment)
open PortDispatchSteps (total)
open PortController (step)
open PortPulseRetire (edge)
variable {reject ret done c deg : Nat} {left right gap tail : Program} {price : Cmd}
open PortPulse (Archive Names waiting book renameAt)
open PortChart.Exit (OpenPhase)
open PortChart.Exit.Sweeper (Clear)
variable {archive : Archive}

open PortClip (opening normalFee whole joint action issued pending released site Encounter
  BatchFrame Settled Offered Pressed Circuit normalBatch painted)
open PortClip (append receipt)
def press (a : Recipe .rect (2*l) (4*l+1)) := openRoles a.tab ;;ₚ joint a

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
    [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem afterFrame (ar : Arena t u R x) (m : BatchFrame t u R x y) : Same u.n R x y := by
  have a := ar.above
  have b := ar.safe
  have c := PortScanArena.band u.n R
  intro i lo hi
  unfold bank at lo hi
  exact m.fixed _ (by omega) (by omega) (by unfold mark;omega)

abbrev Fused (t : Table) (u : Input F P) (R : Nat) (d : Bid) (S : Labels)
    (v : PortPrefix.Book F P) (s : Store F) (x y : Ctrl F P) (r : Roster)
    (q : Log F P) (k : Nat) (ys : List Nat) (archive : Archive)
    (sc : Scalars P) (A : L→Nat→F) (rs : List L) (E : List Nat)
    (f : Frontline F P) (w : Books P) (i j : Nat) :=
  (∃ b,Duplex u.n R x b ∧ Pressed t u R d S v s b y r q k ys archive sc A rs E f w i j) ∧
  Words u.n R y (f.fuseAt i j (2*k) (2*k+1)).desk

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem current (h : Fused t u R d S v s x y r q k ys archive sc A rs E f w i j) :
    Circuit t u R d S v s y (painted q f i j k r) (PortClip.step q f i j k) ys
      (renameAt (lines u.m u.n) archive f.desk (f.desk.indexedFork i j)) sc A rs E
      (f.fuseAt i j (2*k) (2*k+1)) (w.fuse f i j (2*k) (2*k+1)) (issued u archive f i j) ∧
      History sc q (PortClip.step q f i j k) ∧ (f.fuseAt i j (2*k) (2*k+1)).desk.stock <
      f.desk.stock ∧ Words u.n R y (f.fuseAt i j (2*k) (2*k+1)).desk ∧
      y.value=x.value ∧ y.result=x.result := by
  obtain ⟨b,e,pressed⟩ := h.1
  obtain ⟨_,a⟩ := pressed.1.done
  exact ⟨pressed.live,a.path,a.progress,h.2,pressed.1.value.trans e.val,
    pressed.1.result.trans e.res⟩

theorem pressRun (a : Recipe .rect (2*l) (4*l+1))
    (h : Encounter a.tab u R d S v s x r q xs archive sc A rs E f w i j)
    (wide : 128≤header a.tab) (old : Words u.n R x f.desk) :
    let ds := released u f i j
    ∃ k ys p mid b post γ y, let op := action s q f i j k p
      let next := retired (append v op b) ds γ
      xs=k::ys ∧ (site q f i j k).stem=some p ∧
      Runs sc u (press a) x y (1084*physical u.n+212+whole a u.n ds.length (normalFee a u.n b) γ) ∧
      FiveStoreBudget.tick (width u.n) s op=some (mid,b) ∧
      Trace (width u.n) mid ds post γ ∧ PortPrefix.Certified u.m u.n next ∧
      Fused a.tab u R d S next post x y r q k ys archive sc A rs E f w i j := by
  intro ds
  obtain ⟨k,ys,beg,stock,open',safe',p₀,labels⟩ := openRun h wide old
  obtain ⟨p,stem⟩ := h.inherited k
  obtain ⟨y,mid,b,post,γ,g,tick,tr,out⟩ := normalBatch a p₀.collision p₀.arms p₀.net
    p₀.arena p₀.tags p₀.own stem p₀.gate
  let op := action s q f i j k p
  have one : FiveStoreBudget.credit op=1 := rfl
  have col := p₀.collision
  have route := PortPulseRetire.normal p₀.renew col.valid col.actual col.same one b
  have held := (receipt col.start.resident.old tick).2
  obtain ⟨link,_,cert,_⟩ := route.close p₀.room held tr
  obtain ⟨_,cont⟩ := out.done
  have hi := cont.prepared.loaded.stock.high
  rw [cont.session.desk] at hi
  exact ⟨k,ys,p,mid,b,post,γ,y,stock,stem,open'.seq g,tick,tr,cert,
    ⟨beg,safe',out,link,h.advance stock⟩,labels.copy (afterFrame p₀.arena out.frame) hi⟩

#print axioms afterFrame
#print axioms current
#print axioms pressRun

end PortRole
