import PortShadowOffer
import PortRefreshPress

/-! Press, preserving the price cells of both new labels in the same
physical Store edit and retirement trace as the unpriced operation. -/
namespace PortShadow
open PortRefresh (Prices)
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
open PortRole (Words Fused afterFrame openRoles openRun)

def pressBoth (a : Recipe .rect (2*l) (4*l+1)) :=
  openRoles a.tab ;;ₚ installBoth a.tab ;;ₚ joint a

theorem pressRun (a : Recipe .rect (2*l) (4*l+1))
    (h : Encounter a.tab u R d S v s x r q xs archive sc A rs E f w i j)
    (wide : 128≤header a.tab) (old : Words u.n R x f.desk) (live : Prices a.tab u x f.desk)
    (signed : Signed u.n R x f.desk w) :
    let ds := released u f i j
    ∃ k ys p mid b post γ y, let op := action s q f i j k p
      let next := retired (append v op b) ds γ
      xs=k::ys ∧ (site q f i j k).stem=some p ∧
      Runs sc u (pressBoth a) x y (1683*physical u.n+407+whole a u.n ds.length (normalFee a u.n b) γ) ∧
      FiveStoreBudget.tick (width u.n) s op=some (mid,b) ∧
      Trace (width u.n) mid ds post γ ∧ PortPrefix.Certified u.m u.n next ∧
      (∃ z,Fused a.tab u R d S next post z y r q k ys archive sc A rs E f w i j) ∧
      Prices a.tab u y (f.fuseAt i j (2*k) (2*k+1)).desk ∧
      Signed u.n R y (f.fuseAt i j (2*k) (2*k+1)).desk (w.fuse f i j (2*k) (2*k+1)) ∧
      Static u.n R x y := by
  intro ds
  obtain ⟨k,ys,beg,stock,open',safe',offer,roles⟩ := openRun h wide old
  obtain ⟨z,fill,p₀,labels,prices,both,stable⟩ := offerRun offer (h.inherited k) wide (live.read safe'.val) roles (signed.copy safe'.val)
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
  refine ⟨k,ys,p,mid,b,post,γ,y,stock,stem,(open'.seq (fill.seq g)).mono (by unfold ds;omega),tick,tr,cert,
    ⟨z,⟨z,⟨fun _ _ _ _=>rfl,rfl,rfl,rfl⟩,out,link,h.advance stock⟩,
      labels.copy (afterFrame p₀.arena out.frame) hi⟩,prices.read out.value,both.copy out.value,?_⟩
  have low := PortRole.space p₀.arena wide
  have above := p₀.arena.above
  have safe := p₀.arena.safe
  have lim := PortScanArena.band u.n R
  intro l left cut
  exact (out.frame.fixed l (by omega) (by omega) (by unfold mark;omega)).trans
    ((stable l left cut).trans
      (safe'.keep _ (by omega) (by unfold mark;omega) (by unfold PortRole.bank;omega)))

#print axioms pressRun

end PortShadow
