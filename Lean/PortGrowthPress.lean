import PortGrowthPrices
import PortShadowPress

/-! The birth bitmap installer is part of the normal action itself.
The high control, route and charge frame spans all three physical edits. -/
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

open PortGrowth (Steady Shift Filed)
open PortSeat (Locked Locator)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files.Repair (Registry)
variable {routes : Nat→List Nat} {δ : Nat}
def pressFiles (a : Recipe .rect (2*l) (4*l+1)) :=
  openRoles a.tab ;;ₚ PortGrowth.record a.tab ;;ₚ installBoth a.tab ;;ₚ joint a

theorem pressFilesRun (a : Recipe .rect (2*l) (4*l+1))
    (h : Encounter a.tab u R d S v s x r q xs archive sc A rs E f w i j)
    (wide : 128≤header a.tab) (old : Words u.n R x f.desk) (live : Prices a.tab u x f.desk)
    (signed : Signed u.n R x f.desk w)
    (reg : Registry x (physical u.n) R (vault u.n R) δ) (loc : Locator x u.n R)
    (locks : Locked x u.n R w routes) :
    let ds := released u f i j
    ∃ k ys p mid b post γ y, let op := action s q f i j k p
      let next := retired (append v op b) ds γ
      xs=k::ys ∧ (site q f i j k).stem=some p ∧
      Runs sc u (pressFiles a) x y (2242*physical u.n+522+whole a u.n ds.length (normalFee a u.n b) γ) ∧
      FiveStoreBudget.tick (width u.n) s op=some (mid,b) ∧
      Trace (width u.n) mid ds post γ ∧ PortPrefix.Certified u.m u.n next ∧
      (∃ z,Fused a.tab u R d S next post z y r q k ys archive sc A rs E f w i j) ∧
      Prices a.tab u y (f.fuseAt i j (2*k) (2*k+1)).desk ∧
      Signed u.n R y (f.fuseAt i j (2*k) (2*k+1)).desk (w.fuse f i j (2*k) (2*k+1)) ∧
      Static u.n R x y ∧ Shift x y u.n R k ∧
      Filed y u.n R k f.desk (f.desk.indexedFork i j) w routes := by
  intro ds
  obtain ⟨k,ys,beg,stock,open',safe',offer,roles⟩ := openRun h wide old
  have lo := (PortRole.space h.arena wide).2.2
  have pair:=offer.collision.start.loaded.stock.room k List.mem_cons_self
  have early : Steady x beg u.n R:=⟨fun i l _=>safe'.keep i (by omega)
     (by unfold mark;omega) (by unfold PortRole.bank;omega),fun i _=>congrFun safe'.val i⟩
  have bound:=offer.collision.start.loaded.stock.high
  rw [offer.collision.session.desk] at bound
  have buds := fun i hi=>bound _ (PortGrowth.donor h.phase.base.escrow.layout (i:=i) hi)
  obtain ⟨arc,wrote,trail,proceed,roles',entry⟩:=PortGrowth.offered offer h.phase
    (h.inherited k) wide roles (early.registry pair reg) (early.locator pair loc)
    (early.locked pair locks buds)
  obtain ⟨z,fill,p₀,labels,prices,both,stable,stay⟩:=offerSteady proceed (h.inherited k)
    wide (live.read (trail.val.trans safe'.val)) roles' (signed.copy (trail.val.trans safe'.val))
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
  refine ⟨k,ys,p,mid,b,post,γ,y,stock,stem,(open'.seq (wrote.seq (fill.seq g))).mono (by unfold ds;omega),tick,tr,cert,
    ⟨z,⟨z,⟨fun _ _ _ _=>rfl,rfl,rfl,rfl⟩,out,link,h.advance stock⟩,
      labels.copy (afterFrame p₀.arena out.frame) hi⟩,prices.read out.value,both.copy out.value,?_,?_,?_⟩
  have low := PortRole.space p₀.arena wide
  have above := p₀.arena.above
  have safe := p₀.arena.safe
  have lim := PortScanArena.band u.n R
  · intro l left cut
    exact (out.frame.fixed l (by omega) (by omega) (by unfold mark;omega)).trans
      ((stable l left cut).trans ((trail.static pair lo l left cut).trans
        (safe'.keep _ (by omega) (by unfold mark;omega) (by unfold PortRole.bank;omega))))
  · have above := p₀.arena.above
    have safe := p₀.arena.safe
    have post : Steady z y u.n R:=⟨fun i l r=>out.frame.fixed i (by omega) (by omega)
       (by unfold mark;omega),fun i _=>congrFun out.value i⟩
    exact ((trail.shift pair).after early).thenDo (stay.trans post)
  · have above := p₀.arena.above
    have safe := p₀.arena.safe
    have post : Steady z y u.n R:=⟨fun i l r=>out.frame.fixed i (by omega) (by omega)
       (by unfold mark;omega),fun i _=>congrFun out.value i⟩
    exact entry.transfer (stay.trans post)
#print axioms pressFilesRun

end PortShadow
