import WordFieldContactSpool
import WordFieldDonorRackDirect

/-! The installed field board, actual bitmaps and physical resident
directory suffice for the complete numeric contact, without legacy
execution certificates or externally supplied pivots. -/
namespace WordRAM.FieldCPU.ContactPeel
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun RollKernel
open RollCode (Tape pack)
open PortChart (tape queueBase positions)
open PortChart.Exit (Harvest)
open StencilClipSpec (agrees)
open StencilPort (header)
open PortBill (physical)
open FiveBound (width)
open PortClip (Live)
open ParityPriceDigits (count)
open PortPivotSeries (store Legal ambient)
open PortGauge
open ContactPolish (rawRackCommand rawRack)
set_option maxRecDepth 9500
set_option maxHeartbeats 980000
set_option linter.unusedSectionVars false

def rackEntry {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (front : List Code) :=
  (afterPeel a.tab front).length+(ContactApply.command a).size+1

def beforeRack {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (front : List Code) :=
  applyImage a front [] (rackEntry a front)

theorem rackEntryLength {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (front : List Code) :
    (beforeRack a front).length=rackEntry a front := by
  simp [beforeRack,applyImage,ChartNative.code,ChartNative.body,PortChart.Cmd.length,rackEntry,Nat.add_assoc]

def pivotRackImage {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (front back : List Code) (ret : Nat) :=
  ChartNative.code (rawRackCommand a) (beforeRack a front) ret back

theorem pivotRackPrefix {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) (front back : List Code) (ret : Nat) :
    ∃ tail,pivotRackImage a front back ret=applyImage a front tail (beforeRack a front).length := by
  refine ⟨ChartNative.body (rawRackCommand a) (beforeRack a front).length++
    Code.ordinary (.jump ret)::back,?_⟩
  unfold pivotRackImage
  rw [ChartNative.code,applyImage,rackEntryLength]
  simp only [beforeRack,applyImage,ChartNative.code,List.cons_append,List.nil_append,List.append_assoc]

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {h : Harvest F P} {S : FiveStore.Store F} {X : Ctrl F P}
  {l b f n ret : Nat} {reg : Trim.Region}

theorem pivotRackNative (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f) (H : File b)
    (weights : Ix b→Word b) (front back : List Code) (legal : u.Legal) (contact : h.Contact sc u)
    (range : ∀i∈h.board.src++(h.board.beforeCols++h.board.T),i<physical u.n)
    (installed : agrees (h.board.installed h.board.matching) (FiveStore.eval S) h.board.src (h.board.beforeCols++h.board.T))
    (flags : PortBitmap.Marked (physical u.n) (queueBase a.tab u) (h.board.X++h.board.C) (h.board.Y++h.board.T) (tape X))
    (countAt : (tape X).ix (StencilPivotCursor.key (StencilStartup.directory a.tab u.n) (physical u.n)+3)=count u)
    (countN : count u≤physical u.n)
    (slots : 5*(h.board.X++h.board.C).length+1≤2*physical u.n)
    (live : Live a.tab u S X) (resident : Trim.Resident a.tab u h.board reg X)
    (start : Start (pivotRackImage a front back ret) u (jump X front.length) n)
    (retOk : ret≤n) (reach : (beforeRack a front).length≤n) (sqrt : 0<u.n)
    (R : Nat) (rect : StencilRepeat.fee a (physical u.n)≤R*(u.n*u.n))
    (room : Small b (n+boundConstant a.tab R*(u.n*u.n*width u.n)))
    (space : ∀j,j*width u.n≤2*(h.board.old.length+2*h.board.new.length) →
      Small b (n+boundConstant a.tab R*(u.n*u.n*width u.n)+
        (Reroll.amount a.tab u.n+Polish.fee a u.n (h.board.old.length+2*h.board.new.length) j))) :
    ∃ z S' j steps,Run C ⟨Ordinary.image b C u,weights⟩ (pivotRackImage a front back ret)
        (state C H (jump X front.length)) (.step (state C H (jump z ret))) steps ∧
      steps≤boundConstant a.tab R*(u.n*u.n*width u.n)+Reroll.amount a.tab u.n+
        Polish.fee a u.n (h.board.old.length+2*h.board.new.length) j+1 ∧
      FiveStore.eval S'=h.board.table ∧ Live a.tab u S' z ∧
      Low32.Chrono.Tint.Alumni.block a.tab u+physical u.n≤z.index (header a.tab+1) ∧
      j*width u.n+FiveStore.width S'≤2*(h.board.old.length+2*h.board.new.length) ∧ z.result=X.result ∧
      Start (pivotRackImage a front back ret) u (jump z ret)
        (n+boundConstant a.tab R*(u.n*u.n*width u.n)+
          (Reroll.amount a.tab u.n+Polish.fee a u.n (h.board.old.length+2*h.board.new.length) j)) := by
  let rs:=h.board.X++h.board.C
  let cs:=h.board.Y++h.board.T
  let big:=boundConstant a.tab R*(u.n*u.n*width u.n)
  let cost:=bitmapCost a.tab (physical u.n) (width u.n) rs.length
  obtain ⟨cut,mates,one⟩:=contact.installedCut range installed
  have nd : (rs++cs).Nodup:=cut.live.1
  have mem (i : Nat) (mi : i∈rs++cs) : i<physical u.n := List.mem_range.mp (cut.live.2 mi)
  have zone := resident.place.lowerZoneNativeRack legal
  have mask := resident.place.mask
  have cover := resident.place.order
  have rroom := resident.room
  have room₀ : queueBase a.tab u+2*physical u.n≤X.index (header a.tab+1) := by
    unfold positions at zone
    omega
  have pos₀ : (afterPeel a.tab front).length≤n := by rw [rackEntryLength,rackEntry] at reach;omega
  have pos : queueBase a.tab u=StencilPivotCursor.key (StencilStartup.directory a.tab u.n) (physical u.n)+8+count u := by
    rw [queueBase,PortChart.flags,PortChart.archiveDir]
    unfold StencilPivotCursor.key physical
    omega
  change 5*rs.length+1≤2*physical u.n at slots
  have w0 := Nat.le_of_lt live.small
  have bounds (xs : StencilPivotQueue.Pairs) (p : xs.Perm (rs.map (fun i=>(i,mates i))))
      (v : Legal (physical u.n) (FiveStore.eval S) xs) : cost+ContactApply.fee a u.n S xs+3≤big := by
    have sz : xs.length=rs.length:=p.length_eq.trans (List.length_map ..)
    have lim := bitmapApplyBound a R sqrt w0 (by rw [sz];omega) v rect
    unfold cost big
    rwa [←sz]
  have someBudget : cost≤big := by
    obtain ⟨xs,p,_,perm,_,valid⟩:=PortPivotPeel.exact nd one mem
    have := bounds xs perm valid
    omega
  obtain ⟨tail,split⟩:=pivotRackPrefix a front back ret
  have inStart : Start (applyImage a front tail (beforeRack a front).length) u (pack X (tape X) front.length) n := by
    rw [split] at start;exact start
  obtain ⟨y,xs,k,path,pay,buffer,matched,valid,arch,frame,empty,dense,val,res,after⟩:=
    solveApply a sc C H weights front tail live countAt countN pos room₀ flags slots nd one mem inStart reach pos₀
      (room.down (Nat.add_le_add_left someBudget _))
      (fun xs e l=>room.down (by change n+cost+ContactApply.fee a u.n S xs≤n+big;have q:=bounds xs e l;omega))
  rw [←split] at path after
  have exactLen : xs.length=rs.length := matched.length_eq.trans (List.length_map ..)
  have sp : PortReplayRun.Spool a.tab u y xs := spool arch (by rwa [exactLen])
  have rows : (xs.map Prod.fst).Perm rs := by
    simpa [List.map_map,Function.comp_def] using matched.map Prod.fst
  have cols : (xs.map Prod.snd).Perm cs := by
    have c := (PortForcedMatch.begin nd one).paired
    have d : (xs.map Prod.snd).Perm (rs.map mates) := by
      simpa [rs,List.map_map,Function.comp_def] using matched.map Prod.snd
    exact d.trans c.symm
  have r' : Trim.Resident a.tab u h.board reg y := by
    apply resident.move _ (Nat.le_trans rroom frame.base) (resident.due.move val)
    intro i lo hi _
    apply frame.fixed i _ (Nat.lt_of_lt_of_le hi rroom) (.inr _)
    · have e:=PortGauge.Reroll.controlFloor a.tab u.n
      have k:StencilPivotCursor.key (StencilStartup.directory a.tab u.n) (physical u.n)=PortGauge.Deck.key a.tab u.n := rfl
      rw [k];omega
    unfold positions at zone
    omega
  have fee : cost+ContactApply.fee a u.n S xs+3≤big := bounds xs matched valid
  have fuel : n+bitmapCost a.tab (physical u.n) (width u.n) rs.length+ContactApply.fee a u.n S xs≤n+big := by
    change n+cost+ContactApply.fee a u.n S xs≤n+big;omega
  have last : Start (pivotRackImage a front back ret) u (jump y (beforeRack a front).length) (n+big) :=
    ⟨⟨Nat.le_trans after.moves.1 fuel,fun i=>Nat.le_trans (after.moves.2 i) fuel⟩,
      Nat.le_trans after.prog fuel,Nat.le_trans after.rows fuel,Nat.le_trans after.pairs fuel,Nat.le_trans after.columns fuel⟩
  obtain ⟨z,S',j,t,final,q,model,good,high,paid,plain,_,done⟩:=
    rawRack a C H weights (beforeRack a front) back legal contact range installed rows cols valid dense buffer sp r'
      last (Nat.le_trans retOk (Nat.le_add_right ..)) space
  have expected : k≤big := by
    change k≤cost+ContactApply.fee a u.n S xs+3 at pay
    omega
  have finishBound : k+t≤big+Reroll.amount a.tab u.n+
      Polish.fee a u.n (h.board.old.length+2*h.board.new.length) j+1 := by omega
  exact ⟨z,S',j,k+t,path.append final,finishBound,model,good,high,paid,plain.trans res,done⟩

#print axioms pivotRackNative
end WordRAM.FieldCPU.ContactPeel
