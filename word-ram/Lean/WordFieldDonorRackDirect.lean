import WordFieldDonorRack
import WordFieldContactSolveApply

/-! A rack from the native pivot result, without the old controller's
Done, Armed, or result-bank certificates. The consumed pair stream
plus the numeric post-replay buffer are sufficient. -/
namespace WordRAM.FieldCPU.ContactPolish
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open PortGauge StencilClipSpec
open PortChart.Exit (Harvest rack)
open PortClip (Live)
open RollKernel (Recipe)
open PortBill (physical)
open FiveBound (width)
open StencilPort (header)
open ChartNative (Clean code)
open PortPivotSeries (ambient Legal)
set_option maxRecDepth 9500
set_option maxHeartbeats 820000
set_option linter.unusedSectionVars false

def rawRackCommand {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) :=
  PortChart.seq (Reroll.reboot a.tab) (Polish.command a)

theorem rawRackClean {l : Nat} (a : Recipe .rect (2*l) (4*l+1)) : Clean (rawRackCommand a) :=
  .seq (.seq (mapsClean a.tab) (indexClean a.tab)) (polishClean a)

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {h : Harvest F P} {S : FiveStore.Store F} {X : Ctrl F P}
  {l b f n ret : Nat} {reg : Trim.Region} {xs : StencilPivotQueue.Pairs} {M : Nat→Nat→F}

theorem rawRack (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f) (H : File b)
    (weights : Ix b→Word b) (front back : List Code)
    (legal : u.Legal) (contact : h.Contact sc u)
    (room : ∀i∈h.board.src++(h.board.beforeCols++h.board.T),i<physical u.n)
    (installed : agrees (h.board.installed h.board.matching) M h.board.src (h.board.beforeCols++h.board.T))
    (rows : (xs.map Prod.fst).Perm (h.board.X++h.board.C))
    (cols : (xs.map Prod.snd).Perm (h.board.Y++h.board.T))
    (good : Legal (physical u.n) M xs) (dense : FiveStore.eval S=ambient M xs)
    (live : Live a.tab u S X) (spool : PortReplayRun.Spool a.tab u X xs)
    (resident : Trim.Resident a.tab u h.board reg X)
    (start : Start (code (rawRackCommand a) front ret back) u (jump X front.length) n)
    (retOk : ret≤n)
    (space : ∀j, j*width u.n≤2*(h.board.old.length+2*h.board.new.length) →
      Small b (n+(Reroll.amount a.tab u.n+Polish.fee a u.n (h.board.old.length+2*h.board.new.length) j))) :
    ∃ z S' j k,Run C ⟨image b C u,weights⟩ (code (rawRackCommand a) front ret back)
        (state C H (jump X front.length)) (.step (state C H (jump z ret))) k ∧
      k≤Reroll.amount a.tab u.n+Polish.fee a u.n (h.board.old.length+2*h.board.new.length) j+1 ∧
      FiveStore.eval S'=h.board.table ∧ Live a.tab u S' z ∧
      Low32.Chrono.Tint.Alumni.block a.tab u+physical u.n≤z.index (header a.tab+1) ∧
      j*width u.n+FiveStore.width S'≤2*(h.board.old.length+2*h.board.new.length) ∧ z.result=X.result ∧
      (∀i,reg.E≤i→i<reg.R→z.index i=X.index i) ∧
      Start (code (rawRackCommand a) front ret back) u (jump z ret)
        (n+(Reroll.amount a.tab u.n+Polish.fee a u.n (h.board.old.length+2*h.board.new.length) j)) := by
  obtain ⟨y,reset,routed⟩:=Reroll.routeRun sc legal contact.annotation room installed rows cols good dense live spool
    resident.supplyNativeRack
  have p := resident.place.order
  have a0 := resident.room
  have grow := routed.grown
  have res : Trim.Resident a.tab u h.board reg y :=
    resident.move (fun i lo hi sep=>routed.keep i (by unfold Reroll.control at lo;omega) (by omega) sep)
      (by omega) (resident.due.move routed.value)
  obtain ⟨z,S',j,op,table,pay,frame,new⟩:=
    Polish.cleanRun a contact (res.bundleNativeRack legal) routed.live (FiveStore.initial_exact _)
  have zero : FiveStore.width (FiveStore.initial (Polish.freshMatrix h))=0 := rfl
  change j*width u.n+FiveStore.width S'≤FiveStore.width (FiveStore.initial (Polish.freshMatrix h))+2*(h.board.old.length+2*h.board.new.length) at pay
  rw [zero,Nat.zero_add] at pay
  obtain ⟨k,fee,last,run⟩:=ChartNative.run C H weights front back ret (rawRackCommand a)
    (rawRackClean a) (reset.seq op) start (space j (by omega))
  have low:=resident.place.lowerZoneNativeRack legal
  have hr:=res.room
  have zGrow:=frame.alloc
  have upper : Low32.Chrono.Tint.Alumni.block a.tab u+physical u.n≤z.index (header a.tab+1) := by
    unfold Low32.Chrono.Tint.Alumni.block
    unfold Reroll.control Deck.key at p
    omega
  refine ⟨z,S',j,k+1,run,by omega,table,new,upper,pay,frame.result.trans routed.result,?_,?_⟩
  · intro i l h
    have r := resident.place.mask
    exact (frame.keep _ (by omega) (by omega) (by omega)).trans (routed.keep _ (by omega) (by omega) (by omega))
  have relax (v : Nat) (v0 : v≤n+k) :
      v≤n+(Reroll.amount a.tab u.n+Polish.fee a u.n (h.board.old.length+2*h.board.new.length) j) := by omega
  exact ⟨⟨by change ret≤_;omega,fun i=>relax _ (last.moves.2 i)⟩,relax _ last.prog,
    relax _ last.rows,relax _ last.pairs,relax _ last.columns⟩

#print axioms rawRack
end WordRAM.FieldCPU.ContactPolish
