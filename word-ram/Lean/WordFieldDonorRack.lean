import WordFieldDonorRackCode
import WordFieldDonorRackBundle
import WordFieldDonorRetainedRack
import WordGaugeDeckForce

/-! The numeric contact-rack setup runs the original canonical reindexing
on the consumed physical spool and then the native gate passes. In
particular, the tables produced here are not supplied by an oracle. -/
namespace WordRAM.FieldCPU.ContactPolish
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open ChartNative (Clean code)
open PortChart (Atom instr block initialLabels)
open PortGauge
open PortClip (Live)
open RollKernel (Recipe)
open FiveBound (width)
open PortChart.Exit (Harvest)
open TensorBlocks (Table)
open ParityPriceDigits (count)
open PortBill (physical)
open StencilPort (header)
open StencilStartup (directory)

set_option maxRecDepth 9500
set_option maxHeartbeats 2700000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {b f l n ret : Nat} {x y : Ctrl F P}
  {S : FiveStore.Store F} {h : Harvest F P}
  {r₀ : PortRoster.Roster} {d₀ : PortPivot.Bid} {v : PortPrefix.Book F P}
  {xs : List Nat} {xs₀ : StencilPivotQueue.Pairs} {resume : Nat} {p₀ : Trim.Region}

theorem rackNative (a : Recipe .rect (2*l) (4*l+1)) (C : Codec F f) (H : File b)
    (weights : Ix b→Word b) (front back : List Code) (legal : u.Legal) (ok : h.Contact sc u)
    (spool : PortCopyWalk.Done a.tab u d₀ (initialLabels u h.board.B) v S x r₀ h xs xs₀ resume y)
    (resident : Trim.Resident a.tab u h.board p₀ y)
    (start : Start (code (rackCommand a) front ret back) u (jump y front.length) n)
    (retOk : ret≤n)
    (room : ∀j, j*width u.n≤2*(h.board.old.length+2*h.board.new.length) →
      Small b (n+(Polish.pivotFee a.tab u.n (count u)+Polish.fee a u.n (h.board.old.length+2*h.board.new.length) j))) :
    ∃ z S' j k,Run C ⟨image b C u,weights⟩ (code (rackCommand a) front ret back)
        (state C H (jump y front.length)) (.step (state C H (jump z ret))) k ∧
      k≤Polish.pivotFee a.tab u.n (count u)+Polish.fee a u.n (h.board.old.length+2*h.board.new.length) j+1 ∧
      FiveStore.eval S'=h.board.table ∧ Live a.tab u S' z ∧
      Low32.Chrono.Tint.Alumni.block a.tab u+physical u.n≤z.index (header a.tab+1) ∧
      j*width u.n+FiveStore.width S'≤2*(h.board.old.length+2*h.board.new.length) ∧
      PortBatchArchive.Banks a.tab u d₀ (initialLabels u h.board.B') z ∧ z.result=y.result ∧
      (∀i,p₀.E≤i→i<p₀.R→z.index i=y.index i) ∧
      Start (code (rackCommand a) front ret back) u (jump z ret)
        (n+(Polish.pivotFee a.tab u.n (count u)+Polish.fee a u.n (h.board.old.length+2*h.board.new.length) j)) := by
  obtain ⟨w,reset,p',bank,live,_,res,keep⟩:=Trim.retainedNativeSource legal ok spool resident
  obtain ⟨z,S',j,op,table,pay,frame,new⟩:=Polish.cleanRun a ok (p'.bundleNativeRack legal) live (FiveStore.initial_exact _)
  have zero : FiveStore.width (FiveStore.initial (Polish.freshMatrix h))=0 := rfl
  rw [zero,Nat.zero_add] at pay
  obtain ⟨k,fee,last,run⟩:=ChartNative.run C H weights front back ret (rackCommand a)
    (rackClean a) (reset.seq op) start (room j (by omega))
  have lo := resident.place.lowerZoneNativeRack legal
  have ord := resident.place.order
  have step := resident.place.mask
  have room' : Low32.Chrono.Tint.Alumni.block a.tab u+physical u.n≤z.index (header a.tab+1) := by
    have q:=p'.room
    have r:=frame.alloc
    unfold Low32.Chrono.Tint.Alumni.block
    unfold Reroll.control Deck.key at ord
    omega
  refine ⟨z,S',j,k+1,run,by omega,table,new,room',pay,frame.banks bank (by omega) (by omega) (by omega),
    frame.result.trans res,fun i low hi=>(frame.keep _ (by omega) (by omega) (by omega)).trans (keep _ low hi),?_⟩
  have grow (v : Nat) (v0 : v≤n+k) :
      v≤n+(Polish.pivotFee a.tab u.n (count u)+Polish.fee a u.n (h.board.old.length+2*h.board.new.length) j) := by omega
  exact ⟨⟨by change ret≤_;omega,fun i=>grow _ (last.moves.2 i)⟩,
    grow _ last.prog,grow _ last.rows,grow _ last.pairs,grow _ last.columns⟩

#print axioms rackNative
end WordRAM.FieldCPU.ContactPolish
