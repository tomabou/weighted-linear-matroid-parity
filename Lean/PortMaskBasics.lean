import PortSeedNative
import PortChartGaugePolishCard
import PortClipVacant
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Determine both orientation bits of a gate from old labels and
the actual selected sides, without any matching information. -/
namespace PortTwin
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)
open PortGauge.Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate)
open ParityInstall (Tags write build)
open PortChart.Replay (Untouched)
set_option maxHeartbeats 1900000
set_option maxRecDepth 6300
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {N M A J E k i j n : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {col rev : Bool}


namespace Masks
open PortChart.Exit (Harvest Books)
open ForestLine.Executable (Desk Proposal)
open PortGauge.Reroll (control)
open PortTwin.Seed (scratch)
open PortClipVacant (Pair Zero)
variable {h : Harvest F P} {w : Books P} {v b d r T U B Z H D N₀ W Q : Nat}
  {keys L X Y : List Nat} {g : Nat→Bool}

theorem orient (size : X.length=Y.length) (strong : ParitySelect.bias X Y p)
    (eq : inside p=g) :
    p.tipRow=decide ((Y.filter g).length < (X.filter g).length) := by
  have cnt (A : List Nat) :
      (A.filter p.mark).length+(A.filter (fun i=> !p.mark i)).length=A.length := by
    simpa only [List.length_append] using (ParityLayout.filter_split A p.mark).length_eq.symm
  have a:=cnt X
  have b:=cnt Y
  unfold ParitySelect.bias at strong
  rw [←eq]
  cases e:p.tipRow
  · have f : inside p=(fun i=> !p.mark i) := by funext i;simp [inside,flags,e]
    rw [f,eq_comm,decide_eq_false_iff_not];omega
  have f : inside p=p.mark := by funext i;simp [inside,flags,e]
  rw [f,eq_comm,decide_eq_true_eq]; exact strong

theorem symm (p : Gate Nat) :
    tip (ParityConnectGate.swapGate p)=tip p ∧ bud (ParityConnectGate.swapGate p)=bud p := by
  cases e:p.tipRow <;> simp [tip,bud,ParityConnectGate.swapGate,e]

theorem swap (g : Nat→Nat→Bool) (f : Nat→Gate Nat) (X Y : List Nat) (k : Nat) :
    let p:=ParityConnectSlots.prepare g f X Y k
    tip p=tip (f k) ∧ bud p=bud (f k) ∧ (p=f k ∨ p=ParityConnectGate.swapGate (f k)) := by
  dsimp only [ParityConnectSlots.prepare,ParityConnectGate.turn]
  split
  · exact ⟨rfl,rfl,.inl rfl⟩
  split
  · exact ⟨rfl,rfl,.inl rfl⟩
  exact ⟨(symm _).1,(symm _).2,.inr rfl⟩

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

theorem prior (ok : h.Contact sc u) (mem : k∈h.board.old) :
    let p := h.board.gate k
    let w := h.ledger
    p.row=(w.link k).1 ∧ p.col=(w.link k).2 ∧
    p.tipRow=w.sets k (w.link k).1 ∧ inside p=h.board.zones k := by
  have d := ok.phase.base.escrow.toNetwork
  have e := (h.ledger.retainedAt h.walk).mp mem
  have c := d.gateway h.walk e.1
  refine ⟨(d.unvisited mem).1,(d.unvisited mem).2,c.2.2.1,?_⟩
  funext i
  exact Bool.eq_iff_iff.mpr ((inside_eq _ _).trans (c.2.2.2.2 _))

theorem fresh (ok : h.Contact sc u) (mem : k∈h.board.new) :
    let p := h.board.active k
    let w := h.ledger
    let t := w.sets k (w.link k).1
    let b := h.front.desk.vacant+k
    tip p=(if t then 2*b else 2*b+1) ∧ bud p=(if t then 2*b+1 else 2*b) ∧
    p.tipRow=decide ((h.board.Y.filter (h.board.zones k)).length <
      (h.board.X.filter (h.board.zones k)).length) ∧
    inside p=h.board.zones k ∧ Pair b p.row ∧ Pair b p.col := by
  have d := ok.phase.base.escrow.toNetwork
  have e := (h.ledger.replaceAt h.walk).mp mem
  have c := d.gateway h.walk e.1
  have f := d.visited mem
  let b := h.front.desk.vacant+k
  have row : (h.board.gate k).row=2*b := by
    rw [show (h.board.gate k).row=_ from f.1]
    unfold ParityBare.door b;dsimp;omega
  have col : (h.board.gate k).col=2*b+1 := by
    rw [show (h.board.gate k).col=_ from f.2]
    unfold ParityBare.door b;dsimp;omega
  have mode : (h.board.gate k).tipRow=h.ledger.sets k (h.ledger.link k).1:=c.2.2.1
  have len := (PortForcedMatch.begin ok.exact.2.2.2.1 ok.annotation.only).paired.length_eq
  rw [List.length_map] at len
  have act : h.board.active k∈h.board.newGates := List.mem_map_of_mem mem
  have e := marks ok k mem
  have side := orient (X:=h.board.X) (Y:=h.board.Y) (by omega) (ok.annotation.plan.orient _ act) e
  have p := swap h.board.zones h.board.gate h.board.X h.board.Y k
  dsimp only
  refine ⟨p.1.trans ?_,p.2.1.trans ?_,side,e,?_⟩
  · rw [tip,mode,row,col]
  · rw [bud,mode,row,col]
  change Pair b (h.board.active k).row ∧ Pair b (h.board.active k).col
  have choice : h.board.active k=h.board.gate k ∨
      h.board.active k=ParityConnectGate.swapGate (h.board.gate k) := p.2.2
  rcases choice with eq|eq
  · rw [eq];exact ⟨.inl row,.inr col⟩
  rw [eq];exact ⟨.inr col,.inl row⟩

theorem vacant (ok : h.Contact sc u) (clear : Zero (eval s) L)
    (stock : ∀k∈h.board.new,h.front.desk.vacant+k∈L) :
    Vacant (eval s) h.board.newGates := by
  intro p a
  obtain ⟨k,m,rfl⟩ := List.mem_map.mp a
  obtain ⟨_,_,_,_,r,c⟩ := fresh ok m
  exact ⟨(clear _ (stock k m) _ c).1,(clear _ (stock k m) _ r).2⟩

#print axioms orient
#print axioms prior
#print axioms fresh
#print axioms vacant
end Masks
end PortTwin
