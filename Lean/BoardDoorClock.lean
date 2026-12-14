import BoardDoorRoute
import PortChartInk
/-!
During an actual clock step every positive-cut test on the reversed
entrance is unchanged, empty, or covers the whole word. Hence BR4 and
a concrete old mate survive even when several old clocks reach zero.
-/
namespace PortChart.Exit.Station
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine BoardCalendar ParityBR ParitySenderCuts BoardWalk
open RebuildMove (bud tip)
open ForestLine (Touch)
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {i j k g r e p t d : Nat} {l : Log F P} {a : Diary} {L : List Nat}
  (h : Station sc u s w) (mk : k∈w.cs) (pay : w.falling s.desk s.mark k = true)
local notation "D" => (bud h.board.w k)
local notation "T" => (tip h.board.w k)
local notation "A" => s.desk.s
local notation "Y" => (s.desk.s.entry D)
local notation "W" => (w.wires s.desk)
variable {key mate : Nat → Nat} {pool : Nat → Roster}
variable {δ : Lex P} {h} (v : Door h k L)
local notation "Next" => (w.tick s.desk s.mark δ)
local notation "G" => (Books.wires (w.tick s.desk s.mark δ) (s.desk.bump δ))

include v mk pay

theorem Door.locations (mi : i∈L) :
    i∈s.desk.shelf.axes ∧ (A).g.block i=(A).g.block D ∧ i≠D := by
  obtain ⟨a,b⟩ := v.reach i mi
  exact ⟨h.rowOrder.mem_iff.mpr a,(h.tagAll mk pay (h.rowOrder.mem_iff.mpr a)).mp b⟩

theorem Door.triangle (mj : j∈w.cs) :
    (∀ i∈L,w.sets j i=true) ∨ (∀ i∈L,w.sets j i=false) ∨ (Next).q j=w.q j := by
  obtain ⟨z,_,mask,_,fixed⟩ := h.ports.owner h.escrow.toNetwork (h.flag mk pay).1 δ
  by_cases on : j=z
  · subst j
    left
    intro i mi
    obtain ⟨axis,block,diff⟩ := v.locations mk pay mi
    exact (mask _ axis).mpr ⟨block,diff⟩
  right
  by_cases key : (A).g.block (w.link j).1=(A).g.block D
  · exact .inr (fixed _ mj on key)
  exact .inl (fun i mi=> Bool.eq_false_iff.mpr (fun m=>
    key ((h.escrow.atKey mj m).trans (v.locations mk pay mi).2.1)))

theorem Door.internal (mi : i∈L) (mj : j∈L) (diff : i≠j) :
    (W).edge i j ↔ (G).edge i j := by
  obtain ⟨ai,bi,_⟩ := v.locations mk pay mi
  obtain ⟨aj,bj,_⟩ := v.locations mk pay mj
  exact h.ports.tickEdge h.escrow.toNetwork ((congrArg s.mark bi).trans (h.flag mk pay).1)
    ai aj (bi.trans bj.symm) diff

theorem Door.forward :
    Transfer.Quotas (W) (G) (stays L (· = Y)) id := by
  rintro _ ⟨j,mj,pos,rfl⟩
  rcases v.triangle (δ:=δ) mk pay mj with full|none|same
  · exact .inr (.inl (fun _ m=>full _ m.1))
  · exact .inl (fun _ _ m _=>False.elim (Bool.false_ne_true ((none _ m.1.1).symm.trans m.2)))
  exact .inr (.inr ⟨_,⟨j,mj,same ▸ pos,rfl⟩,fun _ _=>Iff.rfl⟩)

theorem Door.backward :
    Transfer.Quotas (G) (W) (stays L (· = Y)) id := by
  rintro _ ⟨j,mj,pos,rfl⟩
  rcases v.triangle (δ:=δ) mk pay mj with full|none|same
  · exact .inr (.inl (fun _ m=>full _ m.1))
  · exact .inl (fun _ _ m _=>False.elim (Bool.false_ne_true ((none _ m.1.1).symm.trans m.2)))
  exact .inr (.inr ⟨_,⟨j,mj,same.symm ▸ pos,rfl⟩,fun _ _=>Iff.rfl⟩)

theorem Door.stored (read : Match (W) (stays L (· = Y)) mate) :
    Match (G) (stays L (· = Y)) mate :=
  Transfer.relay (f:=id) (fun _ => rfl) (fun _ m=>m) (fun _ m=>m)
    (fun _ mi _ mj ne => (v.internal mk pay mi.1 mj.1 ne).mp) (v.forward mk pay) read

theorem Door.clock (next : Station sc u (s.shift δ) (Next)) : Door next k L := by
  refine ⟨v.nd,v.gate,v.terminal,v.diff,v.reach,?_,?_⟩
  · exact Transfer.transfer (f:=id) (fun _ => rfl) (fun _=>Iff.rfl)
      (fun _ mi _ mj ne => v.internal mk pay mi.1 mj.1 ne)
      (v.forward mk pay) (v.backward mk pay) v.unique
  intro j mj pos
  rcases v.triangle (δ:=δ) mk pay mj with full|none|same
  · have eq : L.filter (w.sets j) = L := List.filter_eq_self.mpr full
    obtain ⟨mate,M,_⟩ := v.unique
    have even := ParityBR.even M (v.nd.erase Y) (fun _ m=>(v.nd.mem_erase_iff.mp m).symm)
      (fun _ m=>v.nd.mem_erase_iff.mpr (M.maps _ (v.nd.mem_erase_iff.mp m).symm).symm)
    rw [List.length_erase_of_mem v.gate] at even
    have len := List.length_pos_of_mem v.gate
    change Odd (w.sets j) L
    unfold Odd
    rw [popLength,eq]
    omega
  · intro ne
    exact False.elim (ne ((ParityTight.zero _).mpr (fun i mi=>Bool.eq_false_iff.mp (none i mi))))
  exact v.odd _ mj (same ▸ pos)

#print axioms Door.stored
#print axioms Door.clock
end PortChart.Exit.Station
