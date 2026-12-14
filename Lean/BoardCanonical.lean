import BoardAtlasView
/-!
# Canonical local constituent keys

This removes the external census and equal-child-key assumptions.
The old list minus the chosen normal determines all child keys, even at
simultaneous price events. Routes affect only the advertised port lists.
-/
namespace PortChart.Exit.Station
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine RebuildBorderShape RebuildRep BoardCalendar ParityBR ParitySenderCuts BoardWalk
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
variable {δ : Lex P} {q : Tiles} {graph0 : ParityBR.Graph Nat} {xs : Legs}
  {children : Nat→Bool}
  (same : (l.tick δ).desk=s.desk)
  (u0 : Calibration l h.board k r g mk sc δ) (lay : Inside q graph0 h.board k g)
  (run : Thread (l.before h.board δ) h.board k g r mk sc δ q pool e p xs)
local notation "Z" => (l.openArm h.board k mk δ q pool r p xs)
local notation "B" => (s.desk.s.g.block D)
local notation "Tag" => (remarks l D s.mark q pool (occupied w k q.key))
open PortController
local notation "Rest" => (forgetKey w k)
local notation "Key" => (splitKey u w k)
local notation "New" => (splitPool u w k)
variable (top : Topology w) (even : u.m%2=0)
  (routes : Nat→List Nat)
include h mk pay same u0 top q pool xs p


omit pay in
theorem cohortActual : Cohort h k (Key) := by
  have v := h.shellAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) mk same u0 top
  intro j mj ne _ i _ y _ _ _ x z
  exact v.sameBlock (h.escrow.unique.mem_erase_iff.mpr ⟨ne,mj⟩)
    (Reopen.cabin_iff.mpr (.inl x)) (Reopen.cabin_iff.mpr (.inl z))

include even in
theorem censusActual : Census h k (Key) ((New) routes) := by
  have v := h.shellAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) mk same u0 top
  refine ⟨fun _ m _=>v.rootBlock even m,?_,?_⟩
  · intro j mj _
    obtain ⟨a,b⟩ := v.gateSide (k:=j) mj
    exact v.sameBlock mj a b
  intro index used
  obtain ⟨j,mj,old,eq⟩ := occupiedAt.mp used
  obtain ⟨z,e,_,mz⟩ := v.gateTop (k:=j) mj
  have on := ((v.headKey_iff).mp e).2
  have addr : index=grand u+z := by
    rw [←eq,splitKey,Reopen.block]
    change (match Reopen.headKey (Rest) ((Rest).link j).1 with
      | some r=>grand u+r | none=>((Rest).link j).1/2) = _
    rw [e]
  rw [addr]
  rw [splitPoolAt]
  have bud : Reopen.cabin (Rest) z (w.stalk z)=true := Reopen.cabin_iff.mpr (.inr rfl)
  have axis : w.stalk z ∈ (Z).desk.shelf.axes := v.budAxis mz.1
  refine ⟨z,mz.1,rfl,h.cabinIn mk pay u0 mz.1 on old axis bud,
    (v.blockAt even axis).mpr (v.headKey_iff.mpr ⟨mz,bud⟩),fun _ n=>v.outside mz n,?_⟩
  intro x live dear
  have ax : x∈(Z).desk.shelf.axes := (h.hereAfter mk u0).mpr ⟨h.rowOrder.mem_iff.mpr live,dear⟩
  constructor
  · intro hit
    have sign : Reopen.cabin (Rest) z x=true := Reopen.cabin_iff.mpr (.inl hit)
    refine ⟨h.cabinIn mk pay u0 mz.1 on old ax sign,
      (v.blockAt even ax).mpr (v.headKey_iff.mpr ⟨mz,sign⟩),?_⟩
    intro same
    exact Bool.false_ne_true ((v.exclusive mz.1).1.symm.trans (by rw [same] at hit;exact hit))
  rintro ⟨_,a,ne⟩
  have found := (v.headKey_iff.mp ((v.blockAt even ax).mp a)).2
  exact (Reopen.cabin_iff.mp found).resolve_right ne

#print axioms cohortActual
#print axioms censusActual
end PortChart.Exit.Station
