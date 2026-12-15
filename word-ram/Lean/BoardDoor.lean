import BoardPriceWinner
/-!
# The actual reversed entrance is a pre-certified old BR4 word

Only the singleton *exit* shape is used; no bound on the inside length.
The surviving side, its gate, the terminal tip, and the old unique
matching come from the raw Diary and old normalized Station.
-/
namespace PortChart.Exit.Station
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine BoardCalendar ParityBR ParitySenderCuts
open RebuildMove (bud tip)
open ForestLine (Touch)
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {i j k g r e p t d : Nat} {l : Log F P} {a : Diary} {L : List Nat}
  (h : Station sc u s w) (mk : k∈w.cs) (pay : w.falling s.desk s.mark k = true)
local notation "D" => (bud h.board.w k)
local notation "T" => (tip h.board.w k)
local notation "A" => s.desk.s
local notation "B" => (s.desk.s.g.block D)
local notation "Y" => (s.desk.s.entry D)
local notation "W" => (w.wires s.desk)

structure Door (h : Station sc u s w) (k : Nat) (L : List Nat) : Prop where
  nd : L.Nodup
  gate : s.desk.s.entry (bud h.board.w k) ∈ L
  terminal : tip h.board.w k ∈ L
  diff : s.desk.s.entry (bud h.board.w k) ≠ tip h.board.w k
  reach : ∀ i∈L, i∈h.board.w.panel ∧ w.sets k i=true
  unique : ParityBR.Unique (w.wires s.desk)
    (stays L (· = s.desk.s.entry (bud h.board.w k)))
  odd : ∀ j∈w.cs, 0<w.q j → ParitySenderCuts.Odd (w.sets j) L

include h mk pay
theorem door (cards : Cards u s w a) (out : a.J D = [D]) :
    Door h k (a.I D) := by
  have v := h.armed.ready.live
  have send := (h.flag mk pay).2
  have prior := (h.returning mk pay).1
  obtain ⟨inGate,path,_,inc⟩ := cards.ports.enter _ _ send prior
  have both := (cards.saved.fork _ _ send prior k mk).1
  rw [out] at both
  have dis : T ≠ D := by
    intro eq
    have yes : w.sets k T = true := (h.escrow.toNetwork.tipData mk).2
    rw [eq, (h.escrow.marks _ _ (h.flag mk pay).1).2.2 _ mk] at yes
    contradiction
  have term : T ∈ a.I D := by
    change (if w.sets k (w.link k).1 then (w.link k).1 else (w.link k).2) ∈ a.I D
    change (if w.sets k (w.link k).1 then (w.link k).1 else (w.link k).2) ≠
      (if w.sets k (w.link k).1 then (w.link k).2 else (w.link k).1) at dis
    change ((w.link k).1 ∈ a.I D ++ [if w.sets k (w.link k).1 then (w.link k).2 else
      (w.link k).1] ↔ (w.link k).2 ∈ a.I D ++ [if w.sets k (w.link k).1 then (w.link k).2 else
      (w.link k).1]) at both
    simp only [List.mem_append,List.mem_singleton] at both
    split <;> grind
  have gateLive := v.bound _ (v.book.entrance send prior).1
  have apart : Y ≠ T := by
    intro eq
    
    have hit : Touch s.desk.shelf.M (father s.desk D) Y := v.links _ _ send prior
    rw [eq] at hit
    have same := cards.secure.enclosed h.escrow.toNetwork v.sparse mk _ hit.symm
    have slot : (A).g.block T = B := ((h.tagAll mk pay
      (h.escrow.toNetwork.tipData mk).1).mp (h.escrow.toNetwork.tipData mk).2).1
    exact Nat.ne_of_lt (v.book.parent _ _ send prior).2.1
      (congrArg (A).depth (same.symm.trans slot))
  refine ⟨path.nd,inGate,term,apart,?_,path.child.unique,?_⟩
  · intro i mi
    have live : i∈s.desk.shelf.axes := by
      by_cases eq : i=Y
      · exact eq.symm ▸ gateLive
      obtain ⟨mate,M,_⟩ := path.child.unique
      exact (Shelf.places v.sparse (M.edge i ⟨mi,eq⟩).1).1
    exact ⟨h.rowOrder.mem_iff.mp live,(h.tagAll mk pay live).mpr
      ⟨(inc i mi).1,fun eq => (inc i mi).2.1 (by rw [out]; exact List.mem_singleton.mpr eq)⟩⟩
  intro j mj positive
  exact cards.traces.entryOdd _ ⟨j,mj,positive,rfl⟩ _ _ send prior

#print axioms door
end PortChart.Exit.Station
