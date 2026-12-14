import BoardCensus
/-!
No record about the post-split incidence is supplied. The two
compacted dummy axes are deleted with their key and all new nonempty
children inherit exactly the top names from their local headers.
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
include h mk pay same

theorem readHead (c : Census h k q.key pool) (valid : occupied w k q.key i=true) :
    (Tag) (l.offset+i)=some (pool i).stem := by
  obtain ⟨j,mj,stem,entered,header,_,_⟩ := c.head _ valid
  have axis : (pool i).stem∈s.desk.shelf.axes :=
    stem.symm ▸ (h.escrow.stalk (List.mem_of_mem_erase mj)).1
  have known : l.desk.s.g.block (pool i).stem=l.desk.s.g.block D := by
    have a := ((h.tagAll mk pay axis).mp entered).1
    rw [←same] at a
    exact a
  rw [remarks,ite_eq_right (show ¬l.offset+i<l.offset by omega)]
  simp only [Nat.add_sub_cancel_left,valid,Bool.true_and,decide_eq_true_eq,known,header,and_self,
    ite_true]

omit pay mk in
theorem readName (label : (Tag) i=some d) :
    (i<l.offset ∧ i≠B ∧ s.mark i=some d) ∨
    ∃ j, i=l.offset+j ∧ occupied w k q.key j=true ∧ (pool j).stem=d := by
  unfold remarks at label
  dsimp only at label
  split at label
  next lt =>
    split at label
    · contradiction
    next away =>
      left
      refine ⟨lt,?_,label⟩
      rw [←same];exact away
  next high =>
    split at label
    next bit =>
      right
      exact ⟨i-l.offset,by omega,(Bool.and_eq_true _ _).mp bit |>.1, Option.some.inj label⟩
    contradiction

include u0
theorem splitMarks (c : Census h k q.key pool) (label : (Tag) i=some d) :
    d∈(Z).desk.shelf.axes ∧ (Z).desk.s.g.block d=i ∧ ∀ j∈w.cs.erase k,w.sets j d=false := by
  rw [h.hereAfter mk u0,h.addressAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) (r:=r) mk same]
  rcases h.readName same label with ⟨_,off,tag⟩|⟨j,addr,valid,stem⟩
  · obtain ⟨live,prior,blank⟩ := h.escrow.marks _ _ tag
    have different : (A).g.block d≠B := fun e=>off (prior.symm.trans e)
    rw [ite_eq_right different]
    exact ⟨⟨live,h.oldOutside mk different⟩,prior,fun j m=>blank j (List.mem_of_mem_erase m)⟩
  subst d
  obtain ⟨y,my,top,on,heading,clean,_⟩ := c.head _ valid
  obtain ⟨distinct,old⟩ := h.escrow.unique.mem_erase_iff.mp my
  have validM : (pool j).stem∈s.desk.shelf.axes := top.symm ▸ (h.escrow.stalk old).1
  have notSlot : ¬RebuildGeometry.slot h.board.w k (pool j).stem := by
    rw [top]
    exact RebuildGateGeometry.notOwn (w:=h.board.w) mk old distinct (RebuildMove.budSlot _ _)
  rw [ite_eq_left ((h.tagAll mk pay validM).mp on).1,heading]
  exact ⟨⟨validM,notSlot⟩,addr.symm,clean⟩

theorem netAgain (hold : Substantial s.desk s.mark w)
    (co : Cohort h k q.key) (c : Census h k q.key pool) :
    Network u (Z).desk (Tag) (forgetKey w k) := by
  refine ⟨h.newLayout mk,h.splitLocal mk pay same u0 hold co,h.escrow.unique.erase k,?_,?_,?_,?_,?_⟩
  · exact fun _ m=>h.splitWhole mk pay same c _ m
  · exact fun _ m=>h.splitInner mk pay same c m
  · exact fun _ m=>h.escrow.real _ (List.mem_of_mem_erase m)
  · exact fun _ m _ n=>h.escrow.own _ (List.mem_of_mem_erase m) _ (List.mem_of_mem_erase n)
  exact fun _ _ tag=>h.splitMarks mk pay same u0 c tag

#print axioms readHead
#print axioms readName
#print axioms netAgain
end PortChart.Exit.Station
