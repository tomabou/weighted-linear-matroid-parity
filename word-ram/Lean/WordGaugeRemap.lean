import WordGaugeRoom
namespace PortChart.Exit.Doorway.Resident
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine BoardCalendar ParityBR ParitySenderCuts
open RebuildMove (bud tip)
open ForestLine (Touch)
open ParityNonzero BoardWalk Station
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [Std.IsLinearOrder P] [OrderedAdd P]
    {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
    {i j k l g t r e N : Nat} {L rows cols : List Nat} {h : Station sc u s w}
    {q : Tiles} {G : Graph Nat}

variable {S : FiveStore.Store F} {top : Nat} {name : Nat→Nat}

/-- Inverse only on live addresses. This is for specifying the output; the
matching machine itself requires no inverse-name oracle. -/
def who (s : Frontline F P) (name : Nat→Nat) (a : Nat) :=
  (s.desk.shelf.axes.find? (fun i => name i == a)).getD 0

theorem back (v : WordField.Indexed s name top) {i : Nat} (hi : WordField.live s i) :
    who s name (name i) = i := by
  generalize eq : (s.desk.shelf.axes.find? (fun j=>name j == name i))=x
  unfold who
  rw [eq]
  cases x with
  | none => exact False.elim (by simpa using (List.find?_eq_none.mp eq) i hi)
  | some j => exact v.inj j i (List.mem_of_find?_eq_some eq) hi (beq_iff_eq.mp (List.find?_some (p:=fun j=>name j == name i) eq))

def transport (s : Frontline F P) (name m : Nat→Nat) (a : Nat) : Nat :=
  name (m (who s name a))

theorem forward (m : Nat→Nat) (v : WordField.Indexed s name top) {i : Nat} (hi : WordField.live s i) :
    transport s name m (name i) = name (m i) := by
  rw [transport,back v hi]

theorem remap (v : WordField.Model s name top S) {m : Nat→Nat}
    (a : ∀i∈rows,WordField.live s i) (b : ∀i∈cols,WordField.live s i)
    (o : Only s.desk.shelf.M rows cols m) :
    Only (FiveStore.eval S) (rows.map name) (cols.map name) (transport s name m) := by
  constructor
  · constructor
    · intro y hy
      obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hy
      obtain ⟨p,r,z⟩:=o.1.row i hi
      rw [forward m v.toIndexed (a _ hi),forward m v.toIndexed (b _ p),r,←v.eq _ (a _ hi) _ (b _ p)]
      exact ⟨List.mem_map_of_mem p,rfl,z⟩
    intro y hy
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hy
    obtain ⟨p,r⟩:=o.1.col i hi
    rw [forward m v.toIndexed (b _ hi),forward m v.toIndexed (a _ p),r]
    exact ⟨List.mem_map_of_mem p,rfl⟩
  intro z hz y hy
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hy
  let l := fun i => who s name (z (name i))
  have ro (i : Nat) (hi : i∈rows) :
      l i ∈ cols ∧ l (l i)=i ∧ s.desk.shelf.M i (l i)≠0 ∧ z (name i)=name (l i) := by
    obtain ⟨p,r,nz⟩:=hz.row (name i) (List.mem_map_of_mem hi)
    obtain ⟨j,mj,eq⟩:=List.mem_map.mp p
    have lh : l i=j:=by unfold l;rw [←eq,back v.toIndexed (b _ mj)]
    rw [lh, v.eq _ (a _ hi) _ (b _ mj),eq]
    exact ⟨mj,by unfold l;rw [eq,r,back v.toIndexed (a _ hi)],nz,rfl⟩
  have co (i : Nat) (hi : i∈cols) : l i ∈ rows ∧ l (l i)=i := by
    obtain ⟨p,r⟩:=hz.col (name i) (List.mem_map_of_mem hi)
    obtain ⟨j,mj,eq⟩:=List.mem_map.mp p
    have lh : l i=j:=by unfold l;rw [←eq,back v.toIndexed (a _ mj)]
    rw [lh]
    exact ⟨mj,by unfold l;rw [eq,r,back v.toIndexed (b _ hi)]⟩
  have eq:=o.2 l ⟨fun j mj=>⟨(ro j mj).1,(ro j mj).2.1,(ro j mj).2.2.1⟩,co⟩ i hi
  rw [(ro i hi).2.2.2,eq,forward m v.toIndexed (a _ hi)]

theorem distinct (v : WordField.Indexed s name top) (nd : (rows++cols).Nodup)
    (a : ∀i∈rows,WordField.live s i) (b : ∀i∈cols,WordField.live s i) :
    (rows.map name++cols.map name).Nodup := by
  have live (i : Nat) (z : i∈rows++cols) := (List.mem_append.mp z).elim (a i) (b i)
  rw [←List.map_append,List.Nodup,List.pairwise_map]
  exact List.Pairwise.imp_of_mem (fun {i j} hi hj ne eq => ne (v.inj i j (live i hi) (live j hj) eq)) nd

#print axioms remap
end PortChart.Exit.Doorway.Resident
