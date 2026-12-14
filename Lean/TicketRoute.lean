import Explore

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Executable route extraction and basis update after an immediate
fold. The parent walk uses the original forest. Its input and output
lists are read using the contracted gate and fresh labels. No panel,
collision, choice of coordinates or proof of feasibility is evaluated. -/
namespace TicketRoute
open Lean.Grind ParityCode ParityPrice ParityGrowthSolve ParityBud ParityGuard
  ParitySenderTrack ParitySenderPair ParityCollision ParityExplore
  ImmReady ParityGrowthFork
variable {F P : Type} (u : Input F P) (z : Result P)

def arm (x : Nat) :=
  let g := ImmData.gate z
  let out := ImmAtlas.output (T u) g (ImmData.child z)
  let t := ParityRaw.trace u z.forest x
  out t.1 ++ t.2.flatMap (fun y => [ImmAtlas.input z.forest g (D u) (y/2)] ++ out y)

def route (i j : Nat) := arm u z i ++ arm u z j

def basis (t : ParityInit.Table Nat F) (i j : Nat) :=
  ParityBare.swap t.B t.N (route u z i j)

theorem reverse (t : ParityInit.Table Nat F) (i j : Nat) :
    basis u z t i j = basis u z t j i := by
  have eq (x : Nat) : x ∈ route u z i j ↔ x ∈ route u z j i :=
    List.perm_append_comm.mem_iff
  have take : (fun x => decide (x ∈ route u z i j)) =
      (fun x => decide (x ∈ route u z j i)) := by funext x; simp only [eq]
  have stay : (fun x => decide (x ∉ route u z i j)) =
      (fun x => decide (x ∉ route u z j i)) := by funext x; simp only [eq]
  rw [basis,basis,ParityBare.swap,ParityBare.swap,ParityBare.stay,ParityBare.stay,
    ParityBare.take,ParityBare.take,take,stay]

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableEq P] [DecidableLE P]
  (sc : Scalars P)

def attempt (t : ParityInit.Table Nat F) (z : Result P) : Option (List Nat × List Nat) :=
  if immediate z then
    (ImmRun.perform u sc t z).bind fun y =>
      (RawStep.inspect u t z y).bind fun ij =>
        let (i,j) := ij
        let f := RawStep.frame u t z y
        if f.role i = .plus ∧ f.role j = .plus ∧
            ParityRaw.base u z.forest i ≠ ParityRaw.base u z.forest j then
          some (t.B,basis u z t i j)
        else none
  else none

def step :=
  match ParityEncounter.run u sc with
  | .merge t z => attempt u sc t z
  | _ => none

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u sc} (w : Packet.Ticket u sc)

theorem exactArm (i : Nat) (si : w.p.g.role i = .plus) :
    ParitySenderTrack.run w.p.atlas i = arm u w.z i := by
  have eq : track w.p.units i = ParityRaw.trace u w.z.forest i := by
    rw [track,Explore.climbEq w _ _ _ si,w.hit.heights,Explore.name w i (Explore.real w i si)]
    rfl
  simp only [ParitySenderTrack.run,eq,ParitySenderTrack.arm,tail,w.hit.outlet,w.hit.inlet,arm]

theorem exactBasis (i j : Nat) (si : w.p.g.role i = .plus) (sj : w.p.g.role j = .plus) :
    ParityBare.swap w.p.B w.p.N (path w.p.atlas i j) = basis u w.z w.t i j := by
  rw [path,exactArm w i si,exactArm w j sj,w.hit.basis,w.hit.rest]
  rfl

theorem witness {t : ParityInit.Table Nat F} {z : Result P} {B B' : List Nat}
    (merge : ParityEncounter.run u sc = .merge t z)
    (done : attempt u sc t z = some (B,B')) :
    ∃ w : Packet.Ticket u sc, ∃ i j, meet w.p = some (i,j) ∧
      root w.p.units i ≠ root w.p.units j ∧ w.p.B = B ∧
      ParityBare.swap w.p.B w.p.N (path w.p.atlas i j) = B' := by
  rw [attempt] at done
  split at done
  case isFalse => contradiction
  rename_i now
  obtain ⟨h,y,run,checked⟩ := ImmRun.from_input u sc merge now
  have perform : ImmRun.perform u sc t z = some y := by
    simpa only [ImmRun.run,merge,now,↓reduceIte] using run
  obtain ⟨i,j,query,p,hit⟩ := PickStep.choose u sc h now y checked
  simp only [perform,Option.bind_some,query] at done
  split at done
  case isFalse => contradiction
  rename_i yes
  obtain ⟨si,sj,ne⟩ := yes
  have a : p.g.role i = .plus := by rw [hit.coords]; exact si
  have b : p.g.role j = .plus := by rw [hit.coords]; exact sj
  let k : Packet.Ticket u sc := ⟨t,z,y,i,j,p,h,now,perform,checked,query,hit⟩
  have diff : root p.units i ≠ root p.units j := by
    rw [Explore.raw k _ hit.first a,Explore.raw k _ hit.second b]
    exact ne
  obtain ⟨pre,post⟩ := Prod.mk.inj (Option.some.inj done)
  rcases hit.branch with ⟨_,m|m⟩|⟨_,_,bad⟩
  · exact ⟨k,i,j,m,diff,hit.basis.trans pre,(exactBasis k i j a b).trans post⟩
  · exact ⟨k,j,i,m,Ne.symm diff,hit.basis.trans pre,
      (exactBasis k j i b a).trans ((reverse u z t j i).trans post)⟩
  exact (bad ⟨hit.outside,a,b⟩).elim


/-- On an immediate fold, the executable test succeeds exactly when the
certified scan joins distinct trees. In particular progress cannot
be hidden by refusing a cross-root scan. -/
theorem complete {t : ParityInit.Table Nat F} {z : Result P}
    (merge : ParityEncounter.run u sc = .merge t z) (now : immediate z = true) :
    ∃ k : Packet.Ticket u sc, k.t = t ∧ k.z = z ∧
      ((step u sc).isSome = true ↔
        ∃ i j, meet k.p = some (i,j) ∧ root k.p.units i ≠ root k.p.units j) := by
  obtain ⟨h,y,run,checked⟩ := ImmRun.from_input u sc merge now
  have perform : ImmRun.perform u sc t z = some y := by
    simpa only [ImmRun.run,merge,now,↓reduceIte] using run
  obtain ⟨i,j,query,p,hit⟩ := PickStep.choose u sc h now y checked
  let k : Packet.Ticket u sc := ⟨t,z,y,i,j,p,h,now,perform,checked,query,hit⟩
  refine ⟨k,rfl,rfl,?_⟩
  change _ ↔ ∃ x y, meet p = some (x,y) ∧ root p.units x ≠ root p.units y
  simp only [step,merge,attempt,now,↓reduceIte,perform,Option.bind_some,query,←hit.coords]
  split
  next yes =>
    obtain ⟨si,sj,ne⟩ := yes
    have diff : root p.units i ≠ root p.units j := by
      rw [Explore.raw k _ hit.first si,Explore.raw k _ hit.second sj]
      exact ne
    rcases hit.branch with ⟨_,m|m⟩|⟨_,_,bad⟩
    · exact iff_of_true rfl ⟨i,j,m,diff⟩
    · exact iff_of_true rfl ⟨j,i,m,Ne.symm diff⟩
    exact (bad ⟨hit.outside,si,sj⟩).elim
  next no =>
    refine iff_of_false Bool.false_ne_true ?_
    rintro ⟨x,y,found,diff⟩
    rcases hit.branch with ⟨s,m|m⟩|⟨m,_⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (found.symm.trans m))
      apply no
      refine ⟨s.2.1,s.2.2,?_⟩
      rwa [Explore.raw k _ hit.first s.2.1,Explore.raw k _ hit.second s.2.2] at diff
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (found.symm.trans m))
      apply no
      refine ⟨s.2.1,s.2.2,?_⟩
      rw [Explore.raw k _ hit.first s.2.1,Explore.raw k _ hit.second s.2.2] at diff
      exact Ne.symm diff
    rw [m] at found
    contradiction

#print axioms reverse
#print axioms exactArm
#print axioms exactBasis
#print axioms witness
#print axioms complete
end TicketRoute
