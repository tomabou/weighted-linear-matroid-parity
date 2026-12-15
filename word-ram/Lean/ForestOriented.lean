import ForestReceipt
import ForestBasis

/-! Recover the *ordered* pair returned by the abstract scanner using
only the raw line roster and the pair of indices it hit. The argument
works by comparing all accepted slots, not only by uniqueness up to
reversal. Consequently subsequent pivot and copy lists have the same
order without commutativity assumptions on implementations. -/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ForestLine.Executable ParityExplore ParitySenderTrack ParitySenderPair
  ParityGuard ParitySenderScan
variable {F P : Type} {u : Input F P}

namespace Executable.Ticket

def direct (e : Ticket F P) (x : Nat) :=
  if x = e.b.i then some (e.b.i,e.b.j)
  else if x = e.b.j then some (e.b.j,e.b.i)
  else none

def orientation (e : Ticket F P) : Nat × Nat :=
  ((e.b.state.R.filterMap e.direct).head?).getD (e.b.i,e.b.j)

end Executable.Ticket

namespace Executive.Packet
variable {V : Type}
theorem scanLaw (ls : List Nat) (f g : Nat → Option V) (p : V → Bool)
    (eq : ∀ i ∈ ls, (f i).filter p = g i) :
    (ls.filterMap f).find? p = (ls.filterMap g).head? := by
  induction ls with
  | nil => rfl
  | cons i is ih =>
    rw [List.filterMap_cons,List.filterMap_cons,←eq i List.mem_cons_self]
    have rest := ih (fun _ m => eq _ (List.mem_cons_of_mem _ m))
    cases h : f i with
    | none => exact rest
    | some v =>
      cases t : p v <;> simp [Option.filter,t,rest]

variable [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} (k : Packet u sc) {i j l : Nat}

theorem slotFirst (h : ParitySenderScan.slot k.p.atlas k.p.pts l = some (i,j)) :
    l = i := by
  by_cases s : k.p.g.role l = .plus
  · cases f : k.p.pts.find? (wanted k.p.units (k.p.atlas.shift - key k.p.units l)) with
    | none => simp [ParitySenderScan.slot,s,f] at h
    | some r =>
      by_cases g : k.p.g.block l = k.p.g.block r <;>
        simp [ParitySenderScan.slot,s,f,g] at h
      exact h.1
  simp [ParitySenderScan.slot,s] at h

theorem admitted (st : Strong k.p.g i j) (a : k.p.graph.edge i j) :
    (ParitySenderScan.slot k.p.atlas k.p.pts i).filter (check k.p.dual) = some (i,j) := by
  obtain ⟨x,_,h⟩ := List.mem_filterMap.mp (complete k.p.atlas k.valid.live st a)
  have eq := k.slotFirst h
  subst x
  rw [h,Option.filter,(ParitySenderScan.test k.p.dual (dis k.valid)).mpr a]
  rfl

theorem orderedAt (m : i ∈ k.p.pts) :
    (ParitySenderScan.slot k.p.atlas k.p.pts i).filter (check k.p.dual) = k.raw.direct i := by
  have h := k.cert.strong k.landed k.valid
  have rev : Strong k.p.g k.raw.b.j k.raw.b.i := ⟨Ne.symm h.1.1,h.1.2.2,h.1.2.1⟩
  have red : k.p.graph.edge k.raw.b.j k.raw.b.i := Post.reverseContact h.2
  rw [Ticket.direct]
  split
  next e => subst i; exact k.admitted h.1 h.2
  next ei =>
    split
    next e => subst i; exact k.admitted rev red
    next ej =>
      cases f : ParitySenderScan.slot k.p.atlas k.p.pts i with
      | none => rfl
      | some a =>
        obtain ⟨x,y⟩ := a
        cases testAt : check k.p.dual (x,y) with
        | false => simp [Option.filter,testAt]
        | true =>
          have ed := (ParitySenderScan.test k.p.dual (dis k.valid)).mp testAt
          have st := sound k.p.atlas (pts:=k.p.pts) (x:=x) (y:=y)
            (List.mem_filterMap.mpr ⟨i,m,f⟩)
          have u' := ParitySenderTrack.collision k.p.atlas st.2.1 st.2.2 h.1.2.1 h.1.2.2
            st.1 h.1.1 ed h.2
          exact False.elim (u'.elim (fun a => ei ((k.slotFirst f).trans a.1))
            (fun a => ej ((k.slotFirst f).trans a.1)))

theorem ordered : meet k.p = some (k.raw.orientation.1,k.raw.orientation.2) := by
  have eq : meet k.p = (k.raw.b.state.R.filterMap k.raw.direct).head? :=
    scanLaw k.p.pts (ParitySenderScan.slot k.p.atlas k.p.pts) k.raw.direct
      (check k.p.dual) (fun _ m => k.orderedAt m)
  have a := k.found
  rw [eq] at a ⊢
  rw [Ticket.orientation]
  cases m : (k.raw.b.state.R.filterMap k.raw.direct).head? with
  | none => exact False.elim (a m)
  | some p => rfl

#print axioms scanLaw
#print axioms slotFirst
#print axioms admitted
#print axioms orderedAt
#print axioms ordered

end Executive.Packet
end ForestLine
