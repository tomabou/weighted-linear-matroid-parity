import WordGaugeDFS
import WordAddressPrice
import WordSourceReach
/-! Compact phase starts have canonical, dense link addresses; no link list or per-tag orientation oracle. -/
namespace WordOrbit.Packed
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open PortLedger (Record)
open WordRelative.Source Reopen WordOrbit.Address
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 7600
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {bill : Bill} {D E G : Record} {bs : List Bill}
  {N i j k d n : Nat} {s : Frontline F P} {w v : Books P}
  {T : TensorBlocks.Table} {c : Cursor sc u}

open ParityBud (ends)
def Dense (n : Nat) (w : Books P) :=
  w.cs=List.range w.cs.length ∧ ∀ k∈w.cs,w.link k=(n+2*k,n+2*k+1)

theorem packed {g : Shelf F} (a : Compact.Indexed n g w) :
    Dense n (Compact.accounts n w) := by
  constructor
  · change w.cs.map (Compact.cut w).put=List.range (w.cs.map (Compact.cut w).put).length
    rw [List.length_map,List.range_eq_range']
    exact Compact.Alias.ordered 0 a.keys
  intro k hk
  obtain ⟨j,m,rfl⟩:=List.mem_map.mp hk
  rw [Compact.accounts,Compact.gate _ _ m]
  exact Prod.ext (a.links m).1 (a.links m).2

theorem start (ok : Good T sc u (boot T sc u)) :
    Dense (span u) (seed ok).x.book := ⟨rfl,fun _ m=>nomatch m⟩

theorem renew (c : Cursor sc u) :
    Dense (span u) (after c).book :=
  let r := (cycle c).1.restart
  packed (Compact.Indexed.station r.present.base r.present.even)

theorem bound {i : Nat} (h : Dense (span u) x.book) (r : Ready sc u x)
    (m : i∈axes x) : i<(axes x).length := by
  have a := Compact.Indexed.station r.state.mounted.st r.state.even
  have e := a.all.length_eq
  rw [Compact.count,Compact.capacity] at e
  rw [←a.all.mem_iff] at m
  rw [←e]
  rcases List.mem_append.mp m with mr|md
  · exact Nat.lt_of_lt_of_le (List.mem_range.mp mr) (by omega)
  change i∈ends (x.book.cs.map x.book.link) at md
  have sub (ks : List Nat) (hs : ks ⊆ x.book.cs) (mm : i∈ends (ks.map x.book.link)) :
      i<span u+2*x.book.cs.length := by
    induction ks with
    | nil => contradiction
    | cons k ks ih =>
      have mk := hs (List.mem_cons_self ..)
      have lt := List.mem_range.mp (h.1 ▸ mk : k∈List.range x.book.cs.length)
      rw [List.map_cons,h.2 _ mk] at mm
      change i∈(span u+2*k) :: (span u+2*k+1) :: ends (ks.map x.book.link) at mm
      rcases List.mem_cons.mp mm with rfl|m
      · omega
      rcases List.mem_cons.mp m with rfl|m
      · omega
      exact ih (fun _ v=>hs (List.mem_cons_of_mem _ v)) m
  exact sub _ (List.Subset.refl _) md

#print axioms renew
#print axioms bound
end WordOrbit.Packed
