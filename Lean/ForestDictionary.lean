import ForestMarketGate

/-!
The physical route lists and receiver coordinates for the compressed
forest. A merged block uses the previously computed odd port route.
Every exterior unit still uses a singleton outlet and receiver.
-/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityPriceMotion ParityBud ParityGuard ForestLine.Executable ForestFirstPorts
variable {F P : Type} {u : Input F P}

namespace Executable.Choice

def receiver (c : Choice) (u : Input F P) (x : Nat) :=
  if c.inside x then bud u else mate x

def outlet (c : Choice) (u : Input F P) (x : Nat) :=
  if c.inside x then choiceRoute u c x else [x]

end Executable.Choice

namespace Post
variable [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {q : Post w} {x y g i k : Nat}
  {c : Choice} {s : Pulse P} {D : Nat → Nat}

theorem consumedAt (h : Readout c q) (inc : q.lines (x/2)) :
    c.outlet u x = choiceRoute u c x ∧ c.receiver u x = bud u := by
  rw [Choice.outlet,Choice.receiver,h.mask,ForestLine.inside inc]
  exact ⟨rfl,rfl⟩

theorem unconsumedAt (h : Readout c q) (ex : ¬q.lines (x/2)) :
    c.outlet u x = [x] ∧ c.receiver u x = mate x := by
  rw [Choice.outlet,Choice.receiver,h.mask,ForestLine.outside ex]
  exact ⟨rfl,rfl⟩

theorem outletInfo (v : ParityPriceEvent.Valid u sc t) (h : Readout c q)
    (m : q.Market s) (sx : x∈s.R) :
    x ∈ c.outlet u x ∧ ∀ i ∈ c.outlet u x,
      c.blockAt u i = c.blockAt u x ∧
        ∀ j, c.blockAt u i ≠ c.blockAt u j → (q.marketGraph s).edge i j → i∈s.R := by
  by_cases inc : q.lines (x/2)
  · rw [(consumedAt h inc).1]
    have p := exactChoice v h.chosen inc
    refine ⟨p.point,?_⟩
    intro i hi
    have z := p.within hi
    exact ⟨(groupBlock h (interiorGroup z)).trans (insideBlock h inc).symm,
      fun _ d a => outsidePort v h m z d a⟩
  rw [(unconsumedAt h inc).1]
  refine ⟨List.mem_cons_self,?_⟩
  intro i hi
  obtain rfl := List.mem_singleton.mp hi
  exact ⟨rfl,fun _ _ _ => sx⟩

theorem noGateCut (h : Readout c q) (ch : q.Chronicle c s) (r : q.Ranked c s D)
    (sx : x∈s.R) (pr : c.prev u t s (c.blockAt u x) = some i)
    (hk : k ∈ q.cs) : q.area k (c.receiver u x) ≠ true := by
  by_cases inc : q.lines (x/2)
  · rw [(consumedAt h inc).2]
    rcases q.every.mp hk with rfl|o
    · exact fun a => q.budOff (.inl (q.inSlot.mp a))
    rw [q.oldZone o]
    intro a
    simp [S] at a
    exact q.budOff (.inr (a.symm ▸ o))
  have ns : source t.B (x/2) ≠ true := fun src =>
    Option.some_ne_none _ (pr.symm.trans ((ch.rooted h r sx inc).mpr src))
  rw [(unconsumedAt h inc).2]
  rcases q.every.mp hk with rfl|o
  · intro a
    apply inc
    have mem := (ch.market.pattern.axes _ sx).1
    rw [←(partner x).1] at mem ⊢
    exact (q.interiorReal mem).mp (q.inSlot.mp a)
  rw [q.oldZone o]
  intro a
  simp [S,(partner x).1] at a
  exact ns (a.symm ▸ (enabled u t k o).2)

theorem inletInfo (v : ParityPriceEvent.Valid u sc t) (h : Readout c q)
    (ch : q.Chronicle c s) (r : q.Ranked c s D) (sx : x∈s.R)
    (pr : c.prev u t s (c.blockAt u x) = some i) :
    (q.marketGraph s).edge i (c.receiver u x) ∧
      c.blockAt u (c.receiver u x) = c.blockAt u x ∧
      c.receiver u x ∉ c.outlet u x := by
  by_cases inc : q.lines (x/2)
  · rw [insideBlock h inc,parentAt] at pr
    rw [(consumedAt h inc).1,(consumedAt h inc).2,insideBlock h inc]
    have np : q.parent ≠ none := by
      rw [h.parent] at pr
      intro eq; rw [eq] at pr; contradiction
    refine ⟨ch.pivot v h pr,groupBlock h (.inr ⟨np,.inr rfl⟩),?_⟩
    exact fun m => q.budOff (.inl ((exactChoice v h.chosen inc).within m))
  have ns := Bool.eq_false_iff.mpr (fun src =>
    Option.some_ne_none _ (pr.symm.trans ((ch.rooted h r sx inc).mpr src)))
  obtain ⟨j,eq,a⟩ := ch.ordinary r x sx inc ns
  rw [outsideBlock h (ch.market.pattern.axes _ sx).1 inc,eq] at pr
  cases pr
  rw [(unconsumedAt h inc).1,(unconsumedAt h inc).2]
  exact ⟨a.tight ch.market,equalBlock h (partner x).1,
    fun m => (partner x).2 (List.mem_singleton.mp m).symm⟩

#print axioms consumedAt
#print axioms unconsumedAt
#print axioms outletInfo
#print axioms noGateCut
#print axioms inletInfo

end Post
end ForestLine
