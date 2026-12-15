import ForestDictionary
import ForestUnits

/-!
Assemble the actual routed atlas. Inlet uniqueness is derived from
the physically tight parent edge, current sender injectivity, and the
price rule of the local piece. No global trail or suffix exclusion
is needed as an assumption.
-/
namespace ForestLine.Post
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityPriceMotion ParityBud ParityGuard ForestLine.Executable
  ParitySenderTrack ParitySenderPair
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {q : Post w} {x y g i k : Nat}
  {c : Choice} {s : Pulse P} {D : Nat → Nat}

theorem oppositeHeights (h : Readout c q) (m : q.Market s)
    (d : c.blockAt u x ≠ c.blockAt u y) (edge : (q.marketGraph s).edge x y) :
    s.h x + s.h y = 0 := by
  have a := m.geometry (separatedBlock h d)
  have b := edge.2
  grind

noncomputable def indexed (h : Readout c q) (ch : q.Chronicle c s) (r : q.Ranked c s D) :=
  units h ch D (ch.prior h r) (ch.ordinary r)

noncomputable def atlas (v : ParityPriceEvent.Valid u sc t) (h : Readout c q)
    (ch : q.Chronicle c s) (r : q.Ranked c s D) :
    Atlas (indexed h ch r) (q.marketGraph s) where
  J := c.outlet u
  I x := [c.receiver u x]
  gate := c.receiver u
  rev := fun _ _ => reverseContact
  shift := shift sc z s
  tight := fun _ _ strong e => ch.shiftEq (sender.mp strong.2.1) (sender.mp strong.2.2)
    (oppositeHeights h ch.market strong.1 e)
  output := by
    intro x sx
    obtain ⟨mem,safe⟩ := outletInfo v h ch.market (sender.mp sx)
    exact ⟨mem,fun i hi => ⟨(safe i hi).1,
      fun j ne e => sender.mpr ((safe i hi).2 j ne e)⟩⟩
  input := by
    intro x i sx pr
    have xR := sender.mp sx
    obtain ⟨edge,block,off⟩ := inletInfo v h ch r xR pr
    refine ⟨List.mem_cons_self,edge,?_⟩
    intro j hj
    obtain rfl := List.mem_singleton.mp hj
    refine ⟨block,off,?_⟩
    intro y sy diff e p pin
    have prior := (ch.prior h r x i xR pr).2
    have ne : c.blockAt u i ≠ c.blockAt u (c.receiver u x) := by
      rw [block]
      exact fun eq => Nat.ne_of_lt prior (congrArg D eq)
    have one := oppositeHeights h ch.market ne edge
    have two := oppositeHeights h ch.market diff e
    have listed : c.receiver u x = Choice.gateAt u s (c.blockAt u x) :=
      gateChoice h ch (ch.ordinary r) xR pr
    rw [listed] at one two ⊢
    exact unitContact h ch D (ch.prior h r) (ch.ordinary r) xR pr one
      (sender.mp sy) two p pin
  listed := fun _ _ sx pr _ pin =>
    (unitReceiver h ch D (ch.prior h r) (ch.ordinary r) (sender.mp sx) pr pin).1

theorem outletPort (v : ParityPriceEvent.Valid u sc t) (h : Readout c q)
    (m : q.Market s) (pos : 0 < s.time) (x : Nat) :
    Port (q.marketGraph s) (c.outlet u x) (c.outlet u x) x := by
  by_cases inc : q.lines (x/2)
  · rw [(consumedAt h inc).1]
    exact ForestFirstPorts.marketPort v h.chosen m pos inc (fun _ hi _ => hi)
  rw [(unconsumedAt h inc).1]
  exact onePort [x] x List.mem_cons_self (fun _ _ _ _ hi _ => List.mem_singleton.mp hi)

theorem localAtlas (v : ParityPriceEvent.Valid u sc t) (h : Readout c q)
    (ch : q.Chronicle c s) (r : q.Ranked c s D) (pos : 0 < s.time) :
    Local (atlas v h ch r) := by
  refine ⟨fun _ m _ _ hx hy => samePositive h m hx hy,
    fun x _ => outletPort v h ch.market pos x,?_⟩
  intro x y sx pr
  refine ⟨onePort ([c.receiver u x]++c.outlet u x) (c.receiver u x)
    List.mem_cons_self ?_, .inl (fun _ _ a b =>
      (List.mem_singleton.mp a).trans (List.mem_singleton.mp b).symm)⟩
  intro d pd dg
  obtain ⟨k,hk,_,rfl⟩ := pd
  exact (noGateCut h ch r (sender.mp sx) pr hk dg).elim

#print axioms oppositeHeights
#print axioms outletPort
#print axioms localAtlas

end ForestLine.Post
