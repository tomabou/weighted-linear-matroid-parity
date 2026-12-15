import ForestAtlas

/-!
Line and cut accounting for the actual route lists. All translated
old cuts have trace at most one. The new positive cut has either
empty or the whole odd port as its trace. A root route splits its
unique source line, and a nonroot route plus its receiver consists
of whole real lines, with the dummy pair included when applicable.
-/
namespace ForestLine.Post
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityPriceMotion ParityBud ParityGuard ForestLine.Executable
  ParitySenderTrack ParitySenderPair ParitySenderCuts ParitySenderReal
  ForestFirstPorts
variable {F P : Type} {u : Input F P}

theorem popFull {f : Nat → Bool} {xs : List Nat} (h : ∀ i ∈ xs, f i = true) :
    pop f xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [pop,h _ List.mem_cons_self,ih (fun _ m => h _ (List.mem_cons_of_mem _ m)),
        List.length_cons]
    exact Nat.add_comm _ _

theorem singletonFrame {g : Nat} {ls : List Nat} (off : g/2 ∉ idsOf ls) (k : Nat) :
    ParityDefect.single (ForestFirstPorts.route g ls) (ParityCode.pair k) = true ↔ k = g/2 := by
  rw [ParityDefect.single,ParityCode.pair]
  simp only [ForestFirstPorts.route,List.mem_cons,portMem,show 2*k/2 = k by omega,
    show (2*k+1)/2 = k by omega]
  by_cases m : k ∈ idsOf ls
  · have ne : k ≠ g/2 := fun e => off (e ▸ m)
    simp [m,ne]
  simpa [m,ParityDefect.single,ParityCode.pair] using singletonLine g k

theorem pairIndex (k j : Nat) : ParityCode.pair k = ParityCode.pair j ↔ k = j := by
  simp [ParityCode.pair]
  omega

theorem bothDummy (ls : List Nat) (k : Nat) :
    2*k ∈ [bud u] ++ ForestFirstPorts.route (tip u) ls ↔ 2*k+1 ∈ [bud u] ++ ForestFirstPorts.route (tip u) ls := by
  simp only [List.singleton_append,ForestFirstPorts.route,List.mem_cons,portMem,
    show 2*k/2 = k by omega,show (2*k+1)/2 = k by omega]
  unfold bud tip
  by_cases h : k ∈ idsOf ls <;> simp only [h,or_true,or_false] <;> omega

variable [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {q : Post w} {x y g i k : Nat}
  {c : Choice} {s : Pulse P} {D : Nat → Nat}

theorem marksAtlas (v : ParityPriceEvent.Valid u sc t) (h : Readout c q)
    (ch : q.Chronicle c s) (r : q.Ranked c s D) (pos : 0 < s.time) :
    Marks (atlas v h ch r) := by
  refine ⟨?_,fun f _ x _ _ _ => oddOne f (c.receiver u x)⟩
  intro f m x _
  change Odd f (c.outlet u x)
  by_cases inc : q.lines (x/2)
  · rw [(consumedAt h inc).1]
    have p := exactChoice v h.chosen inc
    rcases (ch.market.positiveCuts pos _).mp m with old | eq
    · have small := (ParityTight.few f p.nd).mpr (p.trace _ old)
      intro ne
      change pop f (choiceRoute u c x) ≤ 1 at small
      omega
    have full : ∀ i ∈ choiceRoute u c x, f i = true := by
      intro i hi
      change (fun j => f j = true) i
      rw [eq]
      exact p.within hi
    intro _
    rw [popFull full]
    exact p.port.odd
  rw [(unconsumedAt h inc).1]
  exact oddOne f x

theorem rootLine (v : ParityPriceEvent.Valid u sc t) (h : Readout c q)
    (ch : q.Chronicle c s) (r : q.Ranked c s D)
    (sx : x∈s.R) (root : c.prev u t s (c.blockAt u x) = none) :
    ∃ e ∈ ParityCollision.lines u, ParityDefect.single t.B e = true ∧
      ∀ f ∈ ParityCollision.lines u, ParityDefect.single (c.outlet u x) f = true ↔ f = e := by
  rw [padded]
  by_cases inc : q.lines (x/2)
  · rw [insideBlock h inc,parentAt,h.parent] at root
    have pre := Option.map_eq_none_iff.mp root
    have p := exactChoice v h.chosen inc
    obtain ⟨_,line,src⟩ := p.origin.resolve_right (fun e => e.1 pre)
    let g := (choicePlan u c x).1
    have off : g/2 ∉ idsOf (choicePlan u c x).2 := fun m =>
      Bool.false_ne_true ((p.normal _ m).2.symm.trans src)
    refine ⟨ParityCode.pair (g/2),List.mem_map_of_mem (q.reached _ line).1,src,?_⟩
    intro f hf
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hf
    rw [(consumedAt h inc).1,pairIndex]
    exact singletonFrame off k
  have src := (ch.rooted h r sx inc).mp root
  refine ⟨ParityCode.pair (x/2),List.mem_map_of_mem (ch.market.pattern.axes _ sx).1,src,?_⟩
  intro f hf
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hf
  rw [(unconsumedAt h inc).1,pairIndex,singletonLine]

theorem wholeLine (v : ParityPriceEvent.Valid u sc t) (h : Readout c q)
    (pr : c.prev u t s (c.blockAt u x) = some i) (e : Nat × Nat)
    (he : e ∈ ParityCollision.lines u) :
    e.1 ∈ [c.receiver u x] ++ c.outlet u x ↔ e.2 ∈ [c.receiver u x] ++ c.outlet u x := by
  rw [padded] at he
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp he
  by_cases inc : q.lines (x/2)
  · rw [insideBlock h inc,parentAt,h.parent] at pr
    have np : q.parent ≠ none := fun e => by rw [e] at pr; contradiction
    have origin := ((exactChoice v h.chosen inc).origin.resolve_left (fun e => np e.1)).2
    rw [(consumedAt h inc).1,(consumedAt h inc).2,choiceRoute,origin]
    exact bothDummy _ _
  rw [(unconsumedAt h inc).1,(unconsumedAt h inc).2]
  have := partner x
  simp only [List.singleton_append,List.mem_cons,List.not_mem_nil,or_false,ParityCode.pair]
  omega

theorem realAtlas (v : ParityPriceEvent.Valid u sc t) (h : Readout c q)
    (ch : q.Chronicle c s) (r : q.Ranked c s D) :
    Real (atlas v h ch r) t.B (ParityCollision.lines u) := by
  refine ⟨nd_lines (ParityPad.nd u),?_,fun _ sx root => rootLine v h ch r (sender.mp sx) root,
    fun _ _ _ pr => wholeLine v h pr⟩
  intro e he
  rw [padded] at he
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp he
  exact equalBlock h (x:=2*k) (y:=2*k+1) (by omega)

#print axioms popFull
#print axioms singletonFrame
#print axioms pairIndex
#print axioms bothDummy
#print axioms marksAtlas
#print axioms rootLine
#print axioms wholeLine
#print axioms realAtlas

end ForestLine.Post
