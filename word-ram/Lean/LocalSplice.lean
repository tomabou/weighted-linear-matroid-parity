import LocalSeed
/-! The concrete masked-copy birth for a selected union of live
direct units. No future masks, slots, orientation, prices, matrices,
coefficient tables or minors are inputs to the birth. -/
namespace LocalSplice
open Lean.Grind ParityBud ParityCode ParityConnectGate RebuildGeometry RebuildMove
  RebuildLive RebuildLimbs RebuildChildren RebuildPrices RebuildGateGeometry RebuildScan
  RebuildGraftDual RebuildSlack RebuildPartition RebuildGraft RebuildMachine RebuildHistory
  RebuildProgram RebuildFamily RebuildBorderShape RebuildBirth RebuildBorder RebuildRep
  RebuildSupport LocalMarks LocalDiscover LocalPick LocalGrowth LocalProgram LocalUnits
  LocalReserve

variable {F P : Type} [Field F] [IntModule P] [LE P] [LT P]
  {s : State F P} {H J i j k x : Nat} {rs : List Nat} {d : Scores}

structure Entrance (s : State F P) (rs : List Nat) (H : Nat) (d : Scores) where
  pick : UnitId → Bool
  r : Nat
  g : Nat
  work : Work s rs H d
  cover : Known s H
  link : tie s r g
  inside : select s.w H pick g = true
  outside : select s.w H pick r = false
  localR : s.w.S H r = true

variable (e : Entrance s rs H d)
def portion := select s.w H e.pick
theorem full : Block s.w H (portion e) := selected e.work.numbered (layer e.work) _

variable [DecidableEq F] [DecidableEq P]
def up := decide (s.M e.r e.g ≠ 0)
def base := reserve s H (portion e) (up e)
theorem legal : Seed (base e) (key s) :=
  seed (layer e.work) (full e) e.work.active.coherent e.cover

def result := born (legal e) e.r e.g

theorem oldAt (m : i ∈ s.w.panel) : (base e).w.S (key s) i = portion e i := by
  rw [base,LocalReserve.fresh,maskOld m]

theorem changeAt : (base e).w.S (key s) (R (base e) (key s)) = up e := by
  rw [base,rowName,LocalReserve.fresh,maskRow]

theorem price : sep (base e).w.S (base e).p.q (base e).cs e.r e.g =
    (base e).p.a e.r + (base e).p.a e.g := by
  obtain ⟨x,y⟩ := inPanel e.work.active.valid e.link
  exact (sameSep (H:=H) (U:=portion e) (up:=up e) (List.Subset.refl _) x y).trans e.link.2

theorem present : ∃ i ∈ ends (base e).w.G, (base e).w.S (key s) i = true := by
  obtain ⟨i,m,t⟩ := LocalUnits.nonempty (layer e.work) (full e)
    (inPanel e.work.active.valid e.link).2 e.inside
  exact ⟨i,m,(oldAt e (List.mem_append_left _ m)).trans t⟩

theorem pivot : if (base e).w.S (key s) (R (base e) (key s))
    then (base e).M e.r e.g ≠ 0 else (base e).M e.g e.r ≠ 0 := by
  rw [changeAt,up]
  split
  · rename_i h; exact of_decide_eq_true h
  rename_i h
  exact e.link.1.resolve_left (fun m => h (decide_eq_true m))

def command : Cmd (base e) rs :=
  .birth (key s) e.r e.g (legal e) (present e)
    ((oldAt e (inPanel e.work.active.valid e.link).1).trans e.outside)
    ((oldAt e (inPanel e.work.active.valid e.link).2).trans e.inside)
    (pivot e) (price e)

theorem ext : Border (base e) (result e) (key s) :=
  RebuildBirth.border (legal e) _ _

theorem covered (m : J ∈ rs) (a : Known s J) : Known (result e) J :=
  newKnown (ext e) (LocalReserve.known (e.work.active.pending _ m).1 a)

theorem stillFirst (m : J ∈ rs) : Pending (result e).w H J :=
  LocalReserve.pending (H:=H) (U:=portion e) (up:=up e) (layer e.work).root
    (e.work.active.pending _ m).1 (e.work.first _ m)

theorem realPrice (m : i ∈ ends s.w.G) : (result e).p.a i = s.p.a i := by
  apply (ext e).oldA
  rw [base,LocalReserve.panel]
  exact List.mem_append_left _ m

theorem oldCut (m : J ∈ s.cs) : (result e).p.q J = s.p.q J :=
  (ext e).oldQ _ m

def coefficients (K : Nat → Nat → F) := added K (base e) (result e) (key s)

theorem representation {T : Type} {A : T → Nat → F} {rows : List T} {B N : List Nat}
    {K : Nat → Nat → F} (h : BT1 s A rows B N K) :
    BT1 (result e) A rows B N (coefficients e K) :=
  addRep (ext e) (LocalReserve.rep h)

theorem supports {B N : List Nat} (h : Axis s B N) : Axis (result e) B N :=
  birthAxis (LocalReserve.axis h) (legal e) e.r e.g

variable [DecidableLE P] (sc : Scalars P)
theorem order : (command e).Order sc := fun _ m => protectsQueue e.work (full e) m

variable [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
include sc in
theorem active : Active (result e) rs :=
  (advanceOne sc (ongoing e.work.active) (command e) (order e sc)).1

include sc in
theorem ready : Work (result e) rs H empty := by
  refine ⟨active e sc,e.work.numbered,e.work.queued,fun _ m => stillFirst e m,?_,initial _ _⟩
  rw [oldCut e (s.keys (layer e.work).root)]
  exact e.work.positive

#print axioms full
#print axioms legal
#print axioms oldAt
#print axioms changeAt
#print axioms price
#print axioms present
#print axioms pivot
#print axioms ext
#print axioms covered
#print axioms stillFirst
#print axioms realPrice
#print axioms oldCut
#print axioms representation
#print axioms supports
#print axioms order
#print axioms active
#print axioms ready

end LocalSplice
