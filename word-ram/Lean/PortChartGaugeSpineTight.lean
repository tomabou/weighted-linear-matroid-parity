import PortChartGaugeSpineHold

/-! Every support matching of the selected minor is tight and crosses every active cut exactly once. The minor supplies at least one such matching without assuming any post-pivot uniqueness. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ForestLine.Executable.Desk (Response)
open ParityGuard (Closed)
open ParityDefect (single defect)
variable {s z y : Frontline F P} {u₁ u₂ : Books P} {response : Response}

namespace Reopen
open ParityConnectGate (Below Laminar)
open ForestLine.Executable (Roster)
variable {g : ForestLine.Executable.Shelf F}

namespace Gauge
open ForestLine.Executable (Shelf)
open ForestLine.CutShear (triangle shifted)
open ParityProjection (perform turn clears)
open ParityTight (sep_symm)
variable {routes : Nat→List Nat} {origin : Lex P} {x y : Nat}

namespace Spine
open ForestLine.Executable (Proposal)
open ParityPeelPass (Gate)
open ParityShieldTerm (floorCost)
open ParityShieldDet (Uses)
open ParityBR (Graph)
variable {Q : Type} [IntModule Q] [LE Q] [LT Q] {d : Proposal F Q}
  {G : Graph Nat} {A M : Nat→Nat→F} {rs X Y R : List Nat} {es : List (Nat×Nat)}

omit [LE P] [DecidableLE P] in
theorem floor (a : Books P) (v : List Nat)
    (odd : ∀ k∈a.cs,pop (a.sets k) v%2=1) :
    floorCost a.sets a.q a.cs v=price a.q a.cs := by
  suffices ∀ xs,xs⊆a.cs→floorCost a.sets a.q xs v=price a.q xs from this _ (fun _ m=>m)
  intro xs
  induction xs with
  | nil => intro;rfl
  | cons k ks ih =>
    intro sub
    rw [floorCost,odd _ (sub List.mem_cons_self),ih (fun _ m=>sub (List.mem_cons_of_mem _ m))]
    simp only [price,List.map_cons,List.sum_cons,copies]
    grind

omit [LE P] [DecidableLE P] in
theorem bill (q : Nat→Lex P) (S : Nat→Nat→Bool) (xs : List Nat)
    (once : ∀l∈xs,crosses (S l) es=1) :
    cost (sep S q xs) es=price q xs := by
  induction xs with
  | nil => rw [cost_nil]; rfl
  | cons k ks ih =>
    rw [cost_cons,once _ List.mem_cons_self,ih (fun _ m=>once _ (List.mem_cons_of_mem _ m))]
    simp only [price,List.map_cons,List.sum_cons,copies]
    grind

structure Thread (g : Tray F) (w : Books P) (X Y : List Nat) (es : List (Nat×Nat)) : Prop where
  use : Uses g.M X Y es
  tight : ∀e∈es,sep w.sets w.q w.cs e.1 e.2=w.p e.1 + w.p e.2
  once : ∀k∈w.cs,crosses (w.sets k) es=1

variable (panel : Panel g w X Y R) (v : Vault sc u g w)
variable [Std.IsLinearOrder P] [OrderedAdd P]
include panel v

theorem Panel.tight (use : Uses g.M X Y es) : Thread g w X Y es := by
  have ok := panel.pay.trans (floor w _ panel.odd).symm
  obtain ⟨eq,bound⟩ := ParityShieldTerm.saturated (fun _ m=>(v.strict _ m).1) ok use.1
    (fun _ m=>v.dual _ _ (use.2.2 _ m))
  refine ⟨use,eq,?_⟩
  intro k m
  have lo := crossing_parity (w.sets k) es
  rw [pop_perm _ use.1,panel.odd k m] at lo
  have hi := bound k m (v.strict _ m)
  omega

theorem Panel.thread : ∃ es, Thread g w X Y es := by
  obtain ⟨l,r,_⟩ := List.nodup_append.mp panel.nd
  obtain ⟨es,h⟩ := ParityShieldDet.choose (ParityRank.free_minor _ _ _ l r panel.square panel.free)
  exact ⟨es,panel.tight v h⟩

#print axioms floor
#print axioms bill
#print axioms Panel.thread
end Spine
end Gauge
end Reopen
end Exit
end PortChart

