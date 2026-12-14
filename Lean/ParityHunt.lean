import ParityDial
import ParityFrontierRound
import ParityTerminationForest
import ParityInvariant

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-!
The bounded nested loops are fixed. The data structure must implement
local edits. Its methods do not include the choice of a collision,
a stopping time, a price step, or an entire sequence of search states.
-/
namespace ParityHunt
open Lean.Grind ParitySenderPair ParityGuard ParitySenderTrack ParitySenderScan ParityBud ParityLayout
  ParityBridge ParityPad ParityCollision ParityCode ParityExplore ParityDefect
  ParityDial ParityFrontier ParityUnperturb ParityLoop ParitySenderCuts
variable {F P Q S T : Type} [Field F] [DecidableEq F] [IntModule Q] [LE Q] [LT Q]
  [DecidableEq Q] [DecidableLE Q] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]
  {u : Input F P} {p : Panel F Q} {x y : Nat}

/-- Reindex and allocate slots when the specific computed meeting crosses roots. -/
structure Transfer (p : Panel F Q) (x y : Nat) (B' : List Nat) where
  N' : List Nat
  H : List Nat
  R : List Nat
  Z : List Nat
  old : List Nat
  new : List Nat
  gate : Nat → ParityPeelPass.Gate Nat
  slots : Slots p.dual B' N' H R Z gate old new
  split : (path p.atlas x y).Perm ((R++p.U)++(Z++p.W))

def exchange {B' : List Nat} (v : Valid u p) (f : meet p = some (x,y))
    (diff : root p.units x ≠ root p.units y) (l : Transfer p x y B') :
    Collision u p.B B' Q :=
  ⟨p.N,l.N',p.D,p.E,p.U,p.W,l.H,l.R,l.Z,l.old,l.new,l.gate,p.M,p.K,p.g,p.units,
   p.graph,p.atlas,p.dual,l.slots,x,y,p.pts,f,diff,v.loc,v.marks,v.real,l.split,
   fun _ h => v.part.mem_iff.mp h,v.rep⟩

structure Engine (F Q S T : Type) [Field F] [IntModule Q] [LE Q] [LT Q] where
  read : S → List Nat
  start : S → T
  view : T → Panel F Q
  combine : T → Nat → Nat → T
  expose : T → Nat → Nat → T
  schedule : T → Settings Q
  refresh : T → Q → (Nat → Nat → F) → T
  augment : T → Nat → Nat → S

variable (d : Engine F Q S T) (u)
def same (p : Panel F Q) (x y : Nat) := root p.units x = root p.units y

def sweep : Nat → T → T
  | 0,t => t
  | k+1,t =>
    let z := d.view t
    match meet z with
    | some (i,j) =>
      if root z.units i = root z.units j then sweep k (d.combine t i j) else t
    | none =>
      match discover z with
      | some (i,j) => sweep k (d.expose t i j)
      | none => t

def settle (t : T) := sweep d (8 * (lines u).length + 2) t

def run (s : Scalars Q) : Nat → T → Option S
  | 0,_ => none
  | k+1,t =>
    let z := d.view t
    match meet z with
    | some (i,j) => some (d.augment t i j)
    | none =>
      let cfg := d.schedule t
      (delta z cfg s).bind (fun x =>
        run s k (settle u d (d.refresh t x (nextMatrix z cfg x))))

def tick (s : Scalars Q) (a : S) :=
  run u d s (9 * (lines u).length + 2) (settle u d (d.start a))

def Done (p : Panel F Q) :=
  (∃ i j, meet p = some (i,j) ∧ root p.units i ≠ root p.units j) ∨
  (meet p = none ∧ discover p = none)

structure Rules (u : Input F P) (d : Engine F Q S T) (J : T → Prop) : Prop where
  valid : ∀ t, J t → Valid u (d.view t)
  merge : ∀ t, J t → ∀ x y, meet (d.view t) = some (x,y) →
    root (d.view t).units x = root (d.view t).units y →
    let t' := d.combine t x y
    J t' ∧ (d.view t').B = (d.view t).B ∧ ParityFrontierRound.Fold (ends (lines u)) (d.view t) (d.view t')
  discover : ∀ t, J t → meet (d.view t) = none → ∀ x y,
    ParityExplore.discover (d.view t) = some (x,y) →
    Outside (d.view t).g x y → (d.view t).g.role x = .plus →
    (d.view t).g.role y = .idle → (d.view t).graph.edge x y →
    let t' := d.expose t x y
    J t' ∧ (d.view t').B = (d.view t).B ∧ Grow (ends (lines u)) (d.view t) (d.view t') y

variable {u d} {J : T → Prop}

omit [DecidableLE Q] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem visits (z : Rules u d J) (n : Nat) (t : T) (jt : J t)
    (room : ParityFrontierRound.budget (d.view t) (ends (lines u)) < n) :
    let b := sweep d n t
    J b ∧ (d.view b).B = (d.view t).B ∧ Done (d.view b) := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    have v := z.valid t jt
    rw [sweep]
    dsimp only
    cases f : meet (d.view t) with
    | some r =>
      obtain ⟨i,j⟩ := r
      dsimp only
      by_cases eq : root (d.view t).units i = root (d.view t).units j
      · rw [if_pos eq]
        obtain ⟨j',b,step⟩ := z.merge _ jt _ _ f eq
        have dec := ParityFrontierRound.merge (show (ends (lines u)).Nodup from nd u) f step
        obtain ⟨ok,a,done⟩ := ih _ j' (by omega)
        exact ⟨ok,a.trans b,done⟩
      · rw [if_neg eq]
        exact ⟨jt,rfl,.inl ⟨_,_,f,eq⟩⟩
    | none =>
      dsimp only
      cases e : discover (d.view t) with
      | some r =>
        obtain ⟨i,j⟩ := r
        obtain ⟨o,l,w,a⟩ := discovered v e
        obtain ⟨j',b,step⟩ := z.discover _ jt f _ _ e o l w a
        have dec := ParityFrontierRound.grow (show (ends (lines u)).Nodup from nd u) step
        obtain ⟨ok,a,done⟩ := ih _ j' (by omega)
        exact ⟨ok,a.trans b,done⟩
      | none => exact ⟨jt,rfl,.inr ⟨f,e⟩⟩

omit [DecidableLE Q] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem settled (z : Rules u d J) {t : T} (jt : J t) :
    let b := settle u d t
    J b ∧ (d.view b).B = (d.view t).B ∧ Done (d.view b) :=
  visits z _ t jt (ParityFrontierRound.bounded u _)

#print axioms visits
#print axioms settled
end ParityHunt
