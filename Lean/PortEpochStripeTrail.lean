import PortStripsPush
import PortEpochSeek
import PortEpochCompactSurvey
/-! One stripe at a time. The input axes are the physical list after
compaction. No sort by numeric values can substitute for shelf order. -/

namespace PortStrips.Restart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf)
open PortLaunch.Records (ptr)
open PortRole (bank)
open PeelArray (Block)
open PortGauge.Form (Raw)
open PortChart.Replay (many manyRun hop Untouched)
open PortController (span)
open PortEpoch.Physical.Reader (shift)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z v : Ctrl F P} {t : Table}
  {i j k r N n A B T R g q p X Y V d : Nat} {xs ys zs : List Nat} {a : Desk F P}

structure Frame (n R : Nat) (x y : Ctrl F P) : Prop where
  keep : ∀i, i<10∨48<i → i<base n R∨output n R≤i → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Frame.link (h : Frame n R x y) (f : Frame n R y z) : Frame n R x z :=
  ⟨fun i a b=>(f.keep i a b).trans (h.keep i a b),
   f.field.trans h.field,f.val.trans h.val,f.res.trans h.res⟩

structure Full (t : Table) (u : Input F P) (R k : Nat) (xs : List Nat) (x : Ctrl F P)
    : Prop extends Strip t u R k xs x where
  right : x.index (headAt u.n R k+1)=slab u.n R (k+1)

abbrev safe (i : Nat) := i≠11 ∧ i≠22 ∧ i≠23 ∧ (i<39∨44<i)

structure Trail (t : Table) (u : Input F P) (R k : Nat) (x y : Ctrl F P) : Prop where
  same : ∀i, safe i → i<base u.n R∨output u.n R≤i → y.index i=x.index i
  other : ∀j ys,j<4→j≠k→Full t u R j ys x→Full t u R j ys y
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Trail.link (h : Trail t u R k x y) (f : Trail t u R k y z) : Trail t u R k x z :=
  ⟨fun i a b=>(f.same i a b).trans (h.same i a b),
   fun i xs l m b=>f.other i xs l m (h.other i xs l m b),
   f.field.trans h.field,f.val.trans h.val,f.res.trans h.res⟩

theorem Trail.frame (h : Trail t u R k x y) : Frame u.n R x y :=
  ⟨fun i h'=>h.same i (by unfold safe;omega),h.field,h.val,h.res⟩

structure Quiet (x y : Ctrl F P) : Prop where
  same : ∀i, safe i → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Quiet.link (h : Quiet x y) (f : Quiet y z) : Quiet x z :=
  ⟨fun i a=>(f.same i a).trans (h.same i a),
   f.field.trans h.field,f.val.trans h.val,f.res.trans h.res⟩

theorem Quiet.id (x : Ctrl F P) : Quiet x x := ⟨fun _ _=>rfl,rfl,rfl,rfl⟩

theorem Quiet.full (h : Quiet x y) (pos : 0<u.n) (floor : 128≤R) (bound : k<4)
    (g : Full t u R k xs x) : Full t u R k xs y := by
  have b : 128≤base u.n R:=by unfold base;omega
  exact ⟨g.toStrip.copy pos bound (fun i low _=>h.same i (by unfold safe;omega)),
    (h.same _ (by unfold safe headAt;omega)).trans g.right⟩

theorem Quiet.trail (h : Quiet x y) (pos : 0<u.n) (floor : 128≤R) :
    Trail t u R k x y :=
  ⟨fun i a _=>h.same i a,fun _ _ e _ b=>h.full pos floor e b,h.field,h.val,h.res⟩

structure Setup (t : Table) (u : Input F P) (R : Nat) (x : Ctrl F P) : Prop where
  pos : 0<u.n
  floor : 128≤R
  size : x.index 1=physical u.n
  real : x.index 31=span u
  origin : x.index 32=queueBase t u
  role : x.index 37=bank u.n R
  root : x.index 38=base u.n R

theorem Setup.low (b : Setup t u R x) : 128≤base u.n R:=by
  have := b.floor; unfold base;omega

theorem Setup.next (b : Setup t u R x) (f : Trail t u R k x y) : Setup t u R y := by
  have l:=b.low
  exact ⟨b.pos,b.floor,(f.same _ (by decide) (by omega)).trans b.size,
    (f.same _ (by decide) (by omega)).trans b.real,
    (f.same _ (by decide) (by omega)).trans b.origin,
    (f.same _ (by decide) (by omega)).trans b.role,
    (f.same _ (by decide) (by omega)).trans b.root⟩

#print axioms Setup.next
end PortStrips.Restart

