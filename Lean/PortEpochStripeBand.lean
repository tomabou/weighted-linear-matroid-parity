import PortEpochStripeLoop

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

variable {fake : Bool} {left right : Nat}

def bandFee (N : Nat) := 9*N*N+44*N+27

theorem bandRun (sc : Scalars P) (b : Setup t u R x) (bound : k<4)
    (lo : output u.n R≤X) (beg : x.index left=X) (endAt : x.index right=X+xs.length)
    (l : 14≤left) (r : left<right) (e : right≤16)
    (raw : Raw x X xs) (small : ∀i∈xs,i<physical u.n) (size : xs.length≤physical u.n) :
    ∃ y,Runs sc u (band k fake left right) x y (bandFee (physical u.n)) ∧
      Trail t u R k x y ∧ Full t u R k (xs.filter (selected u fake)) y := by
  obtain ⟨w,f,h,s⟩:=startRun sc b bound
  let v:=setI (setI w 22 (w.index left)) 23 (w.index right)
  have run:Runs sc u (block [.mov 22 left,.mov 23 right]) w v 2:=by
    have q:=straight sc u w [.mov 22 left,.mov 23 right]
    change Runs _ _ _ _ (setI (setI w 22 (w.index left)) 23 ((setI w 22 (w.index left)).index right)) _ at q
    rw [set_ne _ _ (by omega)] at q
    exact q
  have quiet : Quiet w v:=by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro j q;unfold safe at q;unfold v
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
  have trail:Trail t u R k x v:=h.link (quiet.trail b.pos b.floor)
  have base₀:=b.low
  have low : 128≤X:=by have a:=b.floor;unfold output at lo;omega
  have leftAt : v.index 22=X:=by
    unfold v;rw [set_ne _ _ (by decide),set_eq,h.same _ (by unfold safe;omega) (by omega),beg]
  have rightAt : v.index 23=X+xs.length:=by
    unfold v;rw [set_eq,h.same _ (by unfold safe;omega) (by omega),endAt]
  have raw' : Raw v X xs:=rawCopy raw (fun i l=>trail.same _ (by unfold safe;omega) (by omega))
  obtain ⟨y,a,g,p⟩:=loopDownRun (fake:=fake) sc (b.next trail) bound
    (quiet.full b.pos b.floor bound s) (by simpa using size) lo leftAt rightAt raw' small
  refine ⟨_,(f.seq (run.seq a)).mono ?_,trail.link g,by simpa using p⟩
  have q:=Nat.mul_le_mul_right (9*physical u.n+29) size
  unfold loopFee bandFee
  rw [Nat.mul_add (physical u.n),←Nat.mul_assoc,Nat.mul_comm (physical u.n) 9,
    Nat.mul_comm (physical u.n) 29] at q
  omega

structure Source (t : Table) (u : Input F P) (R : Nat) (a : Desk F P)
    (X Y V : Nat) (x : Ctrl F P) : Prop where
  setup : Setup t u R x
  low : output u.n R ≤ X
  left : x.index 14=X
  split : x.index 15=Y
  last : x.index 16=V
  rows : Y=X+a.shelf.rows.length
  cols : V=Y+a.shelf.cols.length
  raw : Raw x X a.shelf.axes
  small : ∀ i∈a.shelf.axes, i<physical u.n
  bound : a.shelf.axes.length≤physical u.n

theorem Source.next (h : Source t u R a X Y V x) (q : Trail t u R k x y) :
    Source t u R a X Y V y := by
  have l:=h.setup.low
  have e:=h.low
  have floor:=h.setup.floor
  unfold output at e
  exact ⟨h.setup.next q,h.low,(q.same _ (by decide) (by omega)).trans h.left,
    (q.same _ (by decide) (by omega)).trans h.split,
    (q.same _ (by decide) (by omega)).trans h.last,h.rows,h.cols,
    rawCopy h.raw (fun i hi=>q.same _ (by unfold safe;omega) (by unfold output;omega)),h.small,h.bound⟩

theorem Source.rowsRun (sc : Scalars P) (h : Source t u R a X Y V x) (bound : k<4) :
    ∃ y,Runs sc u (band k fake 14 15) x y (bandFee (physical u.n)) ∧
      Trail t u R k x y ∧ Full t u R k (a.shelf.rows.filter (selected u fake)) y := by
  have le:=h.bound
  change (a.shelf.rows++a.shelf.cols).length≤physical u.n at le
  rw [List.length_append] at le
  exact bandRun sc h.setup bound h.low h.left (h.split.trans h.rows)
    (by decide) (by decide) (by decide)
    (separate (xs:=a.shelf.rows) (ys:=a.shelf.cols) h.raw).1
    (fun i m=>h.small i (List.mem_append_left a.shelf.cols m)) (by omega)

theorem Source.colsRun (sc : Scalars P) (h : Source t u R a X Y V x) (bound : k<4) :
    ∃ y,Runs sc u (band k fake 15 16) x y (bandFee (physical u.n)) ∧
      Trail t u R k x y ∧ Full t u R k (a.shelf.cols.filter (selected u fake)) y := by
  have le:=h.bound
  change (a.shelf.rows++a.shelf.cols).length≤physical u.n at le
  rw [List.length_append] at le
  have r:Raw x Y a.shelf.cols:=by
    rw [h.rows];exact (separate (xs:=a.shelf.rows) (ys:=a.shelf.cols) h.raw).2
  have :=h.rows; have :=h.low
  exact bandRun sc h.setup bound (by omega) h.split (h.last.trans h.cols)
    (by decide) (by decide) (by decide) r
    (fun i m=>h.small i (List.mem_append_right a.shelf.rows m)) (by omega)
#print axioms Source.colsRun
end PortStrips.Restart

