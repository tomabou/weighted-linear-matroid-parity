import PortRosterWrite
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! One or two event arguments are physical slot numbers. They are
read from registers, never embedded in the program. All non-scratch
registers, archive, even-label map and allocator tail survive. -/
namespace PortRoster
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud PortPivot
open PortEvent hiding flags
open ParityPriceDigits (count)
open TensorBlocks (Table)
open StencilPort (header)
open StencilStartup (directory)
open StencilRelink (Buffer)
open PortChart.Replay (Untouched jumped hop hopRun)
set_option maxHeartbeats 480000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {x y z : Ctrl F P} {t : Table}
variable {R C : List Nat} {N i j : Nat}

variable {r : Roster} {k : Nat}

theorem Frame.arg (f : Frame t u x y) (l : 22≤k) (h : k≤49) : y.index k=x.index k := by
  have := bounds t u
  exact f.same _ (by omega) (by omega) (by omega)

def event (t : Table) (k : Nat) (f : Slot → Slot) :=
  prep t ;;ₚ block [.mov 13 k] ;;ₚ changeAt f

def double (t : Table) (f g : Slot → Slot) := event t 22 f ;;ₚ event t 23 g

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P}

theorem eventRun (sc : Scalars P) (f : Slot → Slot) (h : Layout t u x) (e : Encoded t u r x)
    (l : 22≤k) (arg : x.index k=j) (hj : j<64*u.n) :
    ∃ y, Runs sc u (event t k f) x y (fee (64*u.n)) ∧ Frame t u x y ∧
      Encoded t u (edit r j f) y := by
  obtain ⟨v,p,g,b⟩ := prepRun sc h
  let w := setI v 13 (v.index k)
  have q : Runs sc u (block [.mov 13 k]) v w 1 := straight sc u v _
  have keep : Untouched x w 10 21 := by
    exact ⟨fun i hi=>(set_ne v _ (show i≠13 by omega)).trans (g.same i hi),
      g.field,g.val,g.res⟩
  have keyW : Keys w := ⟨b.zero,b.one,b.two,b.three⟩
  have reg : w.index 13=j := (g.same k (by omega)).trans arg
  obtain ⟨z,s,a,d⟩ := changeRun sc f (e.scratch keep) keyW b.memory reg hj
  exact ⟨z,(p.seq (q.seq s)).mono (by unfold fee;omega),
    (Frame.scratch keep t u).trans (a.frame hj),d⟩

theorem doubleRun (sc : Scalars P) (f g : Slot → Slot) (h : Layout t u x)
    (e : Encoded t u r x) (a : x.index 22=i) (b : x.index 23=j)
    (hi : i<64*u.n) (hj : j<64*u.n) :
    ∃ y, Runs sc u (double t f g) x y (2*fee (64*u.n)) ∧ Frame t u x y ∧
      Encoded t u (edit (edit r i f) j g) y := by
  obtain ⟨w,p,l,k⟩ := eventRun sc f h e (by decide) a hi
  obtain ⟨y,q,m,n⟩ := eventRun sc g (l.layout h) k (by decide : 22≤23)
    ((l.arg (by decide) (by decide)).trans b) hj
  exact ⟨y,(p.seq q).mono (by omega),l.trans m,n⟩

variable {D : Job F P}

theorem atLaunch (ht : D.header=header t) (b : Fresh t D x) (s : Manifest t D.u D.d x) :
    Layout t D.u x := by
  have := D.cap
  have room := D.extraRoom ht
  refine ⟨b.live.dim,s.pairs,by omega,?_⟩
  rw [b.base]
  unfold Job.N at room
  omega

theorem saveLaunch (ht : D.header=header t) (b : Fresh t D x) (s : Manifest t D.u D.d x)
    (m : PortBitmap.Marked D.N (queueBase t D.u) R C (tape x)) :
    ∃ y, Runs D.sc D.u (sweep t .seed) x y (fee D.N) ∧ Frame t D.u x y ∧
      Layout t D.u y ∧ Encoded t D.u (initial R C) y ∧
      PortBitmap.Marked D.N (queueBase t D.u) R C (tape y) := by
  have h := atLaunch ht b s
  obtain ⟨y,p,f,e,g⟩ := seedRunAll D.sc h m
  exact ⟨y,p,f,f.layout h,e,g⟩

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem price (hn : 0<u.n) : fee (64*u.n)≤129*((64*u.n)*FiveBound.width u.n) := by
  have high := Nat.le_mul_of_pos_right (64*u.n) (FiveBound.width_pos hn)
  unfold fee;omega

#print axioms eventRun
#print axioms doubleRun
#print axioms saveLaunch
#print axioms price
end PortRoster
