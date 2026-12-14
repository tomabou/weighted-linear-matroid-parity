import PortClipCore
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Read the *installed* tip class (including the inverse orientation)
and route the donor, receiver, new endpoints and mask pointer to the
physical rank-vector ABI. No supplied side bit or vector information. -/
namespace PortClip
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open ForestLine.Executable (Shelf Clip)
open PortRosterFuse (Staged)
set_option maxHeartbeats 1450000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n : Nat} {ys : List Nat} {w : Key} {c : Clip} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

open PortRoster (Roster Layout Encoded Slot)
open PortChart.Replay (Untouched)
variable {p : Nat} {r : Roster} {b : Shelf F}

def mask (t : Table) (u : Input F P) (H : Nat→Bool) (x : Ctrl F P) :=
  ∀ i, i<physical u.n → x.index (queueBase t u+i)=(H i).toNat

def give (rev : Bool) := if rev then
    block [.mov 27 10,.mov 28 23,.mov 29 22,.mov 22 25,.mov 23 24,.dec 23]
  else block [.mov 27 10,.mov 28 22,.mov 29 23,.mov 22 24,.dec 22,.mov 23 25]

def head (t : Table) :=
  PortRoster.prep t ;;ₚ block [.mov 13 22] ;;ₚ PortRoster.prepare

structure Feed (t : Table) (u : Input F P) (c : Clip) (p : Nat) (x : Ctrl F P) : Prop where
  tip : x.index 22=c.tip
  bud : x.index 23=c.bud
  parent : x.index 24=p+1
  gate : x.index 25=c.gate
  bits : mask t u c.inside x
  low : c.tip<physical u.n
  high : c.bud<physical u.n

theorem giveRun (sc : Scalars P) (h : Feed t u c p x) (start : x.index 10=queueBase t u)
    (b : Shelf F) :
    ∃ y, Runs sc u (give (key b c p).rev) x y 6 ∧
      Untouched x y 10 29 ∧ Inputs u c (key b c p) y := by
  have lo := PortRoster.bounds t u
  have bits (y : Ctrl F P) (f : Untouched x y 10 29) (a : y.index 27=x.index 10) :
      StencilClipLane.Bits (tape y) (physical u.n) c.inside := by
    have eq : (tape y).ix 27=queueBase t u := a.trans start
    refine ⟨by rw [eq];omega,?_⟩
    intro i hi
    rw [eq]
    exact (f.same _ (by omega)).trans (h.bits _ hi)
  unfold key
  split
  · let y := after sc x [.mov 27 10,.mov 28 22,.mov 29 23,.mov 22 24,.dec 22,.mov 23 25]
    have keep : Untouched x y 10 29 := by
      refine ⟨?_,rfl,rfl,rfl⟩
      intro i hi
      simp [y,after,act,setI,put,show i≠27 by omega,show i≠28 by omega,show i≠29 by omega,
        show i≠22 by omega,show i≠23 by omega]
    refine ⟨y,straight sc u x _,keep,⟨bits y keep rfl,?_,?_⟩,?_,h.gate,h.tip,h.bud⟩
    · change x.index 22<_
      rw [h.tip];exact h.low
    · change x.index 23<_
      rw [h.bud];exact h.high
    change x.index 24-1=p
    rw [h.parent];rfl
  let y := after sc x [.mov 27 10,.mov 28 23,.mov 29 22,.mov 22 25,.mov 23 24,.dec 23]
  have keep : Untouched x y 10 29 := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro i hi
    simp [y,after,act,setI,put,show i≠27 by omega,show i≠28 by omega,show i≠29 by omega,
      show i≠22 by omega,show i≠23 by omega]
  refine ⟨y,straight sc u x _,keep,⟨bits y keep rfl,?_,?_⟩,h.gate,?_,h.bud,h.tip⟩
  · change x.index 23<_
    rw [h.bud];exact h.high
  · change x.index 22<_
    rw [h.tip];exact h.low
  change x.index 24-1=p
  rw [h.parent];rfl

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem Feed.keep (h : Feed t u c p x) (q : Untouched x y 10 21) : Feed t u c p y := by
  have := PortRoster.bounds t u
  exact ⟨(q.same _ (by decide)).trans h.tip,(q.same _ (by decide)).trans h.bud,
    (q.same _ (by decide)).trans h.parent,(q.same _ (by decide)).trans h.gate,
    fun i a=>(q.same _ (by omega)).trans (h.bits i a),h.low,h.high⟩

theorem headRun (sc : Scalars P) (lay : Layout t u x) (v : Encoded t u r x)
    (h : Feed t u c p x) :
    ∃ y, Runs sc u (head t) x y (49*physical u.n+31) ∧ Untouched x y 10 21 ∧
      PortRoster.Keys y ∧ y.index 10=queueBase t u ∧ y.index 19=(r c.tip).code := by
  obtain ⟨w,b,f,a⟩ := PortRoster.prepRun sc lay
  let z := setI w 13 (w.index 22)
  have mov : Runs sc u (block [.mov 13 22]) w z 1 := straight sc u w _
  have keep : Untouched x z 10 21 :=
    ⟨fun k l=>(set_ne w _ (by omega)).trans (f.same k l),f.field,f.val,f.res⟩
  have key : PortRoster.Keys z := ⟨a.zero,a.one,a.two,a.three⟩
  have got : z.index 13=c.tip := (f.same 22 (by decide)).trans h.tip
  obtain ⟨l,d,g,keys,_,e⟩ := PortRoster.prepareRun sc (v.scratch keep) key a.memory got h.low
  have keep' : Untouched x l 10 21 :=
    ⟨fun i w=>(g.same _ (by omega) (by omega) (by omega)).trans (keep.same i w),
      g.field.trans keep.field,g.val.trans keep.val,g.res.trans keep.res⟩
  have end10 : z.index 10=queueBase t u := a.left
  have lim := h.low
  exact ⟨l,(b.seq (mov.seq d)).mono (by unfold physical at *;omega),keep',keys,
    (g.same _ (by decide) (by decide) (by decide)).trans end10,e⟩

omit [Field F] [DecidableEq F] in
theorem sideOf (a : Shelf F) (c : Clip) (p : Nat) (r : Roster)
    (stem : c.stem=some p) (ne : c.tip≠c.bud) :
    (!(Slot.rows false (PortRoster.Stem.mark r a c c.tip)))=(key a c p).rev := by
  rw [PortRoster.Stem.mark,stem]
  by_cases m : p∈a.rows <;>
    simp [PortRoster.Stem.active,key,m,PortRoster.Roles.Notice.apply,PortRoster.edit,
      PortRoster.Roles.leftClass,PortRoster.Roles.rightClass,Slot.rows,ne]

#print axioms giveRun
#print axioms headRun
#print axioms sideOf
end PortClip
