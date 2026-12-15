import PortRoster
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The outer physical dimension comes from the stencil header; the
count of pairs comes from the manifest. All pointer arithmetic below
is executed by unary machine increments with explicit linear cost. -/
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
set_option maxHeartbeats 460000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {x y z : Ctrl F P} {t : Table}
variable {R C : List Nat} {N i j : Nat}

structure Keys (x : Ctrl F P) : Prop where
  zero : x.index 11=0
  one : x.index 16=1
  two : x.index 17=2
  three : x.index 18=3

structure Finger (t : Table) (u : Input F P) (x : Ctrl F P) (i : Nat) : Prop extends Keys x where
  left : x.index 10=queueBase t u+i
  memory : x.index 12=extent t u+i
  right : x.index 14=queueBase t u+64*u.n+i
  cursor : x.index 15=i
  dim : x.index (header t)=64*u.n

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P}

def entry (t : Table) :=
  Replay.bases t ;;ₚ block [.mov 13 10] ;;ₚ Replay.retreat 13 5 ;;ₚ block [.get 13 13]

theorem entryRun (sc : Scalars P) (h : Layout t u x) :
    ∃ y, Runs sc u (entry t) x y (32*(64*u.n)+13) ∧
      Untouched x y 10 21 ∧ y.index 10=flags t u.n ∧ y.index 12=flags t u.n+2*(64*u.n) ∧
      y.index 13=count u := by
  have high := StencilPivotWindow.ceiling t
  have low : 49<archive t u.n+1 := by unfold archive;omega
  obtain ⟨w,g,k,f,o⟩ := Replay.basesRun sc t u h.dim
  have first : w.index 10-5=archive t u.n+1 := by rw [f];unfold flags;omega
  let a := setI w 13 (w.index 10)
  let b := setI a 13 (w.index 10-5)
  let c := setI b 13 (b.index (b.index 13))
  have size : b.index (b.index 13)=count u := by
    change b.index (w.index 10-5)=_
    rw [first]
    unfold b a
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),k.same _ (by omega),h.pairs]
  have cfix (i : Nat) (hi : i≠13) : c.index i=w.index i := by
    unfold c b a
    rw [set_ne _ _ hi,set_ne _ _ hi,set_ne _ _ hi]
  have r : Runs sc u (block [.mov 13 10]) w a 1 := straight sc u w _
  have s : Runs sc u (Replay.retreat 13 5) a b 5 := Replay.retreatRun sc u a 13 5
  have q : Runs sc u (block [.get 13 13]) b c 1 := straight sc u b _
  exact ⟨c,(g.seq (r.seq (s.seq q))).mono (by omega),⟨fun i hi => (cfix i (by omega)).trans
    (k.same i (by omega)),k.field,k.val,k.res⟩,(cfix 10 (by decide)).trans f,
    (cfix 12 (by decide)).trans o,size⟩

def addCount := hop 10 13 1 ;;ₚ hop 12 13 2 ;;ₚ block [.mov 14 10]

theorem addCountRun (sc : Scalars P)
    (a : x.index 10=flags t u.n) (b : x.index 12=flags t u.n+2*(64*u.n))
    (c : x.index 13=count u) :
    ∃ y, Runs sc u addCount x y (9*count u+5) ∧ Untouched x y 10 21 ∧
      y.index 10=queueBase t u ∧ y.index 12=extent t u ∧ y.index 14=queueBase t u := by
  have d1 := hopRun sc u x 10 13 1 (by decide) (by decide) (by decide)
  rw [c] at d1
  let d := jumped x 10 1 (count u)
  have d13 : d.index 13=count u := c
  have d2 := hopRun sc u d 12 13 2 (by decide) (by decide) (by decide)
  rw [d13] at d2
  let e := jumped d 12 2 (count u)
  let m := setI e 14 (e.index 10)
  have d3 : Runs sc u (block [.mov 14 10]) e m 1 := straight sc u e _
  have keep : Untouched x m 10 21 := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro i hi
    unfold m e d jumped
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),
      set_ne _ _ (by omega),set_ne _ _ (by omega)]
  have left : e.index 10=queueBase t u := by
    change x.index 10+count u*1=_
    rw [a,Nat.mul_one];rfl
  refine ⟨m,(d1.seq (d2.seq d3)).mono (by omega),keep,left,?_,left⟩
  change x.index 12+count u*2=extent t u
  rw [b]
  unfold extent positions queueBase;omega

def finish (t : Table) :=
  hop 14 (header t) 1 ;;ₚ block [.lit 11 0,.lit 15 0,.lit 16 1,.lit 17 2,.lit 18 3]

theorem finishRun (sc : Scalars P) (dim : x.index (header t)=64*u.n)
    (a : x.index 10=queueBase t u) (b : x.index 12=extent t u) (c : x.index 14=queueBase t u) :
    ∃ y, Runs sc u (finish t) x y (4*(64*u.n)+7) ∧ Untouched x y 10 21 ∧ Finger t u y 0 := by
  have high := StencilPivotWindow.ceiling t
  have d := hopRun sc u x 14 (header t) 1 (by omega) (by decide) (by omega)
  rw [dim] at d
  let v := jumped x 14 1 (64*u.n)
  let y := after sc v [.lit 11 0,.lit 15 0,.lit 16 1,.lit 17 2,.lit 18 3]
  have keep : Untouched x y 10 21 := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro i hi
    simp only [y,v,jumped,after,act,key,if_neg (show i≠11 by omega),if_neg (show i≠14 by omega),
      if_neg (show i≠15 by omega),if_neg (show i≠16 by omega),if_neg (show i≠17 by omega),
      if_neg (show i≠18 by omega)]
  have r := straight sc u v [.lit 11 0,.lit 15 0,.lit 16 1,.lit 17 2,.lit 18 3]
  refine ⟨y,(d.seq r).mono ?_,keep,⟨⟨rfl,rfl,rfl,rfl⟩,a,b,?_,rfl,
    (keep.same _ (by omega)).trans dim⟩⟩
  · change 64*u.n*4+2+5≤_;omega
  change x.index 14+64*u.n*1=_
  rw [c,Nat.mul_one,Nat.add_zero]

def prep (t : Table) := entry t ;;ₚ addCount ;;ₚ finish t

theorem prepRun (sc : Scalars P) (h : Layout t u x) :
    ∃ y, Runs sc u (prep t) x y (45*(64*u.n)+25) ∧
      Untouched x y 10 21 ∧ Finger t u y 0 := by
  obtain ⟨v,r,g,a,b,c⟩ := entryRun sc h
  obtain ⟨w,s,j,d,e,f⟩ := addCountRun sc a b c
  have high := StencilPivotWindow.ceiling t
  have dim : w.index (header t)=64*u.n :=
    (j.same _ (by omega)).trans ((g.same _ (by omega)).trans h.dim)
  obtain ⟨y,p,k,l⟩ := finishRun sc dim d e f
  have := h.small
  exact ⟨y,(r.seq (s.seq p)).mono (by omega),⟨fun i hi=>(k.same i hi).trans
    ((j.same i hi).trans (g.same i hi)),k.field.trans (j.field.trans g.field),
    k.val.trans (j.val.trans g.val),k.res.trans (j.res.trans g.res)⟩,l⟩

#print axioms prepRun
end PortRoster
